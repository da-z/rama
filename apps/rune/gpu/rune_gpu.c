#define _POSIX_C_SOURCE 200809L

#include "rune_vk.h"
#include "shaders_spv.h"
#include <GLFW/glfw3.h>
#include <ft2build.h>
#include FT_FREETYPE_H
#include <png.h>

#include <errno.h>
#include <math.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

// =============================================================================
// 1. ABI Structures: Pure-Rama `RNPT` Stream + 128-Byte Rune GPU `Instance`
// =============================================================================

#define RNPT_MAGIC 0x54504E52U
#define MAX_INSTANCES 16384U
#define ATLAS_SIZE 1024U
#define GLYPH_CACHE_CAP 2048U
#define MAX_SC_IMAGES 8U

typedef struct {
    uint32_t magic;
    uint32_t width, height, scale;
    uint32_t active_springs, commit_count, frame_count, node_count;
    uint32_t bg_rgba, str_bytes_len;
} RnptHeader;

typedef struct {
    int32_t x10, y10, w10, h10;
    int32_t kind, radius10;
    uint32_t fill_rgba, stroke_rgba;
    int32_t stroke_w10, shadow;
    int32_t font_size, font_bold;
    uint32_t text_off, text_len;
    uint32_t pad0, pad1;
} RnptNode;

typedef struct {
    float rect[4];      // x, y, w, h in device pixels
    float fill[4];      // linear RGBA
    float stroke[4];    // linear RGBA
    float uv_rect[4];   // u0, v0, u1, v1
    float params[4];    // radius_px, stroke_px, blur_px, kind (0=rect, 1=glyph, 2=shadow)
    float clip_rect[4]; // cx, cy, cw, ch
    float extra0[4];
    float extra1[4];
} GpuInstance;

_Static_assert(sizeof(RnptHeader) == 40, "RnptHeader ABI mismatch");
_Static_assert(sizeof(RnptNode) == 64, "RnptNode ABI mismatch");
_Static_assert(sizeof(GpuInstance) == 128, "Rune Instance ABI must be 128 bytes");

typedef struct {
    RnptHeader hdr;
    RnptNode *nodes;
    size_t nodes_cap;
    char *strs;
    size_t strs_cap;
} PaintFrame;

// =============================================================================
// 2. Color Conversion (sRGB -> Linear Light) & UTF-8 Decoding
// =============================================================================

static float srgb_to_lin(uint8_t c) {
    float s = (float)c / 255.0f;
    return (s <= 0.04045f) ? (s / 12.92f) : powf((s + 0.055f) / 1.055f, 2.4f);
}

static void unpack_rgba_lin(uint32_t packed, float out[4]) {
    out[0] = srgb_to_lin((uint8_t)(packed & 0xFFU));
    out[1] = srgb_to_lin((uint8_t)((packed >> 8) & 0xFFU));
    out[2] = srgb_to_lin((uint8_t)((packed >> 16) & 0xFFU));
    out[3] = (float)((packed >> 24) & 0xFFU) / 255.0f;
}

static uint32_t utf8_next(const char *s, size_t len, size_t *pos) {
    if (*pos >= len) return 0;
    uint8_t c0 = (uint8_t)s[(*pos)++];
    if (c0 < 0x80) return c0;
    if ((c0 & 0xE0) == 0xC0 && *pos < len) {
        return ((uint32_t)(c0 & 0x1F) << 6) | (uint32_t)((uint8_t)s[(*pos)++] & 0x3F);
    }
    if ((c0 & 0xF0) == 0xE0 && *pos + 1 < len) {
        uint8_t c1 = (uint8_t)s[(*pos)++], c2 = (uint8_t)s[(*pos)++];
        return ((uint32_t)(c0 & 0x0F) << 12) | ((uint32_t)(c1 & 0x3F) << 6) | (uint32_t)(c2 & 0x3F);
    }
    if ((c0 & 0xF8) == 0xF0 && *pos + 2 < len) {
        uint8_t c1 = (uint8_t)s[(*pos)++], c2 = (uint8_t)s[(*pos)++], c3 = (uint8_t)s[(*pos)++];
        return ((uint32_t)(c0 & 0x07) << 18) | ((uint32_t)(c1 & 0x3F) << 12) |
               ((uint32_t)(c2 & 0x3F) << 6) | (uint32_t)(c3 & 0x3F);
    }
    return '?';
}

// =============================================================================
// 3. FreeType 2 R8 Shelf Glyph Atlas
// =============================================================================

typedef struct {
    uint32_t cp;
    uint16_t px;
    uint8_t bold;
    float u0, v0, u1, v1;
    int16_t bear_x, bear_y, bw, bh, adv_x;
} GlyphEntry;

typedef struct {
    FT_Library ft;
    FT_Face face_reg;
    FT_Face face_bold;
    bool bold_is_alias;
    uint8_t *pixels;
    uint32_t pen_x, pen_y, shelf_h;
    bool dirty;
    GlyphEntry cache[GLYPH_CACHE_CAP];
    uint32_t cache_len;
} GlyphAtlas;

static void atlas_free(GlyphAtlas *a) {
    if (a->face_bold && !a->bold_is_alias) FT_Done_Face(a->face_bold);
    if (a->face_reg) FT_Done_Face(a->face_reg);
    if (a->ft) FT_Done_FreeType(a->ft);
    free(a->pixels);
    memset(a, 0, sizeof(*a));
}

static bool atlas_init(GlyphAtlas *a) {
    memset(a, 0, sizeof(*a));
    if (FT_Init_FreeType(&a->ft) != 0) {
        fprintf(stderr, "[rune-gpu] FT_Init_FreeType failed\n");
        return false;
    }
    const char *inter = "/usr/share/fonts/inter/Inter.ttc";
    const char *dejavu_r = "/usr/share/fonts/TTF/DejaVuSans.ttf";
    const char *dejavu_b = "/usr/share/fonts/TTF/DejaVuSans-Bold.ttf";
    if (FT_New_Face(a->ft, inter, 0, &a->face_reg) == 0) {
        if (FT_New_Face(a->ft, inter, 12, &a->face_bold) != 0) {
            a->face_bold = a->face_reg;
            a->bold_is_alias = true;
        }
    } else if (FT_New_Face(a->ft, dejavu_r, 0, &a->face_reg) == 0) {
        if (FT_New_Face(a->ft, dejavu_b, 0, &a->face_bold) != 0) {
            a->face_bold = a->face_reg;
            a->bold_is_alias = true;
        }
    } else {
        fprintf(stderr, "[rune-gpu] no system sans-serif font found\n");
        atlas_free(a);
        return false;
    }
    a->pixels = (uint8_t *)calloc((size_t)ATLAS_SIZE * ATLAS_SIZE, 1);
    if (!a->pixels) {
        atlas_free(a);
        return false;
    }
    a->pen_x = 1;
    a->pen_y = 1;
    a->dirty = true;
    return true;
}

static void atlas_blit_bitmap(GlyphAtlas *a, const FT_Bitmap *bm, uint32_t gw, uint32_t gh) {
    if (gw == 0 || gh == 0 || !bm->buffer) return;
    int pitch = bm->pitch;
    int abs_pitch = pitch < 0 ? -pitch : pitch;
    for (uint32_t y = 0; y < gh; y++) {
        uint32_t src_row = pitch < 0 ? (gh - 1 - y) : y;
        memcpy(a->pixels + (size_t)(a->pen_y + y) * ATLAS_SIZE + a->pen_x,
               bm->buffer + (size_t)src_row * (size_t)abs_pitch, gw);
    }
}

static const GlyphEntry *atlas_lookup(const GlyphAtlas *a, uint32_t cp, uint16_t px, uint8_t bold) {
    for (uint32_t i = 0; i < a->cache_len; i++) {
        if (a->cache[i].cp == cp && a->cache[i].px == px && a->cache[i].bold == bold) return &a->cache[i];
    }
    return NULL;
}

static const GlyphEntry *atlas_get(GlyphAtlas *a, uint32_t cp, uint16_t px, uint8_t bold) {
    px = px < 6 ? 6 : (px > 128 ? 128 : px);
    const GlyphEntry *hit = atlas_lookup(a, cp, px, bold);
    if (hit || a->cache_len >= GLYPH_CACHE_CAP) return hit;

    FT_Face face = bold ? a->face_bold : a->face_reg;
    FT_Set_Pixel_Sizes(face, 0, px);
    if (FT_Load_Char(face, cp, FT_LOAD_RENDER | FT_LOAD_TARGET_LIGHT) != 0) return NULL;
    FT_GlyphSlot g = face->glyph;
    if (g->bitmap.pixel_mode != FT_PIXEL_MODE_GRAY) return NULL;
    uint32_t gw = g->bitmap.width, gh = g->bitmap.rows;

    if (a->pen_x + gw + 2 >= ATLAS_SIZE) {
        a->pen_x = 1; a->pen_y += a->shelf_h + 2; a->shelf_h = 0;
    }
    if (a->pen_x + gw + 2 >= ATLAS_SIZE || a->pen_y + gh + 2 >= ATLAS_SIZE) return NULL;
    atlas_blit_bitmap(a, &g->bitmap, gw, gh);

    GlyphEntry *e = &a->cache[a->cache_len++];
    e->cp = cp; e->px = px; e->bold = bold;
    e->u0 = (float)a->pen_x / (float)ATLAS_SIZE;
    e->v0 = (float)a->pen_y / (float)ATLAS_SIZE;
    e->u1 = (float)(a->pen_x + gw) / (float)ATLAS_SIZE;
    e->v1 = (float)(a->pen_y + gh) / (float)ATLAS_SIZE;
    e->bear_x = (int16_t)g->bitmap_left; e->bear_y = (int16_t)g->bitmap_top;
    e->bw = (int16_t)gw; e->bh = (int16_t)gh; e->adv_x = (int16_t)(g->advance.x >> 6);

    a->pen_x += gw + 2;
    if (gh > a->shelf_h) a->shelf_h = gh;
    a->dirty = true;
    return e;
}

// =============================================================================
// 4. Bidirectional Pipe Client to Pure-Rama `--gpu-ipc` Brain
// =============================================================================

typedef struct {
    pid_t pid;
    int to_app;
    int from_app;
} RamaBrain;

static bool read_exact(int fd, void *buf, size_t n) {
    uint8_t *p = (uint8_t *)buf;
    size_t got = 0;
    while (got < n) {
        ssize_t r = read(fd, p + got, n - got);
        if (r < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (r == 0) return false;
        got += (size_t)r;
    }
    return true;
}

static bool write_exact(int fd, const void *buf, size_t n) {
    const uint8_t *p = (const uint8_t *)buf;
    size_t sent = 0;
    while (sent < n) {
        ssize_t w = write(fd, p + sent, n - sent);
        if (w < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        sent += (size_t)w;
    }
    return true;
}

static bool brain_start(RamaBrain *b, const char *app_bin) {
    int p_in[2] = {-1, -1}, p_out[2] = {-1, -1};
    if (pipe(p_in) != 0) return false;
    if (pipe(p_out) != 0) {
        close(p_in[0]); close(p_in[1]);
        return false;
    }
    pid_t pid = fork();
    if (pid < 0) {
        close(p_in[0]); close(p_in[1]);
        close(p_out[0]); close(p_out[1]);
        return false;
    }
    if (pid == 0) {
        if (dup2(p_in[0], STDIN_FILENO) < 0 || dup2(p_out[1], STDOUT_FILENO) < 0) _exit(126);
        if (p_in[0] > 2) close(p_in[0]);
        if (p_in[1] > 2) close(p_in[1]);
        if (p_out[0] > 2) close(p_out[0]);
        if (p_out[1] > 2) close(p_out[1]);
        execl(app_bin, app_bin, "--gpu-ipc", (char *)NULL);
        _exit(127);
    }
    close(p_in[0]);
    close(p_out[1]);
    b->pid = pid;
    b->to_app = p_in[1];
    b->from_app = p_out[0];
    return true;
}

static bool frame_header_ok(const RnptHeader *h) {
    return h->magic == RNPT_MAGIC && h->width > 0 && h->height > 0 &&
           h->width <= 8192 && h->height <= 8192 &&
           h->node_count <= 16384 && h->str_bytes_len <= 1048576;
}

static bool frame_ensure_caps(PaintFrame *f) {
    if (f->hdr.node_count > f->nodes_cap) {
        size_t ncap = (size_t)f->hdr.node_count + 64;
        RnptNode *nn = (RnptNode *)realloc(f->nodes, ncap * sizeof(RnptNode));
        if (!nn) return false;
        f->nodes = nn; f->nodes_cap = ncap;
    }
    if ((size_t)f->hdr.str_bytes_len + 1 > f->strs_cap) {
        size_t scap = (size_t)f->hdr.str_bytes_len + 256;
        char *ns = (char *)realloc(f->strs, scap);
        if (!ns) return false;
        f->strs = ns; f->strs_cap = scap;
    }
    return true;
}

static bool brain_cmd(RamaBrain *b, const char *cmd, PaintFrame *f) {
    if (!write_exact(b->to_app, cmd, strlen(cmd))) return false;
    if (!read_exact(b->from_app, &f->hdr, sizeof(f->hdr))) return false;
    if (!frame_header_ok(&f->hdr)) {
        fprintf(stderr, "[rune-gpu] invalid RNPT header (magic=0x%x %ux%u nodes=%u)\n",
                f->hdr.magic, f->hdr.width, f->hdr.height, f->hdr.node_count);
        return false;
    }
    if (!frame_ensure_caps(f)) return false;
    if (f->hdr.node_count > 0 && !read_exact(b->from_app, f->nodes, f->hdr.node_count * sizeof(RnptNode))) return false;
    if (f->hdr.str_bytes_len > 0 && !read_exact(b->from_app, f->strs, f->hdr.str_bytes_len)) return false;
    if (f->strs) f->strs[f->hdr.str_bytes_len] = '\0';
    return true;
}

static void brain_stop(RamaBrain *b) {
    if (b->to_app >= 0) {
        (void)write(b->to_app, "QUIT\n", 5);
        close(b->to_app);
        b->to_app = -1;
    }
    if (b->from_app >= 0) {
        close(b->from_app);
        b->from_app = -1;
    }
    if (b->pid > 0) {
        int st = 0;
        while (waitpid(b->pid, &st, 0) < 0 && errno == EINTR) {}
        b->pid = -1;
    }
}

// =============================================================================
// 5. Expand 64-Byte `RnptNode` Records -> 128-Byte Device-Pixel `GpuInstance`s
// =============================================================================

static uint32_t build_text_instances(const RnptNode *nd, const char *txt, GlyphAtlas *atlas,
                                     float x, float y, float sy, float sc,
                                     const float clip[4],
                                     GpuInstance *out, uint32_t cnt, uint32_t cap) {
    float col[4];
    unpack_rgba_lin(nd->fill_rgba, col);
    int fs = nd->font_size < 1 ? 1 : (nd->font_size > 256 ? 256 : nd->font_size);
    long px_l = lroundf((float)fs * sc);
    uint16_t px = (uint16_t)(px_l < 6 ? 6 : (px_l > 128 ? 128 : px_l));
    float pen_x = floorf(x + 0.5f);
    float baseline = floorf(y + ((float)fs * 1.0f + 1.2f) * sy + 0.5f);
    size_t pos = 0;
    while (pos < nd->text_len && cnt < cap) {
        uint32_t cp = utf8_next(txt, nd->text_len, &pos);
        const GlyphEntry *ge = atlas_get(atlas, cp, px, nd->font_bold ? 1 : 0);
        if (!ge) continue;
        if (ge->bw > 0 && ge->bh > 0) {
            GpuInstance *gi = &out[cnt++];
            memset(gi, 0, sizeof(*gi));
            gi->rect[0] = pen_x + (float)ge->bear_x;
            gi->rect[1] = baseline - (float)ge->bear_y;
            gi->rect[2] = (float)ge->bw;
            gi->rect[3] = (float)ge->bh;
            memcpy(gi->fill, col, sizeof(col));
            gi->uv_rect[0] = ge->u0; gi->uv_rect[1] = ge->v0;
            gi->uv_rect[2] = ge->u1; gi->uv_rect[3] = ge->v1;
            gi->params[3] = 1.0f;
            memcpy(gi->clip_rect, clip, sizeof(gi->clip_rect));
        }
        pen_x += (float)ge->adv_x;
    }
    return cnt;
}

static uint32_t build_instances(const PaintFrame *f, GlyphAtlas *atlas,
                                float sx, float sy, GpuInstance *out, uint32_t cap) {
    uint32_t cnt = 0;
    float sc = (sx + sy) * 0.5f;
    float active_clip[4] = {0.0f, 0.0f, 0.0f, 0.0f};
    for (uint32_t i = 0; i < f->hdr.node_count && cnt < cap; i++) {
        const RnptNode *nd = &f->nodes[i];
        float x = ((float)nd->x10 * 0.1f) * sx;
        float y = ((float)nd->y10 * 0.1f) * sy;
        float w = ((float)nd->w10 * 0.1f) * sx;
        float h = ((float)nd->h10 * 0.1f) * sy;
        // Kind 2: SET_CLIP. (w == 0 || h == 0) disables clipping (`uber.frag` checks v_clip.z > 0 && v_clip.w > 0);
        // empty/zero-area clip intersections are culled by `rt_emit_paint_frame` before reaching the GPU.
        if (nd->kind == 2) {
            active_clip[0] = x; active_clip[1] = y;
            active_clip[2] = w; active_clip[3] = h;
            continue;
        }
        if (nd->kind == 0) {
            float rad = ((float)nd->radius10 * 0.1f) * sc;
            if (nd->shadow && cnt + 1 < cap) {
                GpuInstance *sh = &out[cnt++];
                memset(sh, 0, sizeof(*sh));
                sh->rect[0] = x; sh->rect[1] = y + 3.0f * sy; sh->rect[2] = w; sh->rect[3] = h;
                sh->fill[3] = 0.22f;
                sh->params[0] = rad; sh->params[2] = 9.0f * sc; sh->params[3] = 2.0f;
                memcpy(sh->clip_rect, active_clip, sizeof(sh->clip_rect));
            }
            GpuInstance *g = &out[cnt++];
            memset(g, 0, sizeof(*g));
            g->rect[0] = x; g->rect[1] = y; g->rect[2] = w; g->rect[3] = h;
            unpack_rgba_lin(nd->fill_rgba, g->fill);
            unpack_rgba_lin(nd->stroke_rgba, g->stroke);
            g->params[0] = rad;
            g->params[1] = ((float)nd->stroke_w10 * 0.1f) * sc;
            g->params[3] = 0.0f;
            memcpy(g->clip_rect, active_clip, sizeof(g->clip_rect));
        } else if (nd->kind == 1 && nd->text_len > 0 &&
                   (uint64_t)nd->text_off + (uint64_t)nd->text_len <= f->hdr.str_bytes_len) {
            cnt = build_text_instances(nd, f->strs + nd->text_off, atlas, x, y, sy, sc, active_clip, out, cnt, cap);
        }
    }
    return cnt;
}

// =============================================================================
// 6. Vulkan 1.1+ Single-Draw-Call Instanced Uber-Quad Renderer
// =============================================================================

typedef struct {
    bool headless;
    GLFWwindow *win;
    VkInstance instance;
    VkSurfaceKHR surface;
    VkPhysicalDevice phys;
    char gpu_name[256];
    uint32_t queue_family;
    VkDevice device;
    VkQueue queue;
    VkPhysicalDeviceMemoryProperties mem_props;

    VkCommandPool cmd_pool;
    VkCommandBuffer cmd_buf;
    VkFence fence;
    VkSemaphore sem_avail;
    VkSemaphore sem_done[MAX_SC_IMAGES];

    VkDescriptorSetLayout dsl;
    VkPipelineLayout pipe_layout;
    VkDescriptorPool dpool;
    VkDescriptorSet dset;

    VkBuffer inst_buf;
    VkDeviceMemory inst_mem;
    GpuInstance *inst_mapped;

    VkImage atlas_img;
    VkDeviceMemory atlas_mem;
    VkImageView atlas_view;
    VkSampler atlas_sampler;
    VkBuffer atlas_stage;
    VkDeviceMemory atlas_stage_mem;
    void *atlas_stage_mapped;
    bool atlas_initialized;

    uint32_t target_format;
    uint32_t target_color_space;
    VkRenderPass render_pass;
    VkPipeline pipeline;

    VkSwapchainKHR swapchain;
    VkExtent2D extent;
    VkImage sc_imgs[MAX_SC_IMAGES];
    VkImageView sc_views[MAX_SC_IMAGES];
    VkFramebuffer sc_fbs[MAX_SC_IMAGES];
    uint32_t sc_count;

    VkImage off_img;
    VkDeviceMemory off_mem;
    VkImageView off_view;
    VkFramebuffer off_fb;
    VkBuffer readback_buf;
    VkDeviceMemory readback_mem;
    void *readback_mapped;
} VkCtx;

static uint32_t vk_find_mem(const VkCtx *v, uint32_t type_bits, VkFlags req) {
    for (uint32_t i = 0; i < v->mem_props.memoryTypeCount; i++) {
        if ((type_bits & (1U << i)) &&
            (v->mem_props.memoryTypes[i].propertyFlags & req) == req) {
            return i;
        }
    }
    return UINT32_MAX;
}

static bool vk_create_buf(VkCtx *v, VkDeviceSize sz, VkFlags usage, VkFlags mem_flags,
                          VkBuffer *buf, VkDeviceMemory *mem) {
    VkBufferCreateInfo bci = {VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, NULL, 0, sz, usage, VK_SHARING_MODE_EXCLUSIVE, 0, NULL};
    if (vkCreateBuffer(v->device, &bci, NULL, buf) != VK_SUCCESS) return false;
    VkMemoryRequirements mr;
    vkGetBufferMemoryRequirements(v->device, *buf, &mr);
    uint32_t mi = vk_find_mem(v, mr.memoryTypeBits, mem_flags);
    if (mi == UINT32_MAX) { vkDestroyBuffer(v->device, *buf, NULL); *buf = VK_NULL_HANDLE; return false; }
    VkMemoryAllocateInfo mai = {VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, NULL, mr.size, mi};
    if (vkAllocateMemory(v->device, &mai, NULL, mem) != VK_SUCCESS) {
        vkDestroyBuffer(v->device, *buf, NULL); *buf = VK_NULL_HANDLE;
        return false;
    }
    if (vkBindBufferMemory(v->device, *buf, *mem, 0) != VK_SUCCESS) {
        vkDestroyBuffer(v->device, *buf, NULL); *buf = VK_NULL_HANDLE;
        vkFreeMemory(v->device, *mem, NULL); *mem = VK_NULL_HANDLE;
        return false;
    }
    return true;
}

static bool vk_create_img(VkCtx *v, uint32_t w, uint32_t h, uint32_t fmt, VkFlags usage,
                          VkImage *img, VkDeviceMemory *mem, VkImageView *view) {
    VkImageCreateInfo ici = {0};
    ici.sType = VK_STRUCTURE_TYPE_IMAGE_CREATE_INFO;
    ici.imageType = VK_IMAGE_TYPE_2D; ici.format = fmt;
    ici.extent.width = w; ici.extent.height = h; ici.extent.depth = 1;
    ici.mipLevels = 1; ici.arrayLayers = 1; ici.samples = VK_SAMPLE_COUNT_1_BIT;
    ici.tiling = VK_IMAGE_TILING_OPTIMAL; ici.usage = usage;
    if (vkCreateImage(v->device, &ici, NULL, img) != VK_SUCCESS) return false;
    VkMemoryRequirements mr;
    vkGetImageMemoryRequirements(v->device, *img, &mr);
    uint32_t mi = vk_find_mem(v, mr.memoryTypeBits, VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
    if (mi == UINT32_MAX) mi = vk_find_mem(v, mr.memoryTypeBits, 0);
    if (mi == UINT32_MAX) { vkDestroyImage(v->device, *img, NULL); *img = VK_NULL_HANDLE; return false; }
    VkMemoryAllocateInfo mai = {VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, NULL, mr.size, mi};
    if (vkAllocateMemory(v->device, &mai, NULL, mem) != VK_SUCCESS ||
        vkBindImageMemory(v->device, *img, *mem, 0) != VK_SUCCESS) {
        vkDestroyImage(v->device, *img, NULL); *img = VK_NULL_HANDLE;
        vkFreeMemory(v->device, *mem, NULL); *mem = VK_NULL_HANDLE;
        return false;
    }
    VkImageViewCreateInfo ivci = {0};
    ivci.sType = VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO;
    ivci.image = *img; ivci.viewType = VK_IMAGE_VIEW_TYPE_2D; ivci.format = fmt;
    ivci.subresourceRange.aspectMask = VK_IMAGE_ASPECT_COLOR_BIT;
    ivci.subresourceRange.levelCount = 1; ivci.subresourceRange.layerCount = 1;
    if (vkCreateImageView(v->device, &ivci, NULL, view) != VK_SUCCESS) {
        vkDestroyImage(v->device, *img, NULL); *img = VK_NULL_HANDLE;
        vkFreeMemory(v->device, *mem, NULL); *mem = VK_NULL_HANDLE;
        return false;
    }
    return true;
}

static bool vk_build_pipeline(VkCtx *v, uint32_t final_layout) {
    VkAttachmentDescription att = {0};
    att.format = v->target_format; att.samples = VK_SAMPLE_COUNT_1_BIT;
    att.loadOp = VK_ATTACHMENT_LOAD_OP_CLEAR; att.storeOp = VK_ATTACHMENT_STORE_OP_STORE;
    att.stencilLoadOp = VK_ATTACHMENT_LOAD_OP_DONT_CARE; att.stencilStoreOp = VK_ATTACHMENT_STORE_OP_DONT_CARE;
    att.initialLayout = VK_IMAGE_LAYOUT_UNDEFINED; att.finalLayout = final_layout;

    VkAttachmentReference ref = {0, VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL};
    VkSubpassDescription sub = {0};
    sub.pipelineBindPoint = VK_PIPELINE_BIND_POINT_GRAPHICS;
    sub.colorAttachmentCount = 1; sub.pColorAttachments = &ref;

    VkSubpassDependency deps[2] = {{0}, {0}};
    deps[0].srcSubpass = VK_SUBPASS_EXTERNAL; deps[0].dstSubpass = 0;
    deps[0].srcStageMask = VK_PIPELINE_STAGE_COLOR_ATTACHMENT_OUTPUT_BIT;
    deps[0].dstStageMask = VK_PIPELINE_STAGE_COLOR_ATTACHMENT_OUTPUT_BIT;
    deps[0].dstAccessMask = VK_ACCESS_COLOR_ATTACHMENT_WRITE_BIT;
    deps[1].srcSubpass = 0; deps[1].dstSubpass = VK_SUBPASS_EXTERNAL;
    deps[1].srcStageMask = VK_PIPELINE_STAGE_COLOR_ATTACHMENT_OUTPUT_BIT;
    deps[1].srcAccessMask = VK_ACCESS_COLOR_ATTACHMENT_WRITE_BIT;
    deps[1].dstStageMask = v->headless ? VK_PIPELINE_STAGE_TRANSFER_BIT : VK_PIPELINE_STAGE_COLOR_ATTACHMENT_OUTPUT_BIT;
    deps[1].dstAccessMask = v->headless ? VK_ACCESS_TRANSFER_READ_BIT : 0;

    VkRenderPassCreateInfo rpci = {VK_STRUCTURE_TYPE_RENDER_PASS_CREATE_INFO, NULL, 0, 1, &att, 1, &sub, 2, deps};
    if (vkCreateRenderPass(v->device, &rpci, NULL, &v->render_pass) != VK_SUCCESS) return false;

    VkShaderModule vert_mod = VK_NULL_HANDLE, frag_mod = VK_NULL_HANDLE;
    VkShaderModuleCreateInfo smci = {VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, NULL, 0, sizeof(UBER_VERT_SPV), UBER_VERT_SPV};
    if (vkCreateShaderModule(v->device, &smci, NULL, &vert_mod) != VK_SUCCESS) return false;
    smci.codeSize = sizeof(UBER_FRAG_SPV); smci.pCode = UBER_FRAG_SPV;
    if (vkCreateShaderModule(v->device, &smci, NULL, &frag_mod) != VK_SUCCESS) {
        vkDestroyShaderModule(v->device, vert_mod, NULL);
        return false;
    }

    VkPipelineShaderStageCreateInfo stages[2] = {
        {VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, NULL, 0, VK_SHADER_STAGE_VERTEX_BIT, vert_mod, "main", NULL},
        {VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, NULL, 0, VK_SHADER_STAGE_FRAGMENT_BIT, frag_mod, "main", NULL}
    };
    VkPipelineVertexInputStateCreateInfo vi = {VK_STRUCTURE_TYPE_PIPELINE_VERTEX_INPUT_STATE_CREATE_INFO, NULL, 0, 0, NULL, 0, NULL};
    VkPipelineInputAssemblyStateCreateInfo ia = {VK_STRUCTURE_TYPE_PIPELINE_INPUT_ASSEMBLY_STATE_CREATE_INFO, NULL, 0, VK_PRIMITIVE_TOPOLOGY_TRIANGLE_LIST, VK_FALSE};
    VkPipelineViewportStateCreateInfo vp = {VK_STRUCTURE_TYPE_PIPELINE_VIEWPORT_STATE_CREATE_INFO, NULL, 0, 1, NULL, 1, NULL};
    VkPipelineRasterizationStateCreateInfo rs = {0};
    rs.sType = VK_STRUCTURE_TYPE_PIPELINE_RASTERIZATION_STATE_CREATE_INFO;
    rs.polygonMode = VK_POLYGON_MODE_FILL; rs.cullMode = VK_CULL_MODE_NONE;
    rs.frontFace = VK_FRONT_FACE_CLOCKWISE; rs.lineWidth = 1.0f;
    VkPipelineMultisampleStateCreateInfo ms = {0};
    ms.sType = VK_STRUCTURE_TYPE_PIPELINE_MULTISAMPLE_STATE_CREATE_INFO;
    ms.rasterizationSamples = VK_SAMPLE_COUNT_1_BIT;
    VkPipelineColorBlendAttachmentState ba = {
        VK_TRUE, VK_BLEND_FACTOR_SRC_ALPHA, VK_BLEND_FACTOR_ONE_MINUS_SRC_ALPHA, VK_BLEND_OP_ADD,
        VK_BLEND_FACTOR_ONE, VK_BLEND_FACTOR_ONE_MINUS_SRC_ALPHA, VK_BLEND_OP_ADD, VK_COLOR_COMPONENT_ALL
    };
    VkPipelineColorBlendStateCreateInfo cb = {VK_STRUCTURE_TYPE_PIPELINE_COLOR_BLEND_STATE_CREATE_INFO, NULL, 0, VK_FALSE, 0, 1, &ba, {0}};
    uint32_t dyn_states[2] = {VK_DYNAMIC_STATE_VIEWPORT, VK_DYNAMIC_STATE_SCISSOR};
    VkPipelineDynamicStateCreateInfo ds = {VK_STRUCTURE_TYPE_PIPELINE_DYNAMIC_STATE_CREATE_INFO, NULL, 0, 2, dyn_states};

    VkGraphicsPipelineCreateInfo gpci = {0};
    gpci.sType = VK_STRUCTURE_TYPE_GRAPHICS_PIPELINE_CREATE_INFO;
    gpci.stageCount = 2; gpci.pStages = stages;
    gpci.pVertexInputState = &vi; gpci.pInputAssemblyState = &ia;
    gpci.pViewportState = &vp; gpci.pRasterizationState = &rs;
    gpci.pMultisampleState = &ms; gpci.pColorBlendState = &cb;
    gpci.pDynamicState = &ds; gpci.layout = v->pipe_layout;
    gpci.renderPass = v->render_pass; gpci.basePipelineIndex = -1;

    VkResult r = vkCreateGraphicsPipelines(v->device, VK_NULL_HANDLE, 1, &gpci, NULL, &v->pipeline);
    vkDestroyShaderModule(v->device, vert_mod, NULL);
    vkDestroyShaderModule(v->device, frag_mod, NULL);
    return r == VK_SUCCESS;
}

static void vk_destroy_swapchain(VkCtx *v) {
    for (uint32_t i = 0; i < v->sc_count; i++) {
        vkDestroyFramebuffer(v->device, v->sc_fbs[i], NULL);
        vkDestroyImageView(v->device, v->sc_views[i], NULL);
        v->sc_fbs[i] = VK_NULL_HANDLE;
        v->sc_views[i] = VK_NULL_HANDLE;
    }
    v->sc_count = 0;
    if (v->swapchain) vkDestroySwapchainKHR(v->device, v->swapchain, NULL);
    v->swapchain = VK_NULL_HANDLE;
}

static uint32_t clamp_u32(uint32_t val, uint32_t lo, uint32_t hi) {
    return val < lo ? lo : (val > hi ? hi : val);
}

static VkFlags pick_composite_alpha(VkFlags supported) {
    const VkFlags order[4] = {
        VK_COMPOSITE_ALPHA_OPAQUE_BIT_KHR, VK_COMPOSITE_ALPHA_PRE_MULTIPLIED_BIT_KHR,
        VK_COMPOSITE_ALPHA_POST_MULTIPLIED_BIT_KHR, VK_COMPOSITE_ALPHA_INHERIT_BIT_KHR
    };
    for (int i = 0; i < 4; i++) {
        if (supported & order[i]) return order[i];
    }
    return VK_COMPOSITE_ALPHA_OPAQUE_BIT_KHR;
}

static bool vk_create_sc_views(VkCtx *v, uint32_t n) {
    v->sc_count = n;
    for (uint32_t i = 0; i < n; i++) {
        VkImageViewCreateInfo ivci = {0};
        ivci.sType = VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO;
        ivci.image = v->sc_imgs[i]; ivci.viewType = VK_IMAGE_VIEW_TYPE_2D;
        ivci.format = v->target_format;
        ivci.subresourceRange.aspectMask = VK_IMAGE_ASPECT_COLOR_BIT;
        ivci.subresourceRange.levelCount = 1; ivci.subresourceRange.layerCount = 1;
        VkFramebufferCreateInfo fbci = {
            VK_STRUCTURE_TYPE_FRAMEBUFFER_CREATE_INFO, NULL, 0,
            v->render_pass, 1, &v->sc_views[i], v->extent.width, v->extent.height, 1
        };
        if (vkCreateImageView(v->device, &ivci, NULL, &v->sc_views[i]) != VK_SUCCESS ||
            vkCreateFramebuffer(v->device, &fbci, NULL, &v->sc_fbs[i]) != VK_SUCCESS) {
            vk_destroy_swapchain(v);
            return false;
        }
    }
    return true;
}

static bool vk_create_swapchain(VkCtx *v) {
    VkSurfaceCapabilitiesKHR caps;
    int fw = 0, fh = 0;
    glfwGetFramebufferSize(v->win, &fw, &fh);
    if (fw <= 0 || fh <= 0 ||
        vkGetPhysicalDeviceSurfaceCapabilitiesKHR(v->phys, v->surface, &caps) != VK_SUCCESS) return false;
    VkExtent2D ext = {
        clamp_u32((uint32_t)fw, caps.minImageExtent.width, caps.maxImageExtent.width),
        clamp_u32((uint32_t)fh, caps.minImageExtent.height, caps.maxImageExtent.height)
    };
    if (caps.currentExtent.width != UINT32_MAX && caps.currentExtent.width > 0) ext = caps.currentExtent;
    v->extent = ext;
    uint32_t img_cnt = clamp_u32(caps.minImageCount + 1, 1,
                                 (caps.maxImageCount > 0 && caps.maxImageCount < MAX_SC_IMAGES) ? caps.maxImageCount : MAX_SC_IMAGES);

    VkSwapchainCreateInfoKHR sci = {0};
    sci.sType = VK_STRUCTURE_TYPE_SWAPCHAIN_CREATE_INFO_KHR;
    sci.surface = v->surface; sci.minImageCount = img_cnt;
    sci.imageFormat = v->target_format; sci.imageColorSpace = v->target_color_space;
    sci.imageExtent = ext; sci.imageArrayLayers = 1;
    sci.imageUsage = VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT;
    sci.preTransform = caps.currentTransform;
    sci.compositeAlpha = pick_composite_alpha(caps.supportedCompositeAlpha);
    sci.presentMode = VK_PRESENT_MODE_FIFO_KHR; sci.clipped = VK_TRUE;
    if (vkCreateSwapchainKHR(v->device, &sci, NULL, &v->swapchain) != VK_SUCCESS) return false;

    uint32_t n = 0;
    if (vkGetSwapchainImagesKHR(v->device, v->swapchain, &n, NULL) != VK_SUCCESS || n == 0 || n > MAX_SC_IMAGES ||
        vkGetSwapchainImagesKHR(v->device, v->swapchain, &n, v->sc_imgs) != VK_SUCCESS) {
        vk_destroy_swapchain(v);
        return false;
    }
    return vk_create_sc_views(v, n);
}

static bool vk_pick_device(VkCtx *v) {
    uint32_t dcnt = 0;
    if (vkEnumeratePhysicalDevices(v->instance, &dcnt, NULL) != VK_SUCCESS || dcnt == 0) return false;
    if (dcnt > 16) dcnt = 16;
    VkPhysicalDevice devs[16];
    VkResult er = vkEnumeratePhysicalDevices(v->instance, &dcnt, devs);
    if (er != VK_SUCCESS && er != 5 /* VK_INCOMPLETE */) return false;

    int best_score = -1;
    for (uint32_t d = 0; d < dcnt; d++) {
        VkPhysicalDeviceProperties props;
        vkGetPhysicalDeviceProperties(devs[d], &props);
        uint32_t qcnt = 16;
        VkQueueFamilyProperties qps[16];
        vkGetPhysicalDeviceQueueFamilyProperties(devs[d], &qcnt, qps);
        for (uint32_t q = 0; q < qcnt; q++) {
            if (!(qps[q].queueFlags & VK_QUEUE_GRAPHICS_BIT)) continue;
            if (!v->headless) {
                VkBool32 pres = VK_FALSE;
                if (vkGetPhysicalDeviceSurfaceSupportKHR(devs[d], q, v->surface, &pres) != VK_SUCCESS || !pres) continue;
            }
            int score = (props.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU) ? 100 : 10;
            if (score > best_score) {
                best_score = score;
                v->phys = devs[d];
                v->queue_family = q;
                snprintf(v->gpu_name, sizeof(v->gpu_name), "%s", props.deviceName);
            }
            break;
        }
    }
    return v->phys != NULL;
}

static bool vk_init_sync_and_buffers(VkCtx *v) {
    VkCommandPoolCreateInfo cpci = {VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, NULL, VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT, v->queue_family};
    if (vkCreateCommandPool(v->device, &cpci, NULL, &v->cmd_pool) != VK_SUCCESS) return false;
    VkCommandBufferAllocateInfo cbai = {VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, NULL, v->cmd_pool, VK_COMMAND_BUFFER_LEVEL_PRIMARY, 1};
    if (vkAllocateCommandBuffers(v->device, &cbai, &v->cmd_buf) != VK_SUCCESS) return false;

    VkFenceCreateInfo fci = {VK_STRUCTURE_TYPE_FENCE_CREATE_INFO, NULL, VK_FENCE_CREATE_SIGNALED_BIT};
    VkSemaphoreCreateInfo sci = {VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO, NULL, 0};
    if (vkCreateFence(v->device, &fci, NULL, &v->fence) != VK_SUCCESS ||
        vkCreateSemaphore(v->device, &sci, NULL, &v->sem_avail) != VK_SUCCESS) return false;
    for (uint32_t i = 0; i < MAX_SC_IMAGES; i++) {
        if (vkCreateSemaphore(v->device, &sci, NULL, &v->sem_done[i]) != VK_SUCCESS) return false;
    }

    VkDeviceSize inst_bytes = (VkDeviceSize)MAX_INSTANCES * sizeof(GpuInstance);
    if (!vk_create_buf(v, inst_bytes, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT,
                       VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT,
                       &v->inst_buf, &v->inst_mem)) return false;
    if (vkMapMemory(v->device, v->inst_mem, 0, inst_bytes, 0, (void **)&v->inst_mapped) != VK_SUCCESS ||
        !v->inst_mapped) return false;

    VkDeviceSize atlas_bytes = (VkDeviceSize)ATLAS_SIZE * ATLAS_SIZE;
    if (!vk_create_buf(v, atlas_bytes, VK_BUFFER_USAGE_TRANSFER_SRC_BIT,
                       VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT,
                       &v->atlas_stage, &v->atlas_stage_mem)) return false;
    if (vkMapMemory(v->device, v->atlas_stage_mem, 0, atlas_bytes, 0, &v->atlas_stage_mapped) != VK_SUCCESS ||
        !v->atlas_stage_mapped) return false;
    return vk_create_img(v, ATLAS_SIZE, ATLAS_SIZE, VK_FORMAT_R8_UNORM,
                         VK_IMAGE_USAGE_TRANSFER_DST_BIT | VK_IMAGE_USAGE_SAMPLED_BIT,
                         &v->atlas_img, &v->atlas_mem, &v->atlas_view);
}

static bool vk_init_descriptors(VkCtx *v) {
    VkSamplerCreateInfo samp = {0};
    samp.sType = VK_STRUCTURE_TYPE_SAMPLER_CREATE_INFO;
    samp.magFilter = VK_FILTER_LINEAR; samp.minFilter = VK_FILTER_LINEAR;
    samp.addressModeU = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE;
    samp.addressModeV = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE;
    samp.addressModeW = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE;
    if (vkCreateSampler(v->device, &samp, NULL, &v->atlas_sampler) != VK_SUCCESS) return false;

    VkDescriptorSetLayoutBinding bnds[2] = {
        {0, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1, VK_SHADER_STAGE_VERTEX_BIT, NULL},
        {1, VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, 1, VK_SHADER_STAGE_FRAGMENT_BIT, NULL}
    };
    VkDescriptorSetLayoutCreateInfo dslci = {VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, NULL, 0, 2, bnds};
    if (vkCreateDescriptorSetLayout(v->device, &dslci, NULL, &v->dsl) != VK_SUCCESS) return false;

    VkPushConstantRange pcr = {VK_SHADER_STAGE_VERTEX_BIT, 0, 16};
    VkPipelineLayoutCreateInfo plci = {VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, NULL, 0, 1, &v->dsl, 1, &pcr};
    if (vkCreatePipelineLayout(v->device, &plci, NULL, &v->pipe_layout) != VK_SUCCESS) return false;

    VkDescriptorPoolSize psizes[2] = {{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1}, {VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, 1}};
    VkDescriptorPoolCreateInfo dpci = {VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, NULL, 0, 1, 2, psizes};
    if (vkCreateDescriptorPool(v->device, &dpci, NULL, &v->dpool) != VK_SUCCESS) return false;

    VkDescriptorSetAllocateInfo dsai = {VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, NULL, v->dpool, 1, &v->dsl};
    if (vkAllocateDescriptorSets(v->device, &dsai, &v->dset) != VK_SUCCESS) return false;

    VkDescriptorBufferInfo dbi = {v->inst_buf, 0, (VkDeviceSize)MAX_INSTANCES * sizeof(GpuInstance)};
    VkDescriptorImageInfo dii = {v->atlas_sampler, v->atlas_view, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL};
    VkWriteDescriptorSet writes[2] = {
        {VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, NULL, v->dset, 0, 0, 1, VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, NULL, &dbi, NULL},
        {VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, NULL, v->dset, 1, 0, 1, VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, &dii, NULL, NULL}
    };
    vkUpdateDescriptorSets(v->device, 2, writes, 0, NULL);
    return true;
}

static bool vk_init_headless_target(VkCtx *v, uint32_t off_w, uint32_t off_h) {
    v->target_format = VK_FORMAT_R8G8B8A8_SRGB;
    v->extent.width = off_w; v->extent.height = off_h;
    if (!vk_build_pipeline(v, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL)) return false;
    if (!vk_create_img(v, off_w, off_h, v->target_format,
                       VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT | VK_IMAGE_USAGE_TRANSFER_SRC_BIT,
                       &v->off_img, &v->off_mem, &v->off_view)) return false;
    VkFramebufferCreateInfo fbci = {VK_STRUCTURE_TYPE_FRAMEBUFFER_CREATE_INFO, NULL, 0, v->render_pass, 1, &v->off_view, off_w, off_h, 1};
    if (vkCreateFramebuffer(v->device, &fbci, NULL, &v->off_fb) != VK_SUCCESS) return false;
    VkDeviceSize rb_sz = (VkDeviceSize)off_w * off_h * 4;
    if (!vk_create_buf(v, rb_sz, VK_BUFFER_USAGE_TRANSFER_DST_BIT,
                       VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT,
                       &v->readback_buf, &v->readback_mem)) return false;
    return vkMapMemory(v->device, v->readback_mem, 0, rb_sz, 0, &v->readback_mapped) == VK_SUCCESS && v->readback_mapped;
}

static bool vk_init_surface_target(VkCtx *v) {
    uint32_t fcnt = 0;
    if (vkGetPhysicalDeviceSurfaceFormatsKHR(v->phys, v->surface, &fcnt, NULL) != VK_SUCCESS || fcnt == 0) return false;
    if (fcnt > 32) fcnt = 32;
    VkSurfaceFormatKHR fmts[32];
    VkResult fr = vkGetPhysicalDeviceSurfaceFormatsKHR(v->phys, v->surface, &fcnt, fmts);
    if (fr != VK_SUCCESS && fr != 5) return false;
    v->target_format = fmts[0].format;
    v->target_color_space = fmts[0].colorSpace;
    for (uint32_t i = 0; i < fcnt; i++) {
        if (fmts[i].format == VK_FORMAT_B8G8R8A8_SRGB || fmts[i].format == VK_FORMAT_R8G8B8A8_SRGB) {
            v->target_format = fmts[i].format;
            v->target_color_space = fmts[i].colorSpace;
            break;
        }
    }
    return vk_build_pipeline(v, VK_IMAGE_LAYOUT_PRESENT_SRC_KHR) && vk_create_swapchain(v);
}

static bool vk_init_target(VkCtx *v, uint32_t off_w, uint32_t off_h) {
    return v->headless ? vk_init_headless_target(v, off_w, off_h) : vk_init_surface_target(v);
}

static void vk_destroy(VkCtx *v) {
    if (v->device) {
        vkDeviceWaitIdle(v->device);
        vk_destroy_swapchain(v);
        vkDestroyFramebuffer(v->device, v->off_fb, NULL);
        vkDestroyImageView(v->device, v->off_view, NULL);
        vkDestroyImage(v->device, v->off_img, NULL);
        vkFreeMemory(v->device, v->off_mem, NULL);
        vkDestroyBuffer(v->device, v->readback_buf, NULL);
        vkFreeMemory(v->device, v->readback_mem, NULL);
        vkDestroyPipeline(v->device, v->pipeline, NULL);
        vkDestroyRenderPass(v->device, v->render_pass, NULL);
        vkDestroyDescriptorPool(v->device, v->dpool, NULL);
        vkDestroyPipelineLayout(v->device, v->pipe_layout, NULL);
        vkDestroyDescriptorSetLayout(v->device, v->dsl, NULL);
        vkDestroySampler(v->device, v->atlas_sampler, NULL);
        vkDestroyImageView(v->device, v->atlas_view, NULL);
        vkDestroyImage(v->device, v->atlas_img, NULL);
        vkFreeMemory(v->device, v->atlas_mem, NULL);
        vkDestroyBuffer(v->device, v->atlas_stage, NULL);
        vkFreeMemory(v->device, v->atlas_stage_mem, NULL);
        vkDestroyBuffer(v->device, v->inst_buf, NULL);
        vkFreeMemory(v->device, v->inst_mem, NULL);
        for (uint32_t i = 0; i < MAX_SC_IMAGES; i++) vkDestroySemaphore(v->device, v->sem_done[i], NULL);
        vkDestroySemaphore(v->device, v->sem_avail, NULL);
        vkDestroyFence(v->device, v->fence, NULL);
        vkDestroyCommandPool(v->device, v->cmd_pool, NULL);
        vkDestroyDevice(v->device, NULL);
    }
    if (v->instance) {
        if (v->surface) vkDestroySurfaceKHR(v->instance, v->surface, NULL);
        vkDestroyInstance(v->instance, NULL);
    }
    memset(v, 0, sizeof(*v));
}

static bool vk_init(VkCtx *v, bool headless, GLFWwindow *win, uint32_t off_w, uint32_t off_h) {
    memset(v, 0, sizeof(*v));
    v->headless = headless;
    v->win = win;

    VkApplicationInfo app = {VK_STRUCTURE_TYPE_APPLICATION_INFO, NULL, "Rama-Rune Studio", VK_MAKE_VERSION(0, 5, 0), "Rama-Rune Vulkan", VK_MAKE_VERSION(0, 5, 0), VK_API_VERSION_1_1};
    uint32_t ext_cnt = 0;
    const char **exts = headless ? NULL : glfwGetRequiredInstanceExtensions(&ext_cnt);
    if (!headless && (!exts || ext_cnt == 0)) return false;

    VkInstanceCreateInfo ici = {VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, NULL, 0, &app, 0, NULL, ext_cnt, exts};
    if (vkCreateInstance(&ici, NULL, &v->instance) != VK_SUCCESS) return false;
    if (!headless && glfwCreateWindowSurface(v->instance, win, NULL, &v->surface) != VK_SUCCESS) goto fail;
    if (!vk_pick_device(v)) goto fail;
    vkGetPhysicalDeviceMemoryProperties(v->phys, &v->mem_props);

    float prio = 1.0f;
    VkDeviceQueueCreateInfo dqci = {VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, NULL, 0, v->queue_family, 1, &prio};
    const char *dev_exts[1] = {"VK_KHR_swapchain"};
    VkDeviceCreateInfo dci = {VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, NULL, 0, 1, &dqci, 0, NULL, headless ? 0U : 1U, headless ? NULL : dev_exts, NULL};
    if (vkCreateDevice(v->phys, &dci, NULL, &v->device) != VK_SUCCESS) goto fail;
    vkGetDeviceQueue(v->device, v->queue_family, 0, &v->queue);

    if (!vk_init_sync_and_buffers(v) || !vk_init_descriptors(v) || !vk_init_target(v, off_w, off_h)) goto fail;
    return true;
fail:
    vk_destroy(v);
    return false;
}

static void vk_record_atlas_upload(VkCtx *v, GlyphAtlas *atlas) {
    if (!atlas->dirty && v->atlas_initialized) return;
    memcpy(v->atlas_stage_mapped, atlas->pixels, (size_t)ATLAS_SIZE * ATLAS_SIZE);
    VkImageMemoryBarrier b1 = {0};
    b1.sType = VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER;
    b1.srcAccessMask = v->atlas_initialized ? VK_ACCESS_SHADER_READ_BIT : 0;
    b1.dstAccessMask = VK_ACCESS_TRANSFER_WRITE_BIT;
    b1.oldLayout = v->atlas_initialized ? VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL : VK_IMAGE_LAYOUT_UNDEFINED;
    b1.newLayout = VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL;
    b1.srcQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED; b1.dstQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED;
    b1.image = v->atlas_img;
    b1.subresourceRange.aspectMask = VK_IMAGE_ASPECT_COLOR_BIT;
    b1.subresourceRange.levelCount = 1; b1.subresourceRange.layerCount = 1;
    vkCmdPipelineBarrier(v->cmd_buf,
                         v->atlas_initialized ? VK_PIPELINE_STAGE_FRAGMENT_SHADER_BIT : VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT,
                         VK_PIPELINE_STAGE_TRANSFER_BIT, 0, 0, NULL, 0, NULL, 1, &b1);

    VkBufferImageCopy reg = {0};
    reg.imageSubresource.aspectMask = VK_IMAGE_ASPECT_COLOR_BIT; reg.imageSubresource.layerCount = 1;
    reg.imageExtent.width = ATLAS_SIZE; reg.imageExtent.height = ATLAS_SIZE; reg.imageExtent.depth = 1;
    vkCmdCopyBufferToImage(v->cmd_buf, v->atlas_stage, v->atlas_img, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, 1, &reg);

    VkImageMemoryBarrier b2 = b1;
    b2.srcAccessMask = VK_ACCESS_TRANSFER_WRITE_BIT; b2.dstAccessMask = VK_ACCESS_SHADER_READ_BIT;
    b2.oldLayout = VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL; b2.newLayout = VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL;
    vkCmdPipelineBarrier(v->cmd_buf, VK_PIPELINE_STAGE_TRANSFER_BIT, VK_PIPELINE_STAGE_FRAGMENT_SHADER_BIT,
                         0, 0, NULL, 0, NULL, 1, &b2);
    atlas->dirty = false;
    v->atlas_initialized = true;
}

static bool vk_recreate_swapchain(VkCtx *v) {
    vkDeviceWaitIdle(v->device);
    vk_destroy_swapchain(v);
    return vk_create_swapchain(v);
}

static void vk_record_draw_cmds(VkCtx *v, const PaintFrame *f, GlyphAtlas *atlas,
                                uint32_t img_idx, uint32_t inst_cnt) {
    vkResetCommandBuffer(v->cmd_buf, 0);
    VkCommandBufferBeginInfo bi = {VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, NULL, VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT, NULL};
    vkBeginCommandBuffer(v->cmd_buf, &bi);
    vk_record_atlas_upload(v, atlas);

    VkClearValue clear = {{{0.0f, 0.0f, 0.0f, 1.0f}}};
    unpack_rgba_lin(f->hdr.bg_rgba, clear.color.float32);
    clear.color.float32[3] = 1.0f;

    VkRenderPassBeginInfo rpbi = {VK_STRUCTURE_TYPE_RENDER_PASS_BEGIN_INFO, NULL, v->render_pass,
                                  v->headless ? v->off_fb : v->sc_fbs[img_idx], {{0, 0}, v->extent}, 1, &clear};
    vkCmdBeginRenderPass(v->cmd_buf, &rpbi, VK_SUBPASS_CONTENTS_INLINE);
    vkCmdBindPipeline(v->cmd_buf, VK_PIPELINE_BIND_POINT_GRAPHICS, v->pipeline);
    vkCmdBindDescriptorSets(v->cmd_buf, VK_PIPELINE_BIND_POINT_GRAPHICS, v->pipe_layout, 0, 1, &v->dset, 0, NULL);
    VkViewport vp = {0.0f, 0.0f, (float)v->extent.width, (float)v->extent.height, 0.0f, 1.0f};
    VkRect2D sc = {{0, 0}, v->extent};
    vkCmdSetViewport(v->cmd_buf, 0, 1, &vp);
    vkCmdSetScissor(v->cmd_buf, 0, 1, &sc);
    float pc[4] = {(float)v->extent.width, (float)v->extent.height, 0.0f, 0.0f};
    vkCmdPushConstants(v->cmd_buf, v->pipe_layout, VK_SHADER_STAGE_VERTEX_BIT, 0, 16, pc);
    if (inst_cnt > 0) vkCmdDraw(v->cmd_buf, 6, inst_cnt, 0, 0);
    vkCmdEndRenderPass(v->cmd_buf);

    if (v->headless) {
        VkBufferImageCopy cp = {0};
        cp.imageSubresource.aspectMask = VK_IMAGE_ASPECT_COLOR_BIT; cp.imageSubresource.layerCount = 1;
        cp.imageExtent.width = v->extent.width; cp.imageExtent.height = v->extent.height; cp.imageExtent.depth = 1;
        vkCmdCopyImageToBuffer(v->cmd_buf, v->off_img, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, v->readback_buf, 1, &cp);
        VkMemoryBarrier hb = {VK_STRUCTURE_TYPE_MEMORY_BARRIER, NULL, VK_ACCESS_TRANSFER_WRITE_BIT, VK_ACCESS_HOST_READ_BIT};
        vkCmdPipelineBarrier(v->cmd_buf, VK_PIPELINE_STAGE_TRANSFER_BIT, VK_PIPELINE_STAGE_HOST_BIT,
                             0, 1, &hb, 0, NULL, 0, NULL);
    }
    vkEndCommandBuffer(v->cmd_buf);
}

// Returns 1 if rendered, 0 if skipped (minimized/recreating, keep dirty), -1 on fatal error.
static int vk_render_frame(VkCtx *v, const PaintFrame *f, GlyphAtlas *atlas) {
    uint32_t img_idx = 0;
    if (!v->headless) {
        if (!v->swapchain && !vk_recreate_swapchain(v)) return 0;
        vkWaitForFences(v->device, 1, &v->fence, VK_TRUE, UINT64_MAX);
        VkResult ar = vkAcquireNextImageKHR(v->device, v->swapchain, UINT64_MAX, v->sem_avail, VK_NULL_HANDLE, &img_idx);
        if (ar == VK_ERROR_OUT_OF_DATE_KHR) { (void)vk_recreate_swapchain(v); return 0; }
        if ((ar != VK_SUCCESS && ar != VK_SUBOPTIMAL_KHR) || img_idx >= v->sc_count) return -1;
    } else {
        vkWaitForFences(v->device, 1, &v->fence, VK_TRUE, UINT64_MAX);
    }
    vkResetFences(v->device, 1, &v->fence);

    float sx = (float)v->extent.width / (float)f->hdr.width;
    float sy = (float)v->extent.height / (float)f->hdr.height;
    uint32_t inst_cnt = build_instances(f, atlas, sx, sy, v->inst_mapped, MAX_INSTANCES);
    vk_record_draw_cmds(v, f, atlas, img_idx, inst_cnt);

    VkFlags wait_stage = VK_PIPELINE_STAGE_COLOR_ATTACHMENT_OUTPUT_BIT;
    VkSubmitInfo si = {VK_STRUCTURE_TYPE_SUBMIT_INFO, NULL, 0, NULL, NULL, 1, &v->cmd_buf, 0, NULL};
    if (!v->headless) {
        si.waitSemaphoreCount = 1; si.pWaitSemaphores = &v->sem_avail;
        si.pWaitDstStageMask = &wait_stage;
        si.signalSemaphoreCount = 1; si.pSignalSemaphores = &v->sem_done[img_idx];
    }
    if (vkQueueSubmit(v->queue, 1, &si, v->fence) != VK_SUCCESS) return -1;
    if (v->headless) { vkWaitForFences(v->device, 1, &v->fence, VK_TRUE, UINT64_MAX); return 1; }

    VkPresentInfoKHR pi = {VK_STRUCTURE_TYPE_PRESENT_INFO_KHR, NULL, 1, &v->sem_done[img_idx], 1, &v->swapchain, &img_idx, NULL};
    VkResult pr = vkQueuePresentKHR(v->queue, &pi);
    if (pr == VK_ERROR_OUT_OF_DATE_KHR || pr == VK_SUBOPTIMAL_KHR) (void)vk_recreate_swapchain(v);
    return 1;
}

// =============================================================================
// 7. PNG Writer & Live / Headless Runners
// =============================================================================

static bool save_rgba_png(const char *path, const uint8_t *rgba, uint32_t w, uint32_t h) {
    FILE *fp = fopen(path, "wb");
    if (!fp) return false;
    png_bytep *volatile rows = NULL;
    png_structp png = png_create_write_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
    png_infop info = png ? png_create_info_struct(png) : NULL;
    if (!png || !info || setjmp(png_jmpbuf(png))) {
        free(rows);
        if (png) png_destroy_write_struct(&png, &info);
        fclose(fp);
        return false;
    }
    rows = (png_bytep *)malloc((size_t)h * sizeof(png_bytep));
    if (!rows) {
        png_destroy_write_struct(&png, &info);
        fclose(fp);
        return false;
    }
    png_init_io(png, fp);
    png_set_IHDR(png, info, w, h, 8, PNG_COLOR_TYPE_RGBA, PNG_INTERLACE_NONE,
                 PNG_COMPRESSION_TYPE_BASE, PNG_FILTER_TYPE_BASE);
    png_write_info(png, info);
    for (uint32_t y = 0; y < h; y++) rows[y] = (png_bytep)(rgba + (size_t)y * w * 4);
    png_write_image(png, rows);
    png_write_end(png, NULL);
    free(rows);
    png_destroy_write_struct(&png, &info);
    fclose(fp);
    return true;
}

typedef struct {
    PaintFrame *frame;
    bool dirty;
    int pending_click;
    int click_x, click_y;
    int pending_action;
} LiveApp;

static void on_mouse_button(GLFWwindow *win, int button, int action, int mods) {
    if (button != GLFW_MOUSE_BUTTON_LEFT || action != GLFW_PRESS) return;
    LiveApp *la = (LiveApp *)glfwGetWindowUserPointer(win);
    double cx = 0, cy = 0;
    int ww = 0, wh = 0;
    glfwGetCursorPos(win, &cx, &cy);
    glfwGetWindowSize(win, &ww, &wh);
    if (ww <= 0 || wh <= 0) return;
    la->click_x = (int)lround((cx / (double)ww) * (double)la->frame->hdr.width);
    la->click_y = (int)lround((cy / (double)wh) * (double)la->frame->hdr.height);
    la->pending_click = 1;
}

static void on_key(GLFWwindow *win, int key, int scancode, int action, int mods) {
    if (action != GLFW_PRESS) return;
    LiveApp *la = (LiveApp *)glfwGetWindowUserPointer(win);
    if (key == GLFW_KEY_ESCAPE) { glfwSetWindowShouldClose(win, 1); return; }
    if (key == GLFW_KEY_T) la->pending_action = 1;
    else if (key == GLFW_KEY_1) la->pending_action = 20;
    else if (key == GLFW_KEY_2) la->pending_action = 21;
    else if (key == GLFW_KEY_3) la->pending_action = 22;
    else if (key == GLFW_KEY_SPACE) la->pending_action = 30;
}

static void on_resize(GLFWwindow *win, int w, int h) {
    LiveApp *la = (LiveApp *)glfwGetWindowUserPointer(win);
    la->dirty = true;
}

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static int run_headless_snap(PaintFrame *frame, GlyphAtlas *atlas, const char *snap_png, uint32_t scale) {
    uint32_t ow = frame->hdr.width * scale;
    uint32_t oh = frame->hdr.height * scale;
    if (ow == 0 || oh == 0 || ow > 16384 || oh > 16384) return 1;
    VkCtx vk;
    if (!vk_init(&vk, true, NULL, ow, oh)) return 1;
    bool ok = (vk_render_frame(&vk, frame, atlas) == 1) &&
              save_rgba_png(snap_png, (const uint8_t *)vk.readback_mapped, ow, oh);
    printf("[rune-gpu] GPU=%s rendered %ux%u -> %s (%s)\n", vk.gpu_name, ow, oh, snap_png, ok ? "OK" : "FAIL");
    vk_destroy(&vk);
    return ok ? 0 : 1;
}

static bool live_step_brain(LiveApp *la, RamaBrain *brain, PaintFrame *frame, double *last_t) {
    char cmd[64];
    if (la->pending_click) {
        snprintf(cmd, sizeof(cmd), "CLICK %d %d\n", la->click_x, la->click_y);
        la->pending_click = 0;
        if (!brain_cmd(brain, cmd, frame)) return false;
        la->dirty = true; *last_t = now_ms();
    }
    if (la->pending_action) {
        snprintf(cmd, sizeof(cmd), "ACTION %d\n", la->pending_action);
        la->pending_action = 0;
        if (!brain_cmd(brain, cmd, frame)) return false;
        la->dirty = true; *last_t = now_ms();
    }
    if (frame->hdr.active_springs > 0) {
        double now = now_ms();
        int dt = (int)lround(now - *last_t);
        dt = dt < 8 ? 8 : (dt > 33 ? 33 : dt);
        *last_t = now;
        snprintf(cmd, sizeof(cmd), "FRAME %d\n", dt);
        if (!brain_cmd(brain, cmd, frame)) return false;
        la->dirty = true;
    }
    return true;
}

static int run_live_window(RamaBrain *brain, PaintFrame *frame, GlyphAtlas *atlas) {
    if (!glfwInit()) { fprintf(stderr, "[rune-gpu] glfwInit failed\n"); return 1; }
    glfwWindowHint(GLFW_CLIENT_API, GLFW_NO_API);
    glfwWindowHint(GLFW_RESIZABLE, GLFW_TRUE);
    GLFWwindow *win = glfwCreateWindow((int)frame->hdr.width, (int)frame->hdr.height,
                                       "Rama-Rune Studio · Vulkan GPU", NULL, NULL);
    if (!win) { glfwTerminate(); return 1; }
    VkCtx vk;
    if (!vk_init(&vk, false, win, 0, 0)) { glfwDestroyWindow(win); glfwTerminate(); return 1; }
    printf("[rune-gpu] Native Vulkan window live on %s (%ux%u)\n", vk.gpu_name, vk.extent.width, vk.extent.height);
    fflush(stdout);

    LiveApp la = {frame, true, 0, 0, 0, 0};
    glfwSetWindowUserPointer(win, &la);
    glfwSetMouseButtonCallback(win, on_mouse_button);
    glfwSetKeyCallback(win, on_key);
    glfwSetFramebufferSizeCallback(win, on_resize);

    double last_t = now_ms();
    char title[320];
    while (!glfwWindowShouldClose(win)) {
        if (!live_step_brain(&la, brain, frame, &last_t)) break;
        if (la.dirty) {
            int rr = vk_render_frame(&vk, frame, atlas);
            if (rr < 0) break;
            if (rr > 0) {
                snprintf(title, sizeof(title), "Rama-Rune Studio · %s · %s (commits:%u frames:%u)",
                         vk.gpu_name, frame->hdr.active_springs > 0 ? "ANIMATING" : "IDLE",
                         frame->hdr.commit_count, frame->hdr.frame_count);
                glfwSetWindowTitle(win, title);
                la.dirty = false;
            }
        }
        if (frame->hdr.active_springs == 0) { glfwWaitEvents(); last_t = now_ms(); }
        else glfwPollEvents();
    }
    vk_destroy(&vk);
    glfwDestroyWindow(win);
    glfwTerminate();
    return 0;
}

typedef struct {
    const char *app_bin;
    const char *snap_png;
    const char *scene;
    uint32_t scale;
} CliOpts;

static bool valid_scene_name(const char *s) {
    size_t n = strlen(s);
    if (n == 0 || n > 48) return false;
    for (size_t i = 0; i < n; i++) {
        if (s[i] == '\n' || s[i] == '\r' || s[i] == ' ') return false;
    }
    return true;
}

static bool parse_cli(int argc, char **argv, CliOpts *o) {
    o->app_bin = NULL; o->snap_png = NULL; o->scene = NULL; o->scale = 2;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--app") == 0 && i + 1 < argc) o->app_bin = argv[++i];
        else if (strcmp(argv[i], "--snap-png") == 0 && i + 1 < argc) o->snap_png = argv[++i];
        else if (strcmp(argv[i], "--scene") == 0 && i + 1 < argc) o->scene = argv[++i];
        else if (strcmp(argv[i], "--scale") == 0 && i + 1 < argc) {
            int s = atoi(argv[++i]);
            if (s < 1 || s > 4) { fprintf(stderr, "[rune-gpu] scale must be 1..4\n"); return false; }
            o->scale = (uint32_t)s;
        } else {
            fprintf(stderr, "Usage: rune-gpu --app <rama-binary> [--snap-png <out.png>] [--scene <name>] [--scale 1..4]\n");
            return false;
        }
    }
    if (!o->app_bin) { fprintf(stderr, "[rune-gpu] missing --app <rama-binary>\n"); return false; }
    if (o->scene && !valid_scene_name(o->scene)) { fprintf(stderr, "[rune-gpu] invalid --scene name\n"); return false; }
    return true;
}

int main(int argc, char **argv) {
    signal(SIGPIPE, SIG_IGN);
    CliOpts o;
    if (!parse_cli(argc, argv, &o)) return 2;

    RamaBrain brain = {-1, -1, -1};
    PaintFrame frame = {0};
    GlyphAtlas atlas = {0};
    int rc = 1;
    if (!brain_start(&brain, o.app_bin)) { fprintf(stderr, "[rune-gpu] failed to spawn %s\n", o.app_bin); goto done; }

    char init_cmd[80];
    if (o.scene) snprintf(init_cmd, sizeof(init_cmd), "SCENE %s\n", o.scene);
    else snprintf(init_cmd, sizeof(init_cmd), "INIT\n");
    if (!brain_cmd(&brain, init_cmd, &frame) || !atlas_init(&atlas)) goto done;

    rc = o.snap_png ? run_headless_snap(&frame, &atlas, o.snap_png, o.scale)
                    : run_live_window(&brain, &frame, &atlas);
done:
    atlas_free(&atlas);
    free(frame.nodes);
    free(frame.strs);
    brain_stop(&brain);
    return rc;
}
