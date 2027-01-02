#include "rama.h"
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>

// =============================================================================
// Persistent Item-Level Content-Addressed Incremental Cache
// Stores (name_hash, sig_hash, body_hash, elf_code_off, slot_cap, code_len)
// so single-function edits skip unchanged items and patch ELF slots in-place.
// =============================================================================

void cache_load(IncCache *c, const char *path) {
    memset(c, 0, sizeof(*c));
    if (!path) return;
    int fd = open(path, O_RDONLY);
    if (fd < 0) return;
    struct stat st;
    if (fstat(fd, &st) != 0 || (size_t)st.st_size < sizeof(CacheHeader)) {
        close(fd);
        return;
    }
    if (read(fd, &c->hdr, sizeof(CacheHeader)) != (ssize_t)sizeof(CacheHeader) ||
        c->hdr.magic != RAMA_CACHE_MAGIC || c->hdr.entry_count > (1U << 20)) {
        close(fd);
        return;
    }
    size_t need = sizeof(CacheHeader) + (size_t)c->hdr.entry_count * sizeof(CacheEntry);
    if ((size_t)st.st_size < need) {
        close(fd);
        return;
    }
    c->entries = (CacheEntry *)malloc(c->hdr.entry_count * sizeof(CacheEntry));
    if (c->hdr.entry_count > 0) {
        ssize_t got = read(fd, c->entries, c->hdr.entry_count * sizeof(CacheEntry));
        if (got != (ssize_t)(c->hdr.entry_count * sizeof(CacheEntry))) {
            free(c->entries);
            c->entries = NULL;
            close(fd);
            return;
        }
    }
    close(fd);
    c->count = c->hdr.entry_count;
    uint32_t nb = 64;
    while (nb < c->count * 2 + 16) nb *= 2;
    c->ht = (uint32_t *)calloc(nb, sizeof(uint32_t));
    c->ht_mask = nb - 1;
    for (uint32_t i = 0; i < c->count; i++) {
        uint32_t idx = (uint32_t)c->entries[i].name_hash & c->ht_mask;
        while (c->ht[idx]) idx = (idx + 1) & c->ht_mask;
        c->ht[idx] = i + 1;
    }
    c->loaded = true;
}

void cache_free(IncCache *c) {
    free(c->entries);
    free(c->ht);
    memset(c, 0, sizeof(*c));
}

const CacheEntry *cache_find(const IncCache *c, uint64_t name_hash) {
    if (!c || !c->loaded || !c->ht) return NULL;
    uint32_t idx = (uint32_t)name_hash & c->ht_mask;
    while (c->ht[idx]) {
        uint32_t id = c->ht[idx] - 1;
        if (c->entries[id].name_hash == name_hash) return &c->entries[id];
        idx = (idx + 1) & c->ht_mask;
    }
    return NULL;
}

bool cache_save(const char *path, const CacheHeader *hdr, const CacheEntry *entries, uint32_t count) {
    if (!path) return true;
    char tmp_path[1024];
    int n = snprintf(tmp_path, sizeof(tmp_path), "%s.tmp.%d", path, (int)getpid());
    if (n <= 0 || (size_t)n >= sizeof(tmp_path)) return false;
    int fd = open(tmp_path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) return false;
    bool ok = (write(fd, hdr, sizeof(CacheHeader)) == (ssize_t)sizeof(CacheHeader));
    if (ok && count > 0) {
        ssize_t sz = (ssize_t)(count * sizeof(CacheEntry));
        ok = (write(fd, entries, (size_t)sz) == sz);
    }
    close(fd);
    if (!ok || rename(tmp_path, path) != 0) {
        unlink(tmp_path);
        return false;
    }
    return true;
}
