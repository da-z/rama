#version 450

// Exact 128-byte device-pixel Instance ABI (matching anomalyco/rune `rune-paint`)
struct Instance {
    vec4 rect;      // x, y, w, h in device pixels
    vec4 fill;      // linear RGBA
    vec4 stroke;    // linear RGBA
    vec4 uv_rect;   // u0, v0, u1, v1 in R8 glyph atlas
    vec4 params;    // x=radius_px, y=stroke_px, z=blur_px, w=kind (0=rect, 1=glyph, 2=shadow)
    vec4 clip_rect; // cx, cy, cw, ch in device pixels
    vec4 extra0;    // reserved
    vec4 extra1;    // reserved
};

layout(std430, set = 0, binding = 0) readonly buffer InstanceBuf {
    Instance instances[];
};

layout(push_constant) uniform Push {
    vec2 viewport;  // device pixel width, height
    vec2 _pad;
} pc;

layout(location = 0) out vec2 v_local;      // pixel offset relative to rect center
layout(location = 1) out vec2 v_half;       // rect half-size in device pixels
layout(location = 2) out vec4 v_fill;
layout(location = 3) out vec4 v_stroke;
layout(location = 4) out vec2 v_uv;
layout(location = 5) out vec4 v_params;
layout(location = 6) out vec2 v_screen_pos;
layout(location = 7) out vec4 v_clip;

void main() {
    Instance inst = instances[gl_InstanceIndex];
    const vec2 corners[6] = vec2[](
        vec2(0.0, 0.0), vec2(1.0, 0.0), vec2(1.0, 1.0),
        vec2(0.0, 0.0), vec2(1.0, 1.0), vec2(0.0, 1.0)
    );
    vec2 c = corners[gl_VertexIndex];
    float kind = inst.params.w;
    float pad = (kind > 1.5) ? (inst.params.z * 2.5 + 2.0) : ((kind < 0.5) ? 1.5 : 0.0);

    vec2 rpos = inst.rect.xy;
    vec2 rsize = inst.rect.zw;
    vec2 qpos = rpos - vec2(pad);
    vec2 qsize = rsize + vec2(pad * 2.0);
    vec2 pos = qpos + c * qsize;

    vec2 ndc = (pos / pc.viewport) * 2.0 - 1.0;
    gl_Position = vec4(ndc, 0.0, 1.0);

    vec2 center = rpos + rsize * 0.5;
    v_local = pos - center;
    v_half = rsize * 0.5;
    v_fill = inst.fill;
    v_stroke = inst.stroke;
    v_uv = mix(inst.uv_rect.xy, inst.uv_rect.zw, c);
    v_params = inst.params;
    v_screen_pos = pos;
    v_clip = inst.clip_rect;
}
