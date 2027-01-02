#version 450

layout(set = 0, binding = 1) uniform sampler2D glyphAtlas;

layout(location = 0) in vec2 v_local;
layout(location = 1) in vec2 v_half;
layout(location = 2) in vec4 v_fill;
layout(location = 3) in vec4 v_stroke;
layout(location = 4) in vec2 v_uv;
layout(location = 5) in vec4 v_params;
layout(location = 6) in vec2 v_screen_pos;
layout(location = 7) in vec4 v_clip;

layout(location = 0) out vec4 out_color;

float sdRoundBox(vec2 p, vec2 b, float r) {
    float rr = min(r, min(b.x, b.y));
    vec2 q = abs(p) - b + vec2(rr);
    return min(max(q.x, q.y), 0.0) + length(max(q, 0.0)) - rr;
}

void main() {
    if (v_clip.z > 0.0 && v_clip.w > 0.0) {
        if (v_screen_pos.x < v_clip.x || v_screen_pos.y < v_clip.y ||
            v_screen_pos.x > v_clip.x + v_clip.z || v_screen_pos.y > v_clip.y + v_clip.w) {
            discard;
        }
    }

    float radius = v_params.x;
    float stroke_w = v_params.y;
    float blur = v_params.z;
    float kind = v_params.w;

    if (kind > 1.5) {
        // Kind 2: Analytical soft rounded-box drop shadow
        float d = sdRoundBox(v_local, v_half, radius);
        float sigma = max(blur * 0.55, 1.0);
        float falloff = exp(-max(d, 0.0) * max(d, 0.0) / (2.0 * sigma * sigma));
        float inner = smoothstep(sigma * 1.4, -sigma * 0.4, d);
        float a = v_fill.a * falloff * inner;
        if (a < 0.002) discard;
        out_color = vec4(v_fill.rgb, a);
        return;
    }

    if (kind > 0.5) {
        // Kind 1: R8 FreeType shelf glyph atlas sample (linear-light alpha)
        float cov = texture(glyphAtlas, v_uv).r;
        if (cov <= 0.0) discard;
        float a = pow(cov, 0.92) * v_fill.a;
        if (a < 0.002) discard;
        out_color = vec4(v_fill.rgb, a);
        return;
    }

    // Kind 0: Analytical SDF rounded rectangle + optional crisp inner hairline border
    float d = sdRoundBox(v_local, v_half, radius);
    float outer_cov = smoothstep(0.5, -0.5, d);
    if (outer_cov < 0.002) discard;

    vec4 col = v_fill;
    if (stroke_w > 0.0 && v_stroke.a > 0.001) {
        float inner_d = d + stroke_w;
        float border_t = smoothstep(-0.5, 0.5, inner_d);
        // Premultiplied-correct mix between fill and border
        vec3 rgb = mix(col.rgb * col.a, v_stroke.rgb * v_stroke.a, border_t);
        float a = mix(col.a, v_stroke.a, border_t);
        col = vec4((a > 0.0001) ? (rgb / a) : vec3(0.0), a);
    }

    float final_a = col.a * outer_cov;
    if (final_a < 0.002) discard;
    out_color = vec4(col.rgb, final_a);
}
