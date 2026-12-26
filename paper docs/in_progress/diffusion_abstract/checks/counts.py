"""Parameters, redundant parameters and timestep pathway of the released models (Theorem 5, Proposition 6, Tables 2 and 3).

Reads only the shapes of the weights, over HTTP.   Usage: python counts.py"""
import math, re
from weights import headers


def total(s, pattern=""):
    return sum(math.prod(v["shape"]) for k, v in s.items() if re.search(pattern, k))


def shape(s, name):
    return s[name]["shape"]


def qwen_image_21(s):
    d, din = shape(s, "img_in.weight"); dtext = shape(s, "txt_in.in_layer.weight")[1]; m = shape(s, "transformer_blocks.0.img_mlp.proj.weight")[0]
    dh = shape(s, "transformer_blocks.0.attn.norm_q.weight")[0]; H = d // dh; B = 1 + max(int(k.split(".")[1]) for k in s if k.startswith("transformer_blocks."))
    kinds = {"values of the heads": B * H * dh ** 2, "gains": B * dh // 2, "hidden units": B * m, "text projection": dtext + d, "image embedding": din}
    return kinds, total(s, r"time_text_embed|^modulation|norm_out"), 5 * d


def qwen_image(s):
    d, din = shape(s, "img_in.weight"); dtext = shape(s, "txt_in.weight")[1]; dout = shape(s, "proj_out.weight")[0]
    dh = shape(s, "transformer_blocks.0.attn.norm_q.weight")[0]; H = d // dh; B = 1 + max(int(k.split(".")[1]) for k in s if k.startswith("transformer_blocks."))
    dc = shape(s, "norm_out.linear.weight")[1]; last = f"transformer_blocks.{B - 1}."
    unused = total(s, re.escape(last) + r"(attn\.(add_q_proj|norm_added_q|to_add_out)|txt_mlp)") + 4 * d * (dc + 1)
    assert unused == 14 * d ** 2 + 11 * d + dh
    kinds = {"values of the heads": B * H * dh ** 2, "value biases": B * d, "gains": B * dh // 2, "constants of shifts": (4 * B + 1) * d, "rescalings": (8 * B + 1) * d,
             "last shift": dc * (d - dout), "embeddings": 2 * dtext + din + 2, "unused weights, not yet counted": unused - 4 * d}
    return kinds, total(s, r"time_text_embed|_mod\.|norm_out"), 12 * d * B + 2 * d


def wan(s):
    d = shape(s, "patch_embedding.weight")[0]; din = math.prod(shape(s, "patch_embedding.weight")[1:]); dh = 128; H = d // dh; B = 1 + max(int(k.split(".")[1]) for k in s if k.startswith("blocks."))
    kinds = {"values of the heads": 2 * B * H * dh ** 2, "value biases": 2 * B * d, "gains": 3 * B * d // 2, "norm of the cross-attention": 2 * B * d,
             "means in the cross-attention": B * (2 * d + 1), "constants of shifts": (2 * B + 1) * d, "rescalings": 4 * d, "bias of the projection": 6 * d,
             "text state": d ** 2 + d, "embedding": din + 1}
    return kinds, total(s, r"time_embedder|time_proj"), 7 * d


MODELS = {"Qwen-Image-2.1": ("Qwen/Qwen-Image-2.1", 2, "transformer", qwen_image_21), "Qwen-Image-2.1-Turbo": ("Qwen/Qwen-Image-2.1-Turbo", 2, "transformer", qwen_image_21),
          "Qwen-Image": ("Qwen/Qwen-Image", 9, "transformer", qwen_image), "Wan2.2-T2V-A14B, first network": ("Wan-AI/Wan2.2-T2V-A14B-Diffusers", 12, "transformer", wan),
          "Wan2.2-T2V-A14B, second network": ("Wan-AI/Wan2.2-T2V-A14B-Diffusers", 12, "transformer_2", wan), "Wan2.2-TI2V-5B": ("Wan-AI/Wan2.2-TI2V-5B-Diffusers", 5, "transformer", wan)}

if __name__ == "__main__":
    for name, (repo, files, sub, count) in MODELS.items():
        s = headers(repo, files, sub); P = total(s); kinds, path, per_step = count(s); r = sum(kinds.values())
        print(f"{name}: {P:,} parameters, {r:,} redundant ({100 * r / P:.2f} percent)")
        for k, v in kinds.items(): print(f"    {k:34s}{v:>15,}")
        print(f"    timestep pathway: {path:,} weights ({100 * path / P:.2f} percent), {per_step:,} numbers per timestep\n", flush=True)
