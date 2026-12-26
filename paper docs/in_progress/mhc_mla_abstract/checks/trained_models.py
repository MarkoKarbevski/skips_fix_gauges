"""Evaluates the counts of the paper at the published sizes of trained models: Table 2 and the numbers of Sections 3 and 5."""
def mla(d, H, dh, dc, dq, dR):
    """(weights with the gains of the latents, symmetries by kind) of one MLA layer; dq = None: queries from v itself"""
    w = d * dc + 2 * H * dc * dh + d * dR + H * dh * d + dc + (H * d * (dh + dR) if dq is None else d * dq + H * dq * (dh + dR) + dq)
    latents = dc * (dc - 1) // 2 + dc + (0 if dq is None else dq * (dq - 1) // 2 + dq)
    return w, dict(heads=2 * H * dh ** 2, latents=latents, rotary=dR)
def rotary_attention(d, H, dh): return 4 * d * H * dh, H * (dh * dh + dh)
def connections(n, d): return (n * n + 2 * n) * (n * d + 1) + 3
def redundant(n, d, steps=False, place="inner"):
    logits = n * n if place != "inner" else n if steps else 2 * n - 1
    return logits * (n * d + 1) + 3 + (2 * n * (n - 1) * d if place == "first" else 0)
def all_connections(n, d, L, steps, gates_at_the_end):
    """the redundant connection parameters of a network: Theorem 14, or Theorem 5 for exact S and the sum of the streams at the end"""
    last = redundant(n, d, steps, "inner" if steps or gates_at_the_end else "last")
    return redundant(n, d, steps, "first") + (L - 2) * redundant(n, d, steps) + last + gates_at_the_end

n = 4
sizes = {"DeepSeek-V2": (5120, 128, 128, 512, 1536, 64), "DeepSeek-V3": (7168, 128, 128, 512, 1536, 64),
         "mHC 3B": (1280, 16, 128, 512, None, 64), "mHC 9B": (1920, 24, 128, 512, None, 64), "mHC 27B": (2560, 32, 128, 512, None, 64)}
print("Attention layers: weights, redundant weights, and the share for standard rotary attention with heads of the same width")
for model, size in sizes.items():
    w, s = mla(*size); a, b = rotary_attention(*size[:3]); r = size[3] + (size[4] or 0) + size[5]
    print(f"{model:12s} {w:>11,}  {sum(s.values()):>9,}  {100 * sum(s.values()) / w:5.2f}%   ({', '.join(f'{k} {v:,}' for k, v in s.items())})   standard {100 * b / a:.2f}%" + (f"   the layer reads {r} of {size[0]} directions" if size[4] else ""))

print("\nConnections, n = 4, one inner layer: parameters, redundant with the doubly stochastic matrix, redundant with finitely many Sinkhorn steps")
for model, d in {"mHC 3B": 1280, "mHC 9B": 1920, "mHC 27B": 2560, "DeepSeek-V4-Flash": 4096, "DeepSeek-V4-Pro": 7168}.items():
    c, r, q = connections(n, d), redundant(n, d), redundant(n, d, steps=True)
    print(f"{model:18s} {c:>8,}  {r:>8,}  {100 * r / c:.1f}%  {q:>8,}  {100 * q / c:.1f}%")

print("\nEntire models: redundant parameters of the part in all layers, and their share of all parameters of the model")
for model, layers, total in (("DeepSeek-V3", 61, 671e9), ("mHC 27B", 30, 27.0e9)):
    r = layers * sum(mla(*sizes[model])[1].values())
    print(f"{model:18s} of {total / 1e9:,.0f}B   MLA, {layers} layers: {r:,}, {100 * r / total:.3f}%")
for model, d, L, end, total in (("mHC 27B", 2560, 60, False, 27.0e9), ("DeepSeek-V4-Pro", 7168, 122, True, 1.6e12)):
    for steps in (True, False):
        r = all_connections(n, d, L, steps, end)
        print(f"{model:18s} of {total / 1e9:,.0f}B   connections, {L} layers{', gates at the end' if end else ''}, {'20 Sinkhorn steps' if steps else 'exact S'}: {r:,}, {100 * r / total:.4f}%")

d = 2560
print(f"\nmHC 27B, degrees of freedom per inner layer: {d * (d - 1) // 2:,} from an identity skip, {2 * n - 1} from static hyper-connections, "
      f"{(n * n + 1) * (n * d + 1):,} from mHC with exact S, {(n * n + n) * (n * d + 1):,} with finitely many Sinkhorn steps")
