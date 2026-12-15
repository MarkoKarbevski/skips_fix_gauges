"""Embedding, MLP, attention, MLP, attention, unembedding: spectra without skips, with identity skips and with learned
skips. Along the axis, vertical strips, one per symmetry or gain, each with its dimension:
  from the rank without skips to the rank with identity skips: the L changes of basis that identity skips break;
  under pre-RMSNorm, from the rank with identity skips to the rank with learned skips: what learned skips add;
  past the rank with learned skips: the symmetries of the network with learned skips, which are one change of basis,
  the head symmetries, and the learned skip parameters that are redundant (hatched): all L d^2 of them without
  normalization, where the skips can be set to I, and L d(d-1)/2 under pre-RMSNorm, where they can be made triangular.
The key names each strip with its number and the formula of that number (#Layers counts the MLP and the attention
layers, #Heads all attention heads, d_head is the width of a head).
Usage: python3 draw_strips.py mixed_spectra.npz learned_mixed_spectra.npz strips_mlp_attention_learned.pdf"""
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch
from matplotlib.lines import Line2D
from matplotlib.legend_handler import HandlerTuple

z, zl, out = np.load(sys.argv[1]), np.load(sys.argv[2]), sys.argv[3]
d, H, dh, L, T, p, q, B, DRAWS, P, m, n_attn = [int(v) for v in z["meta"]]
dl = [int(v) for v in zl["meta"]]
PL = dl[9]
import os
same = 7 if os.environ.get("TEST") else 9                # a test run has fewer sequences and draws
assert dl[:same] == [d, H, dh, L, T, p, q, B, DRAWS][:same] and PL == P + L * d * d, (dl, P)
blue, orange, aqua, ink, muted, grid = "#2a78d6", "#eb6834", "#1baf7a", "#0b0b0b", "#52514e", "#e4e3df"
c_skip, c_one, c_head, c_add = "#2a78d6", "#8a8984", "#7b52c7", "#1baf7a"
a_skip, a_one, a_head, a_add = 0.16, 0.30, 0.18, 0.20
plt.rcParams.update({"font.family": "serif", "font.serif": ["Times New Roman", "Times", "Nimbus Roman", "TeX Gyre Termes",
                                                            "Liberation Serif", "DejaVu Serif"],
                     "mathtext.fontset": "stix", "font.size": 8, "axes.edgecolor": muted, "axes.labelcolor": ink,
                     "xtick.color": muted, "ytick.color": muted, "axes.linewidth": 0.6, "hatch.linewidth": 0.6,
                     "hatch.color": "#1baf7a"})
heads = 2 * n_attn * H * dh * dh
W_IN, H_IN = 6.5, 4.9                                  # inches; the key with its formulas needs the width
fig, axes = plt.subplots(2, 1, figsize=(W_IN, H_IN))
checks, keys = [], []


def series(norm):
    return (("noskip", z, orange, "solid", 1.3), ("skip", z, blue, "solid", 1.3), ("learned", zl, aqua, (0, (3, 1.5)), 1.2))


for ax, norm in zip(axes, ("none", "rms1e-5")):
    ranks = {}
    for kind, src, c, ls, lw in series(norm):
        k = f"{norm}_{kind}"
        med, lo, hi, rk = src[k + "_median"], src[k + "_min"], src[k + "_max"], src[k + "_ranks"]
        idx = np.arange(1, len(med) + 1)
        ax.fill_between(idx, 10.0 ** lo, 10.0 ** hi, color=c, alpha=0.18, lw=0, zorder=3)
        ax.semilogy(idx, 10.0 ** med, color=c, lw=lw, ls=ls, solid_capstyle="round", zorder=4)
        assert (rk == rk[0]).all(), (norm, kind, sorted(set(rk.tolist())))        # the same rank in every draw
        ranks[kind] = int(rk[0])
    r0, r1, r2 = ranks["noskip"], ranks["skip"], ranks["learned"]
    one = d * d if norm == "none" else d * (d - 1) // 2
    add = 0 if norm == "none" else L * d * (d + 1) // 2                  # what learned skips add (none without normalization)
    # the counts of the symmetries
    assert r0 == P - (L + 1) * one - heads and r1 == P - one - heads and r2 == PL - (L + 1) * one - heads, (norm, r0, r1, r2)
    assert r2 - r1 == add and add + L * one == L * d * d    # the L d^2 skip parameters: those that count, those that do not
    strips = [(r0, r1, c_skip, a_skip, None, L * one)]
    if add:
        strips.append((r1, r2, c_add, a_add, None, add))
    strips += [(r2, r2 + one, c_one, a_one, None, one), (r2 + one, r2 + one + heads, c_head, a_head, None, heads),
               (r2 + one + heads, PL, "white", 1.0, "////", L * one)]
    assert strips[-1][1] - strips[-1][0] == L * one and sum(s[1] - s[0] for s in strips) == PL - r0
    for x0, x1, c, a, hatch, n in strips:
        assert x1 - x0 == n
        if hatch:
            ax.axvspan(x0 + 0.5, x1 + 0.5, facecolor=(0.106, 0.686, 0.478, 0.06), edgecolor=(0.106, 0.686, 0.478, 0.55),
                       hatch=hatch, lw=0, zorder=1)
        else:
            ax.axvspan(x0 + 0.5, x1 + 0.5, color=c, alpha=a, lw=0, zorder=1)
        ax.axvline(x0 + 0.5, color="white", lw=0.8, zorder=2)
        ax.text((x0 + x1) / 2 + 0.5, 10.0 ** -8.5, f"{n}", ha="center", va="center", color=ink, fontsize=8.5,
                fontweight="bold", zorder=5, bbox=dict(facecolor="white", edgecolor="none", pad=0.4, alpha=0.85))
    # the key: a number, its formula, and what it counts (a second line for the mechanism of the redundant skip parameters)
    DM, LY = r"d_{\mathrm{model}}", r"\#\mathrm{Layers}"
    m_one = rf"{DM}^{{\,2}}" if norm == "none" else rf"{DM}({DM} - 1)/2"                # one change of basis
    f_one, f_L = f"${m_one}$", rf"${LY} \times {m_one}$"                                # one; one per layer
    f_add = rf"${LY} \times {DM}({DM} + 1)/2$"                                          # what learned skips add
    f_heads = r"$\#\mathrm{Heads} \times 2\,d_{\mathrm{head}}^{\,2}$"
    f_dof = rf"$\mathrm{{Params}} - {L * one} - {one} - {heads}$"                       # minus the three symmetries below
    assert r0 == P - L * one - one - heads and heads == (n_attn * H) * 2 * dh * dh
    rows = [("none", None, None, r0, f_dof, "degrees of freedom without skips", None, orange),
            ("solid", c_skip, a_skip, L * one, f_L, "changes of basis, broken by identity skips", None, ink)]
    if add:
        rows.append(("solid", c_add, a_add, add, f_add, "learned skip parameters that add degrees of freedom", None, ink))
    rows += [("solid", c_one, a_one, one, f_one, "one change of basis", None, ink),
             ("solid", c_head, a_head, heads, f_heads, "head symmetries", None, ink),
             ("hatch", None, None, L * one, f_L, "learned skip parameters, all redundant:" if not add else
              "learned skip parameters, redundant:",
              "the skips can be set to $I$" if not add else "the skips can be made triangular", ink)]
    keys.append((ax, rows))
    title = "no normalization" if norm == "none" else r"pre-RMSNorm, $\varepsilon = 10^{-5}$"
    ax.set_title(f"embedding, MLP, attention, MLP, attention, unembedding; {title}", fontsize=8.5, color=ink,
                 loc="left", pad=3)
    ax.set_xlim(1, PL + 0.5)
    ax.set_ylim(1e-17, 3)
    ax.set_yticks([1e-15, 1e-10, 1e-5, 1])
    if r2 == r1:
        ticks, cols = [r0, r1, PL], (orange, blue, ink)
    else:
        ticks, cols = [r0, r1, r2, PL], (orange, blue, aqua, ink)
    ax.set_xticks(ticks)
    for lab, c in zip(ax.get_xticklabels(), cols):
        lab.set_color(c); lab.set_fontweight("bold")
    ax.grid(axis="y", color=grid, lw=0.5, zorder=0)
    ax.set_axisbelow(True)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    ax.set_ylabel(r"$s_i/s_1$")
axes[1].set_xlabel("singular value index (largest first)")
handles = [(Patch(color=c, alpha=0.18, lw=0), Line2D([], [], color=c, lw=1.3, ls=ls))
           for c, ls in ((orange, "solid"), (blue, "solid"), (aqua, (0, (3, 1.5))))]
fig.legend(handles, ["without skips", "with identity skips", "with learned skips"],
           handler_map={tuple: HandlerTuple(ndivide=1)}, loc="upper center", ncol=3, frameon=False, fontsize=7.5,
           handlelength=1.8, bbox_to_anchor=(0.5, 1.0))
fig.tight_layout(pad=0.3, h_pad=1.0, rect=(0, 0, 1, 1 - 0.2 / H_IN))
fig.canvas.draw()
rend = fig.canvas.get_renderer()
FS, GAP = 7.2, 7.0                                     # font size of the key; points between a formula and its words
y_top, step = -7.9, 1.25                               # first line of the key and the distance of its lines, in decades
u = PL / 240
x_sw, x_num, x_txt = 6 * u, 21 * u, 23.5 * u
for ax, rows in keys:
    inv, line = ax.transData.inverted(), 0
    for i, (kind, c, a, num, formula, words, words2, col) in enumerate(rows):
        y = 10.0 ** (y_top - line * step)
        ylo, yhi = 10.0 ** (y_top - line * step - 0.38), 10.0 ** (y_top - line * step + 0.52)
        if kind == "solid":
            ax.fill_between([x_sw, x_sw + 6 * u], ylo, yhi, color=c, alpha=a, lw=0, zorder=5)
        elif kind == "hatch":
            ax.fill_between([x_sw, x_sw + 6 * u], ylo, yhi, facecolor=(0.106, 0.686, 0.478, 0.06),
                            edgecolor=(0.106, 0.686, 0.478, 0.55), hatch="////", lw=0, zorder=5)
        weight = "bold" if i == 0 else "normal"
        checks.append((ax, ax.text(x_num, y, f"{num}", ha="right", va="baseline", color=col, fontsize=FS,
                                   fontweight="bold", zorder=6)))
        tf = ax.text(x_txt, y, "= " + formula, ha="left", va="baseline", color=col, fontsize=FS, zorder=6)
        checks.append((ax, tf))
        x_words = inv.transform((tf.get_window_extent(rend).x1 + GAP * fig.dpi / 72, 0))[0]
        checks.append((ax, ax.text(x_words, y, words, ha="left", va="baseline", color=col, fontsize=FS,
                                   fontweight=weight, zorder=6)))
        if words2:
            line += 1
            checks.append((ax, ax.text(x_words, 10.0 ** (y_top - line * step), words2, ha="left", va="baseline",
                                       color=col, fontsize=FS, zorder=6)))
        line += 1
fig.canvas.draw()
for ax, lab in checks:                                 # the words stay left of the strips, under the bands, off the axis
    norm = "none" if ax is axes[0] else "rms1e-5"
    r0 = int(z[f"{norm}_noskip_ranks"][0])
    edge = ax.transData.transform((r0 - 2, 1))[0]
    inv = ax.transData.inverted()
    bb = lab.get_window_extent(rend)
    assert bb.x1 < edge, (lab.get_text(), bb.x1, edge)
    assert bb.x0 > ax.get_window_extent(rend).x0 + 3, (lab.get_text(), bb.x0)
    assert bb.y0 > ax.get_window_extent(rend).y0 + 2, (lab.get_text(), bb.y0)
    (xa, _), (xb, ytop) = inv.transform((bb.x0, bb.y0)), inv.transform((bb.x1, bb.y1))
    for kind, src, c, ls, lw in series(norm):
        lo = src[f"{norm}_{kind}_min"][max(int(xa) - 1, 0):int(xb) + 2]
        assert (10.0 ** lo).min() > 2 * ytop, (lab.get_text(), kind, float((10.0 ** lo).min()), float(ytop))
for ax in axes:                                        # the tick labels do not touch each other
    bbs = [t.get_window_extent(rend) for t in ax.get_xticklabels()]
    for i in range(len(bbs) - 1):
        assert bbs[i].x1 + 2 < bbs[i + 1].x0, [t.get_text() for t in ax.get_xticklabels()]
fig.savefig(out)
fig.savefig(out.replace(".pdf", ".png"), dpi=400)
print("wrote", out, "P", P, PL, {n: (int(z[f"{n}_noskip_ranks"][0]), int(z[f"{n}_skip_ranks"][0]),
                                     int(zl[f"{n}_learned_ranks"][0])) for n in ("none", "rms1e-5")})
