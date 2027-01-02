"""Embedding, MLP, attention, MLP, attention, unembedding: spectra without skips, with identity skips and with learned
skips. Past the rank without skips the axis is cut into vertical strips, one per symmetry or gain, each with its
dimension, in two rows:
  below, the networks without learned skips (P parameters): the L changes of basis that identity skips break, then,
  from the rank with identity skips on, one global change of basis and the head symmetries;
  above, the network with learned skips (P + L d^2 parameters): the same L changes of basis, under pre-RMSNorm what
  learned skips add, then, from its rank on, one global change of basis, the head symmetries and the learned skip
  parameters that are redundant (hatched): all L d^2 of them without normalization, where the skips can be set to I,
  and L d(d-1)/2 under pre-RMSNorm, where they can be made triangular.
A strip that both rows have in the same place takes the whole height.
The key names each strip with its number and the formula of that number (#Layers counts the MLP and the attention
layers, #Heads all attention heads, d_head is the width of a head).
Usage: python3 draw_strips_paper.py mixed_spectra.npz learned_mixed_spectra.npz strips_transformer.pdf"""
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patheffects as pe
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
# the fills of the strips: opaque, and apart in lightness as well as in hue, so that they can be told apart in print
# and without colour vision; the redundant learned skip parameters are hatched
c_skip, c_one, c_head, c_add = "#c9dcf7", "#a2a19d", "#c4abea", "#84d8b5"
a_skip, a_one, a_head, a_add = 1.0, 1.0, 1.0, 1.0
c_hatch_bg, c_hatch_line = "#f2faf7", "#149a6a"
plt.rcParams.update({"font.family": "serif", "font.serif": ["Times New Roman", "Times", "Nimbus Roman", "TeX Gyre Termes",
                                                            "Liberation Serif", "DejaVu Serif"],
                     "mathtext.fontset": "stix", "font.size": 8, "axes.edgecolor": muted, "axes.labelcolor": ink,
                     "xtick.color": muted, "ytick.color": muted, "axes.linewidth": 0.6, "hatch.linewidth": 0.7,
                     "hatch.color": "#149a6a"})
heads = 2 * n_attn * H * dh * dh
W_IN, H_IN = 6.4, 3.6                                  # inches; the key with its formulas needs the width
fig, axes = plt.subplots(2, 1, figsize=(W_IN, H_IN))
checks, keys, notes = [], [], []
Y_LO, Y_HI = -17.0, float(np.log10(3.0))                # the limits of the vertical axis, in decades
Y_SPLIT, Y_UP, Y_DOWN = -9.6, -7.0, -12.6               # the split of the two rows of strips; the heights of their numbers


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
    # two rows of strips. Below: the networks without learned skips (P parameters). Above: the network with learned
    # skips (PL parameters). A strip that both rows have in the same place takes the whole height.
    low = [(r0, r1, "skip", L * one), (r1, r1 + one, "one", one), (r1 + one, P, "head", heads)]
    up = [(r0, r1, "skip", L * one)] + ([(r1, r2, "add", add)] if add else []) + \
         [(r2, r2 + one, "one", one), (r2 + one, r2 + one + heads, "head", heads), (r2 + one + heads, PL, "hatch", L * one)]
    assert low[-1][1] == P and up[-1][1] == PL and all(b - a == n for a, b, _, n in low + up)
    assert sum(s[3] for s in low) == P - r0 and sum(s[3] for s in up) == PL - r0
    style = {"skip": (c_skip, a_skip), "add": (c_add, a_add), "one": (c_one, a_one), "head": (c_head, a_head)}
    ground = {"skip": c_skip, "add": c_add, "one": c_one, "head": c_head, "hatch": c_hatch_bg}    # what a number stands on
    f_split = (Y_SPLIT - Y_LO) / (Y_HI - Y_LO)               # the height of the split, as a fraction of the axis
    tr = ax.get_xaxis_transform()
    for row, f0, f1, y_num in (([s for s in up if s in low], 0.0, 1.0, Y_SPLIT),
                               ([s for s in up if s not in low], f_split, 1.0, Y_UP),
                               ([s for s in low if s not in up], 0.0, f_split, Y_DOWN)):
        for x0, x1, kind, n in row:
            if kind == "hatch":
                ax.axvspan(x0 + 0.5, x1 + 0.5, f0, f1, facecolor=c_hatch_bg, edgecolor=c_hatch_line, hatch="////", lw=0,
                           zorder=1)
            else:
                ax.axvspan(x0 + 0.5, x1 + 0.5, f0, f1, color=style[kind][0], alpha=style[kind][1], lw=0, zorder=1)
            ax.plot([x0 + 0.5, x0 + 0.5], [f0, f1], transform=tr, color="white", lw=0.8, zorder=2)
            # the number stands on the strip itself. In a wide strip an outline in the colour of the strip keeps it clear of
            # the hatching; a strip about as wide as a digit gets none, a smaller number, and a small shift off the drop
            narrow = x1 - x0 < 10
            ax.text((x0 + x1) / 2 + 0.5 + (0.5 if narrow else 0.0), 10.0 ** y_num, f"{n}", ha="center", va="center",
                    color=ink, fontsize=7.5 if narrow else 8.5, fontweight="bold", zorder=5,
                    path_effects=[] if narrow else [pe.withStroke(linewidth=1.8, foreground=ground[kind])])
    x_split = min(s[0] for s in up + low if not (s in up and s in low))          # from here on the two rows differ
    ax.plot([x_split + 0.5, PL + 0.5], [f_split, f_split], transform=tr, color="white", lw=1.6, zorder=2)
    # past P the lower row is empty: the networks without learned skips have no parameters there
    notes.append((ax, ax.text((P + PL) / 2 + 0.5, 10.0 ** (Y_DOWN + 0.1), "N/A: parameters\nnot available\nwithout\nlearned skips",
                              ha="center", va="center", color=muted, fontsize=6.6, linespacing=1.0, zorder=5),
                  0.0, f_split, max(P, r2) + 0.5))
    for f0, f1, words, col in ((f_split, 1.0, "learned\nskips only", aqua), (0.0, f_split, "no learned\nskips", muted)):
        notes.append((ax, ax.text(1.008, (f0 + f1) / 2, words, transform=ax.transAxes, rotation=90, ha="left",
                                  va="center", color=col, fontsize=7.0, linespacing=1.05, multialignment="center"), f0, f1, None))
    # the key: a number, its formula, and what it counts (a second line for the mechanism of the redundant skip parameters)
    DM, LY = r"d_{\mathrm{model}}", r"\#\mathrm{Layers}"
    m_one = rf"{DM}^{{\,2}}" if norm == "none" else rf"{DM}({DM} - 1)/2"                # one change of basis
    f_one, f_L = f"${m_one}$", rf"${LY} \times {m_one}$"                                # one; one per layer
    f_add = rf"${LY} \times {DM}({DM} + 1)/2$"                                          # what learned skips add
    f_heads = r"$\#\mathrm{Heads} \times 2\,d_h^{\,2}$"
    assert r0 == P - L * one - one - heads and heads == (n_attn * H) * 2 * dh * dh
    rows = [("solid", c_skip, a_skip, L * one, f_L, "one change of basis per layer, broken by the skips", None, ink),
            ("solid", c_one, a_one, one, f_one, "one global change of basis", None, ink),
            ("solid", c_head, a_head, heads, f_heads, "symmetries inside the heads", None, ink)]
    if add:
        rows.append(("solid", c_add, a_add, add, f_add, "learned skip parameters that add degrees of freedom", None, ink))
    rows.append(("hatch", None, None, L * one, f_L, "redundant learned skip parameters ($I$ is enough)" if not add else
                 "redundant learned skip parameters (triangular is enough)", None, ink))
    keys.append((ax, rows))
    title = "No normalization" if norm == "none" else r"Pre-RMSNorm, $\varepsilon = 10^{-5}$"
    order = r" $\rightarrow$ ".join(("embedding", "MLP", "attention", "MLP", "attention", "readout"))    # in the order of the network
    ax.set_title(title, fontsize=8.5, color=ink, loc="left", pad=3)
    ax.set_xlim(1, PL + 0.5)
    ax.set_ylim(10.0 ** Y_LO, 10.0 ** Y_HI)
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
fig.text(0.5, 1.0 - 0.02 / H_IN, order, ha="center", va="top", fontsize=8.5, color=ink)
fig.legend(handles, ["without skips", "with identity skips", "with learned skips"],
           handler_map={tuple: HandlerTuple(ndivide=1)}, loc="upper center", ncol=3, frameon=False, fontsize=7.5,
           handlelength=1.8, bbox_to_anchor=(0.5, 1.0 - 0.13 / H_IN))
fig.tight_layout(pad=0.3, h_pad=1.0, rect=(0, 0, 1, 1 - 0.3 / H_IN))
fig.canvas.draw()
rend = fig.canvas.get_renderer()
FS, GAP = 7.1, 5.5                                     # font size of the key; points between a formula and its words
y_top, step = -8.6, 1.8                               # first line of the key and the distance of its lines, in decades
u = PL / 240
x_sw, x_num, x_txt = 6 * u, 21 * u, 23.5 * u
for ax, rows in keys:
    inv, line = ax.transData.inverted(), 0
    for kind, c, a, num, formula, words, words2, col in rows:
        y = 10.0 ** (y_top - line * step)
        ylo, yhi = 10.0 ** (y_top - line * step - 0.3), 10.0 ** (y_top - line * step + 0.82)
        if kind == "solid":
            ax.fill_between([x_sw, x_sw + 6 * u], ylo, yhi, color=c, alpha=a, lw=0, zorder=5)
        elif kind == "hatch":
            ax.fill_between([x_sw, x_sw + 6 * u], ylo, yhi, facecolor=c_hatch_bg, edgecolor=c_hatch_line, hatch="////", lw=0,
                            zorder=5)
        checks.append((ax, ax.text(x_num, y, f"{num}", ha="right", va="baseline", color=col, fontsize=FS,
                                   fontweight="bold", zorder=6)))
        tf = ax.text(x_txt, y, "= " + formula, ha="left", va="baseline", color=col, fontsize=FS, zorder=6)
        checks.append((ax, tf))
        x_words = inv.transform((tf.get_window_extent(rend).x1 + GAP * fig.dpi / 72, 0))[0]
        checks.append((ax, ax.text(x_words, y, words, ha="left", va="baseline", color=col, fontsize=FS, zorder=6)))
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
for ax, lab, f0, f1, x_left in notes:                  # a note stays inside its row of strips
    bb, box = lab.get_window_extent(rend), ax.get_window_extent(rend)
    assert box.y0 + f0 * box.height < bb.y0 and bb.y1 < box.y0 + f1 * box.height, (lab.get_text(), bb.y0, bb.y1)
    if x_left is not None:                             # and in the empty part of the row, clear of the last drop
        assert ax.transData.transform((x_left, 1.0))[0] + 2 < bb.x0 and bb.x1 < box.x1 - 2, (lab.get_text(), bb.x0, bb.x1)
        norm, inv = "none" if ax is axes[0] else "rms1e-5", ax.transData.inverted()
        (xa, ybot), (xb, _) = inv.transform((bb.x0, bb.y0)), inv.transform((bb.x1, bb.y1))
        for kind, src, c, ls, lw in series(norm):      # and above the tails of the curves
            hi = src[f"{norm}_{kind}_max"][max(int(xa) - 1, 0):int(xb) + 2]
            assert hi.size == 0 or (10.0 ** hi).max() < ybot / 2, (lab.get_text(), kind, float(ybot))
for ax in axes:                                        # the tick labels do not touch each other
    bbs = [t.get_window_extent(rend) for t in ax.get_xticklabels()]
    for i in range(len(bbs) - 1):
        assert bbs[i].x1 + 2 < bbs[i + 1].x0, [t.get_text() for t in ax.get_xticklabels()]
fig.savefig(out)
fig.savefig(out.replace(".pdf", ".png"), dpi=400)
print("wrote", out, "P", P, PL, {n: (int(z[f"{n}_noskip_ranks"][0]), int(z[f"{n}_skip_ranks"][0]),
                                     int(zl[f"{n}_learned_ranks"][0])) for n in ("none", "rms1e-5")})
