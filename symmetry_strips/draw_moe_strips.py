"""Embedding, attention, experts, attention, experts, readout: spectra without and with identity skips, for experts with
top-2 routing. Past the rank without skips the axis is cut into vertical strips, one per symmetry, each with its
dimension: the changes of basis that the skips break, then, from the rank with skips on, one global change of basis, the
symmetries of the heads, one scale per hidden unit of the experts and one shift of the logits per router.
Usage: python3 draw_moe_strips.py moe_spectra.npz strips_moe.pdf"""
import sys

import matplotlib
import numpy as np

matplotlib.use("Agg")
import matplotlib.patheffects as pe
import matplotlib.pyplot as plt
from matplotlib.legend_handler import HandlerTuple
from matplotlib.lines import Line2D
from matplotlib.patches import Patch

z, out = np.load(sys.argv[1]), sys.argv[2]
d, H, dh, L, T, p, q, B, DRAWS, P, E, m = [int(v) for v in z["meta"]]
blue, orange, ink, muted, grid = "#2a78d6", "#eb6834", "#0b0b0b", "#52514e", "#e4e3df"
fill = {"skip": "#c9dcf7", "one": "#a2a19d", "head": "#c4abea", "unit": "#f4d9a0", "router": "#e79a92"}
plt.rcParams.update({"font.family": "serif", "font.serif": ["Times New Roman", "Times", "Nimbus Roman", "TeX Gyre Termes",
                                                            "Liberation Serif", "DejaVu Serif"],
                     "mathtext.fontset": "stix", "font.size": 8, "axes.edgecolor": muted, "axes.labelcolor": ink,
                     "xtick.color": muted, "ytick.color": muted, "axes.linewidth": 0.6})
W_IN, H_IN = 6.4, 3.6
Y_LO, Y_HI, Y_NUM = -17.0, float(np.log10(3.0)), -7.0
heads, units, routers = L // 2 * H * 2 * dh * dh, L // 2 * E * m, L // 2 * d
fig, axes = plt.subplots(2, 1, figsize=(W_IN, H_IN))
keys = []
for ax, norm in zip(axes, ("none", "rms1e-5")):
    rank = {}
    for kind, c in (("noskip", orange), ("skip", blue)):
        k = f"k2_{norm}_{kind}"
        idx = np.arange(1, P + 1)
        ax.fill_between(idx, 10.0 ** z[k + "_min"], 10.0 ** z[k + "_max"], color=c, alpha=0.18, lw=0, zorder=3)
        ax.semilogy(idx, 10.0 ** z[k + "_median"], color=c, lw=1.3, solid_capstyle="round", zorder=4)
        ranks, formula = z[k + "_ranks"], z[k + "_formula"]
        assert (ranks == ranks[0]).all() and (formula == ranks).all(), (k, ranks, formula)    # the formula in every draw
        rank[kind] = int(ranks[0])
    r0, r1 = rank["noskip"], rank["skip"]
    one = d * d if norm == "none" else d * (d - 1) // 2
    strips = [("skip", L * one), ("one", one), ("head", heads), ("unit", units), ("router", routers)]
    assert r1 - r0 == L * one and r0 + sum(n for _, n in strips) == P
    x = r0
    for kind, n in strips:
        ax.axvspan(x + 0.5, x + n + 0.5, color=fill[kind], lw=0, zorder=1)
        ax.axvline(x + 0.5, color="white", lw=0.8, zorder=2)
        ax.text(x + n / 2 + 0.5, 10.0 ** Y_NUM, str(n), ha="center", va="center", color=ink, zorder=5, fontweight="bold",
                fontsize=7.0 if n < 10 else 8.5,
                path_effects=[] if n < 10 else [pe.withStroke(linewidth=1.8, foreground=fill[kind])])
        x += n
    DM, LY = r"d_{\mathrm{model}}", r"\#\mathrm{Layers}"
    basis = rf"{DM}^{{\,2}}" if norm == "none" else rf"{DM}({DM} - 1)/2"
    keys.append((ax, r0, [
        ("skip", L * one, rf"${LY} \times {basis}$", "one change of basis per layer, broken by the skips"),
        ("one", one, f"${basis}$", "one global change of basis"),
        ("head", heads, r"$\#\mathrm{Heads} \times 2\,d_h^{\,2}$", "symmetries inside the heads"),
        ("unit", units, r"$\#\mathrm{Units}$", "one scale per hidden unit of the experts"),
        ("router", routers, rf"$\#\mathrm{{Routers}} \times {DM}$", "one shift of the logits per router")]))
    ax.set_title("No normalization" if norm == "none" else r"Pre-RMSNorm, $\varepsilon = 10^{-5}$", fontsize=8.5, color=ink,
                 loc="left", pad=3)
    ax.set_xlim(1, P + 0.5)
    ax.set_ylim(10.0 ** Y_LO, 10.0 ** Y_HI)
    ax.set_yticks([1e-15, 1e-10, 1e-5, 1])
    ax.set_xticks([r0, r1, P])
    for lab, c in zip(ax.get_xticklabels(), (orange, blue, ink)):
        lab.set_color(c), lab.set_fontweight("bold")
    ax.grid(axis="y", color=grid, lw=0.5, zorder=0)
    ax.set_axisbelow(True)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    ax.set_ylabel(r"$s_i/s_1$")
axes[1].set_xlabel("singular value index (largest first)")
order = r" $\rightarrow$ ".join(("embedding", "attention", "experts", "attention", "experts", "readout"))
fig.text(0.5, 1.0 - 0.02 / H_IN, order, ha="center", va="top", fontsize=8.5, color=ink)
fig.legend([(Patch(color=c, alpha=0.18, lw=0), Line2D([], [], color=c, lw=1.3)) for c in (orange, blue)],
           ["without skips", "with identity skips"], handler_map={tuple: HandlerTuple(ndivide=1)}, loc="upper center",
           ncol=2, frameon=False, fontsize=7.5, handlelength=1.8, bbox_to_anchor=(0.5, 1.0 - 0.13 / H_IN))
fig.tight_layout(pad=0.3, h_pad=1.0, rect=(0, 0, 1, 1 - 0.3 / H_IN))
fig.canvas.draw()
rend, u, y_top, step = fig.canvas.get_renderer(), P / 240, -7.2, 1.85
for ax, r0, rows in keys:
    inv = ax.transData.inverted()
    for line, (kind, n, formula, words) in enumerate(rows):
        y = y_top - line * step
        ax.fill_between([6 * u, 12 * u], 10.0 ** (y - 0.3), 10.0 ** (y + 0.82), color=fill[kind], lw=0, zorder=5)
        ax.text(21 * u, 10.0 ** y, str(n), ha="right", va="baseline", color=ink, fontsize=7.1, fontweight="bold", zorder=6)
        tf = ax.text(23.5 * u, 10.0 ** y, "= " + formula, ha="left", va="baseline", color=ink, fontsize=7.1, zorder=6)
        x = inv.transform((tf.get_window_extent(rend).x1 + 5.5 * fig.dpi / 72, 0))[0]
        tw = ax.text(x, 10.0 ** y, words, ha="left", va="baseline", color=ink, fontsize=7.1, zorder=6)
        bb = tw.get_window_extent(rend)                       # left of the strips, and inside the axes
        assert bb.x1 < ax.transData.transform((r0 - 2, 1))[0] and bb.y0 > ax.get_window_extent(rend).y0 + 2, (words, bb)
fig.savefig(out)
fig.savefig(out.replace(".pdf", ".png"), dpi=400)
print("wrote", out)
