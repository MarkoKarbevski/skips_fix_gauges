"""Figure 1 of the draft: dimensions of the continuous symmetries by kind, record model against a plain transformer.

Usage: python fig_redundant_by_kind.py [output.pdf]; reads ../outputs/record_counts.json.
"""
import json, pathlib, sys
import matplotlib as mpl

mpl.use("Agg")
import matplotlib.pyplot as plt

BASE, SECOND, TICK = 9, 8, 7                     # font sizes: labels, legend and notes, ticks


def style(frame=True):
    """Settings of the figures of the paper: sizes in points at the printed width of 5.5 in."""
    mpl.rcParams.update({
        "font.family": "sans-serif", "font.size": BASE, "axes.labelsize": BASE, "axes.titlesize": BASE,
        "legend.fontsize": SECOND, "xtick.labelsize": TICK, "ytick.labelsize": TICK,
        "axes.linewidth": 0.6, "xtick.direction": "out", "ytick.direction": "out",
        "xtick.major.size": 3, "ytick.major.size": 3, "xtick.major.width": 0.6, "ytick.major.width": 0.6,
        "axes.spines.top": False, "axes.spines.right": False, "axes.spines.left": frame, "axes.spines.bottom": frame,
        "axes.grid": False, "legend.frameon": False, "figure.dpi": 200, "savefig.dpi": 400,
        "savefig.bbox": "standard",              # the file has exactly the size of the figure
        "axes.titleweight": "normal", "axes.titlelocation": "left", "axes.labelweight": "normal",
        "lines.linewidth": 1.5, "patch.linewidth": 0.6, "pdf.fonttype": 42, "ps.fonttype": 42,
    })


rc = json.load(open(pathlib.Path(__file__).resolve().parent.parent / "outputs" / "record_counts.json"))
sym, plain = rc["sym"], rc["plain"]
rows = [  # (label, plain transformer, record model); None: the plain transformer has no such part
    ("Change of basis of the stream", plain["stream"], 0),
    ("Queries and keys", plain["queries and keys"], sym["S1 queries and keys"]),
    ("Values and outputs", plain["values and outputs"], sym["S2 values and outputs"]),
    ("Hidden units of the MLPs", 0, sym["S3 hidden units"]),
    ("Readout", plain["readout"], 0),
    ("Final mix, gains", None, sym["S4 final mix"] + sym["S5 gains"]),
    ("Total", sum(plain.values()), sum(sym.values())),
]
for r in rows:
    print(r)

style()
fig = plt.figure(figsize=(5.5, 2.45))
ax = fig.add_axes([0.335, 0.2, 0.635, 0.69])
C_P, C_R = "#6B6B6B", "#0072B2"
FLOOR = 30.0
n = len(rows)
for k, (lab, vp, vr) in enumerate(rows):
    y = n - 1 - k
    xp = None if vp is None else (vp if vp > 0 else FLOOR)
    xr = vr if vr > 0 else FLOOR
    if xp is not None:
        ax.plot([xp, xr], [y, y], color="#B0B0B0", lw=1.0, zorder=1)
        ax.plot([xp], [y], marker="s", ms=5.5, mfc=C_P if vp > 0 else "white", mec=C_P, mew=1.0, ls="none", zorder=3)
    ax.plot([xr], [y], marker="o", ms=6, mfc=C_R if vr > 0 else "white", mec=C_R, mew=1.0, ls="none", zorder=4)
ax.axhline(0.5, color="#B0B0B0", lw=0.6)
ax.set_xscale("log"); ax.set_xlim(18, 3.2e6); ax.set_ylim(-0.6, n - 0.4)
ax.set_xticks([FLOOR, 1e2, 1e3, 1e4, 1e5, 1e6]); ax.set_xticklabels(["0", "100", "1k", "10k", "100k", "1M"])
ax.minorticks_off()
ax.set_yticks(range(n)); ax.set_yticklabels([r[0] for r in rows][::-1], fontsize=8)
ax.tick_params(axis="y", length=0)
ax.set_xlabel("dimension of the continuous symmetries (log scale)")
for xg in (1e2, 1e3, 1e4, 1e5, 1e6):
    ax.axvline(xg, color="#E6E6E6", lw=0.6, zorder=0)
ax.axvspan(18, 55, color="#F3F3F3", zorder=0)   # the column of zeros, off the log scale
tot_p, tot_r = rows[-1][1], rows[-1][2]
ax.text(tot_p * 1.18, 0, f"{tot_p / 1e6:.2f}M", va="center", ha="left", fontsize=8, color=C_P)
ax.text(tot_r / 1.22, 0, f"{tot_r / 1e3:.0f}k", va="center", ha="right", fontsize=8, color="#005A8C")
h1, = ax.plot([], [], marker="s", ms=5.5, mfc=C_P, mec=C_P, ls="none", label="plain transformer, same widths")
h2, = ax.plot([], [], marker="o", ms=6, mfc=C_R, mec=C_R, ls="none", label="record model")
fig.legend(handles=[h1, h2], loc="upper right", bbox_to_anchor=(0.975, 1.0), ncols=2, fontsize=8, handletextpad=0.3, columnspacing=1.4)

# Shows: Dimensions of the continuous symmetries by kind, dot plot on a log axis, one row per kind and a row for the total; squares: plain transformer of the same widths, circles: record model; hollow marks at 0.
# Methods:
# 1. Took the dimension of each family of symmetries of the record model from the count formula at the record's sizes (model dimension 768, 6 heads, 11 layers), as saved in record_counts.json.
# 2. Took the same for a plain pre-RMSNorm transformer with the same widths, heads and layers: one orthogonal change of basis of the stream, two changes of basis per head, one shift of the readout.
# 3. Drew both on a log axis; a kind with no symmetry is a hollow mark in a column labelled 0, off the scale.
# 4. The plain transformer has no final mix and no gains, so that row has one mark.
out = sys.argv[1] if len(sys.argv) > 1 else "redundant_by_kind.pdf"
fig.savefig(out)
plt.close(fig)
