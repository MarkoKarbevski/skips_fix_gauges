"""Draws Figure 1 from output/spectra.npz into ../figs/spectra_three_designs.pdf."""
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
plt.rcParams.update({"font.family": "STIXGeneral", "mathtext.fontset": "stix", "font.size": 9, "axes.titlesize": 9, "axes.labelsize": 9, "legend.fontsize": 8, "xtick.labelsize": 7, "ytick.labelsize": 7,
                     "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": 0.6, "patch.linewidth": 0.6, "xtick.major.width": 0.6, "ytick.major.width": 0.6, "xtick.major.size": 3, "ytick.major.size": 3,
                     "legend.frameon": False, "pdf.fonttype": 42})
D = np.load("output/spectra.npz"); DES, STD = "#c8491a", "#2a5fc4"
fig, axes = plt.subplots(1, 3, figsize=(5.5, 1.78), sharey=True)
fig.subplots_adjust(left=0.098, right=0.992, bottom=0.225, top=0.893, wspace=0.10)
for ax, (key, title, short) in zip(axes, [("mla", "latent attention (MLA)", "with MLA"), ("static", "static hyper-connections", "static"), ("mhc", "mHC", "mHC")]):
    (p, fd), (p2, fs) = (map(int, D["pred_" + k]) for k in (key, key + "_standard")); assert p == p2
    i = np.arange(1, p + 1); hs = []
    ax.axvspan(fd + 0.5, fs + 0.5, color=DES, alpha=0.10, lw=0)
    for name, col, lw, ls, z in ((key + "_standard", STD, 1.1, (0, (4, 1.2)), 3), (key, DES, 1.5, "-", 4)):         # median and range of the draws
        S = np.maximum(D[name], 1e-18); ax.fill_between(i, S.min(0), S.max(0), color=col, alpha=0.18, lw=0, zorder=2)
        hs += ax.plot(i, np.median(S, 0), color=col, lw=lw, ls=ls, zorder=z)
    for x, col in ((fd, DES), (fs, STD)): ax.axvline(x + 0.5, color=col, lw=0.8, ls=(0, (2, 1.6)), zorder=1.5)      # the predicted functional dimensions
    ax.annotate("", xy=(fd + 0.5, 2e-8), xytext=(fs + 0.5, 2e-8), arrowprops=dict(arrowstyle="<->", lw=0.7, color="0.15", shrinkA=0, shrinkB=0, mutation_scale=6))
    ax.text((fd + fs) / 2 + 0.5, 1.1e-7, str(fs - fd), ha="center", va="bottom", fontsize=7, color="0.1")
    ax.set_yscale("log"); ax.set_ylim(1e-18, 8); ax.set_xlim(-0.02 * p, 1.02 * p); ax.set_yticks([1, 1e-5, 1e-10, 1e-15]); ax.minorticks_off()
    ax.grid(axis="y", lw=0.4, color="0.9"); ax.set_axisbelow(True); ax.set_xticks([1, 100, 200] if p < 300 else [1, 200, 400]); ax.set_title(title, fontsize=9, loc="left", pad=3)
    ax.legend([hs[1], hs[0]], [f"{short}: {fd}", f"standard: {fs}"], title=f"{p} parameters", loc="lower left", bbox_to_anchor=(0.025, 0.05), fontsize=7, title_fontsize=7, alignment="left",
              handlelength=1.6, handletextpad=0.5, labelspacing=0.25, borderpad=0.0, borderaxespad=0.0)
axes[0].set_ylabel(r"$s_i/s_1$", labelpad=1); fig.supxlabel(r"index $i$ of the singular value, largest first", fontsize=8, y=0.012, x=0.545)
fig.savefig("../figs/spectra_three_designs.pdf")
