"""Figure 1: singular values of the parameter Jacobian of small transformers at one and at two timesteps.

Usage: python figure1.py data        about twelve minutes on two cores, writes output/figure1_singular_values.npz
       python figure1.py draw        writes ../figs/spectra_timesteps.pdf"""
import sys
import numpy as np

NP = {"1": 308, "2": 344}                                                    # parameters
SUB = {("1", "none"): (36, 24, 30), ("1", "id"): (36, 24, 6), ("2", "none"): (36, 24), ("2", "id"): (36, 24)}   # redundant: rescalings, layer symmetries, changes of basis
RANK = {k: NP[k[0]] - sum(v) for k, v in SUB.items()}


def data():
    import minidit as md
    base = dict(norm="rms", din=6, dout=6, ntxt=0, ncond=0, ntar=3, causal=False, planes=((1, 1.0),), mod="own", shift=False, bias=False,
                gate="id", mlp="gelu", qk="none", L=2, d=4, H=2, dh=2, m=6, zerocond=False)
    out = {}
    for S in (1, 2):
        for skip in ("id", "none"):
            c = md.cfg(**base, S=S, skip=skip); s = md.shapes(c); P = md.size(s); r, _ = md.single_count(c)
            assert (P, r) == (NP[str(S)], RANK[(str(S), skip)])
            rows = []
            for seed in range(500, 520):
                rng = np.random.default_rng(seed); v = md.draw(s, rng, c)
                J = md.jacobian(lambda v, i: md.single(v, i, c, s), v, md.inputs(c, rng, int(3 * P / (c.ntar * c.dout)) + 1))
                sv = np.linalg.svd(J, compute_uv=False); rows.append(sv / sv[0])
            a = np.array(rows); out[f"S{S}_{skip}"] = a
            print(S, skip, P, r, f"smallest value at the count {a[:, r - 1].min():.1e}, largest behind it {a[:, r].max():.1e}", flush=True)
    np.savez("output/figure1_singular_values.npz", **out)


def draw():
    import matplotlib; matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.family": "serif", "font.serif": ["STIXGeneral", "Times New Roman", "DejaVu Serif"], "mathtext.fontset": "stix",
        "font.size": 9, "axes.labelsize": 9, "axes.titlesize": 9, "legend.fontsize": 8.2, "xtick.labelsize": 7.8, "ytick.labelsize": 7.8,
        "axes.linewidth": 0.6, "xtick.major.size": 3, "ytick.major.size": 3, "xtick.major.width": 0.6, "ytick.major.width": 0.6,
        "axes.spines.top": False, "axes.spines.right": False, "legend.frameon": False, "axes.titlelocation": "left", "savefig.bbox": "tight", "pdf.fonttype": 42})
    BLUE, ORANGE, BLUEL, ORANGEL = "#2A62C4", "#C8501E", "#BBD0F2", "#F3C9B4"
    z = np.load("output/figure1_singular_values.npz")
    fig, axs = plt.subplots(1, 2, figsize=(6.05, 2.1), sharey=True, gridspec_kw=dict(wspace=0.08))
    for ax, S, title in zip(axs, ("1", "2"), ("one timestep, 308 parameters", "two timesteps, 344 parameters")):
        for skip, col, coll, ls, lab in (("none", ORANGE, ORANGEL, "-", "without skips"), ("id", BLUE, BLUEL, (0, (3, 1.3)), "with skips")):
            a = np.maximum(z[f"S{S}_{skip}"], 1e-18); i = np.arange(1, a.shape[1] + 1); k = (S, skip)
            ax.fill_between(i, a.min(0), a.max(0), color=coll, lw=0, alpha=0.55, zorder=1)
            ax.plot(i, np.median(a, 0), color=col, ls=ls, lw=1.5, zorder=3, label=f"{lab}\n{'−'.join(str(x) for x in (NP[S],) + SUB[k])} = {RANK[k]}")
            ax.axvline(RANK[k] + 0.5, color=col, lw=0.8, ls=":" if skip == "none" else (0, (1, 1.8)), zorder=2)
        ax.set_yscale("log"); ax.set_ylim(3e-18, 4); ax.set_yticks([1, 1e-5, 1e-10, 1e-15]); ax.minorticks_off()
        ax.set_xlim(-4, 352); ax.set_xticks([1, 100, 200, 300]); ax.set_title(title); ax.grid(axis="y", lw=0.4, color="#E3E3E3", zorder=0)
        ax.legend(loc="lower left", bbox_to_anchor=(0.0, 0.04), handlelength=1.55, handletextpad=0.5, borderaxespad=0.15, borderpad=0.2, labelspacing=0.45)
    axs[0].set_ylabel("$s_i/s_1$"); fig.supxlabel("index $i$ of the singular value, largest first", fontsize=9, y=-0.07)
    axs[0].annotate("", (218, 1.5e-7), (242, 1.5e-7), arrowprops=dict(arrowstyle="<->", lw=0.8, shrinkA=0, shrinkB=0))
    axs[0].text(247, 1.5e-7, "4 skips × 6", ha="left", va="center", fontsize=8.2)
    fig.savefig("../figs/spectra_timesteps.pdf")


if __name__ == "__main__":
    {"data": data, "draw": draw}[sys.argv[1]]()
