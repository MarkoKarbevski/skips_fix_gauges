"""Figure 4: images of Qwen-Image-2.1-Turbo when a rotation of its hidden states is absorbed into the weights.

Usage: python figure4.py DIR       DIR holds the pictures <prompt>_<variant>.png of decode.py; writes ../../figs/absorbed_rotation_images.jpg
       python figure4.py           draws ../../figs/absorbed_rotation_errors.pdf from ../output/absorbed_rotation_velocities.json"""
import json, sys
import numpy as np

PROMPTS = ["fox", "still", "sign", "city"]
COLUMNS = ["original", "4_bits", "rotation", "proportional", "rotation_16", "rotation_keep_64"]


def pictures(folder, px=400, gap=12):
    from PIL import Image
    n, m = len(PROMPTS), len(COLUMNS); im = Image.new("RGB", (m * px + (m - 1) * gap, n * px + (n - 1) * gap), "white")
    for i, p in enumerate(PROMPTS):
        for j, v in enumerate(COLUMNS): im.paste(Image.open(f"{folder}/{p}_{v}.png").convert("RGB").resize((px, px), Image.LANCZOS), (j * (px + gap), i * (px + gap)))
    im.save("../../figs/absorbed_rotation_images.jpg", quality=86)


def errors(out="../../figs/absorbed_rotation_errors.pdf"):
    import matplotlib; matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({"font.family": "serif", "font.serif": ["STIXGeneral", "Times New Roman", "DejaVu Serif"], "mathtext.fontset": "stix",
        "font.size": 9, "axes.labelsize": 9, "axes.titlesize": 9, "legend.fontsize": 8.2, "xtick.labelsize": 7.8, "ytick.labelsize": 7.8,
        "axes.linewidth": 0.6, "xtick.major.size": 3, "ytick.major.size": 3, "xtick.major.width": 0.6, "ytick.major.width": 0.6,
        "axes.spines.top": False, "axes.spines.right": False, "legend.frameon": False, "savefig.bbox": "tight", "pdf.fonttype": 42})
    rec = [r for r in json.load(open("../output/absorbed_rotation_velocities.json")) if r["forced"]]
    get = lambda n: [next(r["velocity"] for r in rec if r["name"] == n and r["step"] == j) for j in range(1, 9)]
    lines = [("rotation", "rotation absorbed", "#C8501E", "-", "o", 1.8), ("proportional", "proportional modulation", "#222222", (0, (3, 1.3)), "x", 1.2),
             ("rotation 16", "rotation in blocks of 16", "#2A62C4", "-", "s", 1.2), ("4 bits", "weights in 4 bits", "#6B6B6B", "-", "^", 1.2), ("8 bits", "weights in 8 bits", "#6B6B6B", (0, (1, 1.2)), "v", 1.2)]
    fig, ax = plt.subplots(figsize=(4.0, 1.9)); x = np.arange(1, 9)
    for n, lab, c, ls, mk, lw in lines: ax.plot(x, get(n), color=c, ls=ls, marker=mk, ms=3.6, lw=lw, label=lab, zorder=3 + (n == "proportional"))
    ax.set_yscale("log"); ax.set_ylim(0.004, 1); ax.set_yticks([0.01, 0.1, 1]); ax.set_yticklabels(["0.01", "0.1", "1"]); ax.minorticks_off()
    ax.set_xlim(0.7, 8.3); ax.set_xticks(x); ax.grid(axis="y", lw=0.4, color="#E3E3E3", zorder=0)
    ax.set_xlabel("step of the sampler"); ax.set_ylabel("error of the output"); ax.legend(loc="center left", bbox_to_anchor=(1.01, 0.5), handlelength=2.2, labelspacing=0.5)
    fig.savefig(out); return fig


if __name__ == "__main__":
    pictures(sys.argv[1]) if len(sys.argv) > 1 else errors()
