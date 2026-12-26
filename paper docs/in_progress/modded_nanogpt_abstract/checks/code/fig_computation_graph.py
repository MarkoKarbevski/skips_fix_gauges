"""Figure 2 of the draft: computation graph of the record model, drawn from the definition in Appendix A.

Usage: python fig_computation_graph.py [output.pdf]
"""
import sys
import matplotlib as mpl

mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Circle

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


style(frame=False)
W, Ht = 5.5, 8.3
fig = plt.figure(figsize=(W, Ht))
ax = fig.add_axes([0, 0, 1, 1]); ax.set_xlim(0, W); ax.set_ylim(0, Ht); ax.axis("off")

C_X0, C_B, C_VE, C_CA, C_ST = "#0072B2", "#C24A00", "#7B3294", "#555555", "black"
F_ATT, F_MLP, F_IO, F_MIX = "#DCE8F5", "#F1EBDD", "#F4F4F4", "#E4F1E4"
XL, XR = 1.42, 3.62            # the stream's boxes
XS = (XL + XR) / 2
X_X0, X_B = 0.62, 1.02         # lines on the left
X_C0, X_C3, X_C7, X_C9, X_VE = 3.86, 4.10, 4.34, 4.58, 5.28
BH = 0.18


def box(yc, text, fc, x0=XL, x1=XR, h=BH, ls="-", color="black", size=8):
    ax.add_patch(FancyBboxPatch((x0, yc - h / 2), x1 - x0, h, boxstyle="round,pad=0,rounding_size=0.04", fc=fc, ec="black", lw=0.7, ls=ls, zorder=3))
    ax.text((x0 + x1) / 2, yc, text, ha="center", va="center", fontsize=size, color=color, zorder=4)


def line(xs, ys, color, lw=0.9, z=1):
    ax.plot(xs, ys, color=color, lw=lw, solid_capstyle="round", zorder=z)


def arrow(x0, y0, x1, y1, color, lw=0.9):
    ax.annotate("", xy=(x1, y1), xytext=(x0, y0), arrowprops=dict(arrowstyle="-|>", color=color, lw=lw, shrinkA=0, shrinkB=0, mutation_scale=7), zorder=2)


def dot(x, y, color):
    ax.add_patch(Circle((x, y), 0.028, fc=color, ec=color, zorder=5))


# ---- rows
y_tok = Ht - 0.28; y_emb = Ht - 0.74; y_start = Ht - 1.20
pitch, dm_ = 0.49, 0.22
y_att = {l: Ht - 1.66 - pitch * l for l in range(10)}
y_mlp = {l: y_att[l] - dm_ for l in range(10)}
gap = lambda l: y_mlp[l] - BH / 2 - (pitch - dm_ - BH) / 2      # midway between the MLP of layer l and the next box
h10 = 0.50
y10 = y_att[9] - pitch - (h10 - BH) / 2
y_mlp[10] = y10 - h10 / 2 - 0.04 - BH / 2
y_mix = y_mlp[10] - 0.42; y_out = y_mix - 0.42

# ---- inputs
box(y_tok, r"tokens $z_1, \dots, z_T$", F_IO, x0=1.92, x1=3.12)
box(y_tok, "n-gram table $B$,\nrows $\\times$ signs $S$", F_IO, x0=0.22, x1=1.62, h=0.34)
box(y_tok, "value embeddings\n$E^{(1)}, E^{(2)}, E^{(8)}, E^{(10)}$", F_IO, x0=3.72, x1=5.42, h=0.34)
arrow(1.92, y_tok, 1.62, y_tok, C_ST); arrow(3.12, y_tok, 3.72, y_tok, C_ST)
arrow(XS, y_tok - BH / 2, XS, y_emb + BH / 2, C_ST)
box(y_emb, r"embedding $E$, smear, RMSNorm", F_IO)
line([XS, XS], [y_emb - BH / 2, y_out + BH / 2], C_ST, lw=1.3, z=1)          # the stream
yb = y_emb - 0.21
dot(XS, yb, C_X0); line([XS, X_X0], [yb, yb], C_X0); line([X_X0, X_X0], [yb, y_att[7]], C_X0)
ax.text(X_X0 - 0.07, yb + 0.03, r"$x^0$", color=C_X0, ha="right", va="bottom", fontsize=9)
line([X_B, X_B], [y_tok - 0.17, y10 - 0.12], C_B)
ax.text(X_B + 0.06, y_emb + 0.02, r"$b$", color=C_B, ha="left", va="center", fontsize=9)
y_ve_end = y_mix - 0.05
line([X_VE, X_VE], [y_tok - 0.17, y_ve_end], C_VE)
ax.text(X_VE + 0.05, y_emb + 0.02, r"$u^{\ell}$", color=C_VE, ha="left", va="center", fontsize=9)

# ---- start: x = x0 + eta0 b
ax.add_patch(Circle((XS, y_start), 0.085, fc="white", ec="black", lw=0.8, zorder=3)); ax.text(XS, y_start, "+", ha="center", va="center", fontsize=9, zorder=4)
dot(X_B, y_start, C_B); arrow(X_B, y_start, XS - 0.085, y_start, C_B)
ax.text(X_B + 0.20, y_start + 0.035, r"$\eta^0$", color=C_B, ha="center", va="bottom", fontsize=7)

# ---- layers
att_text = {0: "attention: paired heads", 1: "attention: values 64, projection", 2: "attention: paired heads",
            3: "attention: QK 128, projection, gate", 5: "attention: paired heads", 8: "attention: values 64"}
other_text = {4: "no attention", 6: r"skip: $+\ \mathrm{sig}(\lambda_{\mathrm{k}})\,\kappa\,c^3$", 7: "no attention", 9: "no attention"}
mlp_text = {l: "MLP" for l in range(11)}; mlp_text[8] = "two MLPs"; mlp_text[7] = "no MLP"
DASH = (0, (3, 2))
for l in range(10):
    if l in att_text:
        box(y_att[l], att_text[l], F_ATT)
    else:
        box(y_att[l], other_text[l], "white", ls=DASH, color="#444444" if l != 6 else "black")
    box(y_mlp[l], mlp_text[l], "white" if l == 7 else F_MLP, x0=XS - 0.55, x1=XS + 0.55, ls=DASH if l == 7 else "-", color="#444444" if l == 7 else "black")
    ax.text(0.20, y_att[l], str(l), ha="center", va="center", fontsize=9, fontweight="bold")
ax.text(0.20, y_att[0] + 0.30, "layer", ha="center", va="bottom", fontsize=8)
ax.text(0.20, y10, "10", ha="center", va="center", fontsize=9, fontweight="bold")
box(y10, "weights $\\mu(c^9)$ for every term\nattention: QK 128, gate, reads $N(c^7)$\nvalues $+\\ u^{10}, c^0, c^7, c^9$", F_ATT, h=h10)
box(y_mlp[10], "MLP", F_MLP, x0=XS - 0.55, x1=XS + 0.55)

# what enters from x0 (gates xi) and from b (gates eta)
xi = {0: r"$\xi^0$", 1: r"$\xi^1$", 2: r"$\xi^2$", 4: r"$\xi^4$", 5: r"$\xi^5$", 7: r"$\xi^7$"}
eta = {1: r"$\eta^1$", 4: r"$\eta^4$", 5: r"$\eta^5$", 9: r"$\eta^9$"}
for l, s in xi.items():
    yy = y_att[l] + (0.04 if l in eta else 0.0)
    dot(X_X0, yy, C_X0); arrow(X_X0, yy, XL, yy, C_X0)
    ax.text((X_X0 + X_B) / 2, yy + 0.03, s, color=C_X0, ha="center", va="bottom", fontsize=7)
for l, s in eta.items():
    yy = y_att[l] - (0.04 if l in xi else 0.0)
    dot(X_B, yy, C_B); arrow(X_B, yy, XL, yy, C_B)
    ax.text((X_B + XL) / 2, yy - 0.03, s, color=C_B, ha="center", va="top", fontsize=7)
dot(X_B, y10 - 0.12, C_B); arrow(X_B, y10 - 0.12, XL, y10 - 0.12, C_B)
ax.text((X_B + XL) / 2, y10 - 0.15, r"$\mu_{11}$", color=C_B, ha="center", va="top", fontsize=7)

# saved states: where they leave the stream, and their lines down to the final mix
y_col = y_mix + 0.04


def cache(xbus, y_from, label):
    dot(XS, y_from, C_CA); line([XS, xbus], [y_from, y_from], C_CA); line([xbus, xbus], [y_from, y_col], C_CA)
    ax.text(xbus + 0.035, y_from + 0.03, label, color=C_CA, ha="left", va="bottom", fontsize=8)


y_c0 = (y_start - 0.085 + y_att[0] + BH / 2) / 2
cache(X_C0, y_c0, r"$c^0$"); cache(X_C3, gap(3), r"$c^3$"); cache(X_C7, gap(7), r"$c^7$"); cache(X_C9, gap(9), r"$c^9$")
dot(X_C3, y_att[6], C_CA); arrow(X_C3, y_att[6], XR, y_att[6], C_CA)
dot(X_C0, y10 + 0.15, C_CA); arrow(X_C0, y10 + 0.15, XR, y10 + 0.15, C_CA)
dot(X_C7, y10 + 0.02, C_CA); arrow(X_C7, y10 + 0.02, XR, y10 + 0.02, C_CA)
# value embeddings into the values of four layers
for l in (1, 2, 8):
    dot(X_VE, y_att[l], C_VE); arrow(X_VE, y_att[l], XR, y_att[l], C_VE)
    ax.text(X_VE - 0.33, y_att[l] + 0.03, r"$u^{%d}$" % l, color=C_VE, ha="center", va="bottom", fontsize=7)
dot(X_VE, y10 - 0.13, C_VE); arrow(X_VE, y10 - 0.13, XR, y10 - 0.13, C_VE)
ax.text(X_VE - 0.33, y10 - 0.10, r"$u^{10}$", color=C_VE, ha="center", va="bottom", fontsize=7)

# ---- final mix and output
XML, XMR = 0.72, XR + 0.10
box(y_mix, r"final mix, group $g$:  $x + \sum_k(\nu_k + \delta_{k,g})\,\mathrm{source}_k$", F_MIX, x0=XML, x1=XMR, h=0.26)
line([X_C0, X_C9], [y_col, y_col], C_CA); arrow(X_C0, y_col, XMR, y_col, C_CA)
for xb in (X_C0, X_C3, X_C7):
    dot(xb, y_col, C_CA)
arrow(X_VE, y_ve_end, XMR, y_ve_end, C_VE)
box(y_out, r"RMSNorm, readout $D$, cap, softmax", F_IO)
ax.text(XS, y_out - 0.16, "probabilities of the next token", ha="center", va="top", fontsize=8)

# Shows: Computation graph of the record model: the stream runs down the middle through 11 layers (attention and MLP boxes); lines carry the normalized embedding x0 and the n-gram vector b (left), the saved states c0, c3, c7, c9 and the value embeddings (right) to the layers that read them and to the final mix.
# Methods:
# 1. Read the forward pass of the record model from its code (model/gpt.py and model/attention.py at commit 4ea6b93), as written out in the appendix of the paper.
# 2. Drew one box per attention sublayer and per MLP, in the order of the code, with the properties of each attention layer as text.
# 3. Drew each quantity that several layers read as a vertical line, with a dot where it leaves the stream or branches, and the name of the gate that weighs it.
# 4. Left out the trained gains on every sublayer, the nets that compute the gates, and two normalized sources of the final mix; the caption names them.
out = sys.argv[1] if len(sys.argv) > 1 else "record_model_computation_graph.pdf"
fig.savefig(out)
plt.close(fig)
