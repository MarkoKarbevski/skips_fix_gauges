"""Draws the two figures of the paper from output/spectra.npz and from the formulas of the paper."""
import os, sys, numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from spectra import DESIGNS, D_MODEL
from layers import redundant

plt.rcParams.update({'font.family': 'STIXGeneral', 'mathtext.fontset': 'stix', 'font.size': 9, 'axes.titlesize': 9, 'axes.labelsize': 9, 'xtick.labelsize': 7.5,
                     'ytick.labelsize': 7.5, 'legend.fontsize': 8, 'axes.spines.top': False, 'axes.spines.right': False, 'pdf.fonttype': 42, 'axes.linewidth': .7})
HYB, STD = '#C4420F', '#2B5FC1'

def network_rows(ax):
    """the two kinds of networks of Figure 1, from the input to the output; ax has the unit 1 inch in both directions"""
    LIN, SOFT, MLP, IO = '#F7D8CA', '#D3DDF4', '#EBEBEB', 'white'
    rows = [('hybrid', HYB, '-', ['linear', 'GELU'] * 3 + ['softmax', 'GELU']), ('standard', STD, (0, (3, 1.4)), ['softmax', 'GELU'] * 4)]
    for y, (kind, col, ls, layers) in zip((.31, .10), rows):
        ax.plot([.02, .22], [y, y], color=col, ls=ls, lw=1.5); ax.text(.27, y, kind, fontsize=8, va='center')
        boxes = [('embedding', .53, IO)] + [(n, .385, {'linear': LIN, 'softmax': SOFT, 'GELU': MLP}[n]) for n in layers] + [('$N$', .17, IO), ('readout', .43, IO)]
        x0 = x = .74; gap = (5.46 - x0 - sum(w for _, w, _ in boxes)) / (len(boxes) - 1); ax.plot([x0, 5.46], [y, y], color='.35', lw=.7, zorder=1)
        for name, w, fill in boxes:
            ax.add_patch(plt.Rectangle((x, y - .073), w, .146, fc=fill, ec='.35', lw=.6, zorder=2)); ax.text(x + w/2, y - .004, name, fontsize=7.5, ha='center', va='center', zorder=3); x += w + gap

def spectra_figure(npz, path):
    # Shows: Functional dimension at the same number of parameters: a drawing of the two kinds of networks, and three line plots, index of the singular value across, value up on a log scale, a hybrid against a standard transformer. The hybrid drops to rounding level later in every panel.
    # Methods:
    # 1. Small networks with random weights: a linear embedding, eight residual layers under pre-RMSNorm, an RMSNorm and a linear readout. Hybrids have three linear attention layers and one softmax attention layer, standard transformers four softmax attention layers, each followed by a GELU layer.
    # 2. Exact Jacobian of the outputs in all parameters on a batch with twice as many outputs as parameters; singular values divided by the largest.
    # 3. Line: median over 20 draws of weights and inputs; band: smallest to largest value.
    # 4. Vertical lines: functional dimension predicted by the theorems.
    Z = np.load(npz); W, H = 5.5, 2.02; fig = plt.figure(figsize=(W, H)); top = fig.add_axes([0, 1 - .42/H, 1, .42/H]); top.set_xlim(0, W); top.set_ylim(0, .42); top.axis('off'); network_rows(top)
    axes = fig.subplots(1, 3, sharey=True)
    for i, (ax, (name, hyb, std)) in enumerate(zip(axes, DESIGNS)):
        fd = {}
        for kind, layers, col, ls, lw in (('standard', std, STD, (0, (4, 1.6)), 1.2), ('hybrid', hyb, HYB, '-', 1.6)):
            S = np.maximum(Z[f'{i}_{kind}'], 1e-18); P = S.shape[1]; x = np.arange(1, P + 1); fd[kind] = P - redundant(D_MODEL, layers)
            ax.fill_between(x, S.min(0), S.max(0), color=col, alpha=.16, lw=0); ax.plot(x, np.median(S, 0), color=col, ls=ls, lw=lw)
            ax.axvline(fd[kind], color=col, lw=.8, ls=(0, (1.2, 1.4)))
        ax.set_yscale('log'); ax.set_ylim(1e-18, 6); ax.set_xlim(-.012*P, 1.012*P); ax.set_yticks([1, 1e-5, 1e-10, 1e-15]); ax.minorticks_off()
        ax.set_xticks([1, 500, 1000, 1500] + ([2000] if P > 2000 else [])); ax.grid(axis='y', color='.88', lw=.5); ax.set_axisbelow(True)
        ax.set_title(name, loc='left', pad=4)
        a, b = fd['standard'], fd['hybrid']; wide = b - a > .1*P      # the difference: above its arrow, or beside it where the arrow is short
        ax.annotate('', (a, 2e-8), (b, 2e-8), arrowprops=dict(arrowstyle='<->', lw=.8, shrinkA=0, shrinkB=0, mutation_scale=6 if wide else 5))
        if wide: ax.text((a + b)/2, 7e-8, str(b - a), ha='center', va='bottom', fontsize=8, bbox=dict(fc='white', ec='none', pad=.5))
        else: ax.text(a - .02*P, 2e-8, str(b - a), ha='right', va='center', fontsize=8)
        ax.text(.03, .36, f'{P:,} parameters', transform=ax.transAxes, fontsize=8, va='center')
        for y, kind, col, ls in ((.23, 'hybrid', HYB, '-'), (.10, 'standard', STD, (0, (3, 1.4)))):
            ax.plot([.03, .14], [y, y], transform=ax.transAxes, color=col, ls=ls, lw=1.4); ax.text(.17, y, f'{fd[kind]:,}', transform=ax.transAxes, fontsize=8, va='center')
    axes[0].set_ylabel('$s_i/s_1$', labelpad=1); axes[1].set_xlabel('index $i$ of the singular value, largest first', labelpad=2)
    fig.subplots_adjust(left=.098, right=.995, top=1 - .60/H, bottom=.36/H, wspace=.09); fig.savefig(path); return fig

def head_figure(path, h=128):
    # Shows: One softmax attention head turned into Kimi Delta Attention: stacked bars, one row per added component, redundant parameters of a head of width 128 across. They fall from 32,768 to 0 at the activations, and convolution and gains bring back 512.
    # Methods:
    # 1. Every row adds one component to the row above it.
    # 2. Bars: the dimension of the symmetries of one head of width 128 from the formulas of the paper, split by kind.
    # 3. The same formulas agree with the measured rank of the Jacobian for heads of width 2, 3 and 4.
    K, V, S = '#4C6FB1', '#D08A3E', '#3E8E6E'
    rows = [('softmax attention', h*h, h*h, 0, r'$2d_h^2$'), ('without softmax', h*h, h*h, 1, r'$2d_h^2+1$'), ('+ forget gate per head', h*h, h*h, 1, r'$2d_h^2+1$'),
            ('+ delta rule', h*(h-1)//2, h*h, 1, r'$d_h(d_h-1)/2+d_h^2+1$'), ('+ output gate', h*(h-1)//2, h, 1, r'$d_h(d_h-1)/2+d_h+1$'),
            ('+ normalized queries and keys', h*(h-1)//2, h, 0, r'$d_h(d_h-1)/2+d_h$'), ('+ forget gate per channel', 0, h, 0, r'$d_h$'), ('+ SiLU on queries, keys, values', 0, 0, 0, r'$0$'),
            ('+ short convolutions', 0, 0, 3*h, r'$3d_h$'), ('+ output normalization with gain', 0, 0, 4*h, r'$4d_h$')]
    fig, ax = plt.subplots(figsize=(5.5, 1.84))
    for y, (name, k, v, s, f) in enumerate(rows):
        left = 0
        for val, col in ((k, K), (v, V), (s, S)): ax.barh(y, val, left=left, color=col, height=.66, lw=0); left += val
        ax.text(left + 350, y, f'{f} $=$ {k+v+s:,}' if k + v + s else '$0$', va='center', fontsize=8)
    ax.set_yticks(range(len(rows)), [r[0] for r in rows], fontsize=8.5); ax.invert_yaxis(); ax.tick_params(axis='y', length=0); ax.spines['left'].set_visible(False)
    ax.set_xlim(0, 42500); ax.set_xticks([0, 10000, 20000, 30000], ['0', '10k', '20k', '30k']); ax.set_xlabel('redundant parameters of one head of width $d_h=128$', labelpad=2)
    for j, (lab, col) in enumerate((('basis of the queries and keys', K), ('basis of the values', V), ('single scales', S))):
        ax.add_patch(plt.Rectangle((.60, .36 - .105*j), .022, .06, transform=ax.transAxes, color=col, lw=0)); ax.text(.635, .39 - .105*j, lab, transform=ax.transAxes, va='center', fontsize=8)
    fig.subplots_adjust(left=.315, right=.995, top=.995, bottom=.205); fig.savefig(path); return fig

if __name__ == '__main__':
    out = sys.argv[1] if len(sys.argv) > 1 else '../figs'; os.makedirs(out, exist_ok=True)
    spectra_figure('output/spectra.npz', f'{out}/spectra_linear_attention.pdf'); head_figure(f'{out}/one_head.pdf')
