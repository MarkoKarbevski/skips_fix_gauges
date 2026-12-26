"""Draws the two figures of the paper from output/spectra.npz and from the formulas of the paper."""
import os, sys, numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from spectra import DESIGNS
from layers import redundant

plt.rcParams.update({'font.family': 'STIXGeneral', 'mathtext.fontset': 'stix', 'font.size': 9, 'axes.titlesize': 9, 'axes.labelsize': 9, 'xtick.labelsize': 7.5,
                     'ytick.labelsize': 7.5, 'legend.fontsize': 8, 'axes.spines.top': False, 'axes.spines.right': False, 'pdf.fonttype': 42, 'axes.linewidth': .7})
HYB, STD = '#C4420F', '#2B5FC1'

def spectra_figure(npz, path):
    # Shows: Functional dimension at the same number of parameters: three line plots, index of the singular value across, value up on a log scale, a hybrid against a standard transformer. The hybrid drops to rounding level later in every panel.
    # Methods:
    # 1. Small networks with random weights; hybrids have two linear-attention layers, one softmax attention layer and one GELU layer, standard transformers three softmax attention layers and a wider GELU layer.
    # 2. Exact Jacobian of the outputs in all parameters on a batch with twice as many outputs as parameters; singular values divided by the largest.
    # 3. Line: median over 20 draws of weights and inputs; band: smallest to largest value.
    # 4. Vertical lines: functional dimension predicted by the theorems.
    Z = np.load(npz); fig, axes = plt.subplots(1, 3, figsize=(5.5, 1.72), sharey=True)
    for i, (ax, (name, d, hyb, std)) in enumerate(zip(axes, DESIGNS)):
        fd = {}
        for kind, layers, col, ls, lw in (('standard', std, STD, (0, (4, 1.6)), 1.2), ('hybrid', hyb, HYB, '-', 1.6)):
            S = np.maximum(Z[f'{i}_{kind}'], 1e-18); P = S.shape[1]; x = np.arange(1, P + 1); fd[kind] = P - redundant(d, layers)
            ax.fill_between(x, S.min(0), S.max(0), color=col, alpha=.16, lw=0); ax.plot(x, np.median(S, 0), color=col, ls=ls, lw=lw)
            ax.axvline(fd[kind], color=col, lw=.8, ls=(0, (1.2, 1.4)))
        ax.set_yscale('log'); ax.set_ylim(1e-18, 6); ax.set_xlim(-8, P + 8); ax.set_yticks([1, 1e-5, 1e-10, 1e-15]); ax.minorticks_off()
        ax.set_xticks([1, 200, 400, 600] if P > 600 else [1, 200, 400]); ax.grid(axis='y', color='.88', lw=.5); ax.set_axisbelow(True)
        ax.set_title(name, loc='left', pad=5)
        ax.annotate('', (fd['standard'], 2e-8), (fd['hybrid'], 2e-8), arrowprops=dict(arrowstyle='<->', lw=.8, shrinkA=0, shrinkB=0, mutation_scale=6))
        ax.text((fd['standard'] + fd['hybrid'])/2, 6e-8, str(fd['hybrid'] - fd['standard']), ha='center', va='bottom', fontsize=8, bbox=dict(fc='white', ec='none', pad=.5))
        ax.text(.03, .33, f'{P} parameters', transform=ax.transAxes, fontsize=8, va='center')
        for y, kind, col, ls in ((.21, 'hybrid', HYB, '-'), (.09, 'standard', STD, (0, (3, 1.4)))):
            ax.plot([.03, .14], [y, y], transform=ax.transAxes, color=col, ls=ls, lw=1.4); ax.text(.17, y, f'{kind}: {fd[kind]}', transform=ax.transAxes, fontsize=8, va='center')
    axes[0].set_ylabel('$s_i/s_1$', labelpad=1); axes[1].set_xlabel('index $i$ of the singular value, largest first')
    fig.subplots_adjust(left=.098, right=.995, top=.885, bottom=.235, wspace=.09); fig.savefig(path); return fig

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
