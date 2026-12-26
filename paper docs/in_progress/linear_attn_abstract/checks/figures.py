"""Draws the two figures of the paper from output/spectra.npz and from the formulas of the paper."""
import os, sys, numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from spectra import NETWORKS, D_MODEL
from layers import redundant

plt.rcParams.update({'font.family': 'STIXGeneral', 'mathtext.fontset': 'stix', 'font.size': 9, 'axes.titlesize': 9, 'axes.labelsize': 9, 'xtick.labelsize': 7.5,
                     'ytick.labelsize': 7.5, 'legend.fontsize': 8, 'axes.spines.top': False, 'axes.spines.right': False, 'pdf.fonttype': 42, 'axes.linewidth': .7})
# color and dashes of the curves of Figure 1, in the order of NETWORKS
STYLES = [('#2B5FC1', (0, (4, 1.6))), ('#C4420F', '-'), ('#1B7F5C', (0, (7, 1.3, 1.3, 1.3))), ('#7A3E9D', (0, (1.6, 1.1)))]

def network_rows(ax):
    """the two kinds of networks of Figure 1, from the input to the output, with the identity skip of every layer; ax has the unit 1 inch"""
    LIN, SOFT, MLP, IO, LINE = '#F7D8CA', '#D3DDF4', '#EBEBEB', 'white', dict(color='.35', lw=.7)
    for y, kind, layers in ((.345, 'hybrids', ['linear', 'GELU'] * 3 + ['softmax', 'GELU']), (.09, 'standard', ['softmax', 'GELU'] * 4)):
        ax.text(.02, y, kind, fontsize=8, va='center')
        boxes = [('embedding', .51, IO)] + [(n, .32 if n == 'GELU' else .37, {'linear': LIN, 'softmax': SOFT, 'GELU': MLP}[n]) for n in layers] + [('$N$', .16, IO), ('readout', .41, IO)]
        x0 = x = .51; gap = (5.46 - x0 - sum(w for _, w, _ in boxes)) / (len(boxes) - 1); ax.plot([x0, 5.46], [y, y], zorder=1, **LINE)
        for name, w, fill in boxes:
            ax.add_patch(plt.Rectangle((x, y - .073), w, .146, fc=fill, ec='.35', lw=.6, zorder=2)); ax.text(x + w/2, y - .004, name, fontsize=7.5, ha='center', va='center', zorder=3)
            if name in layers:      # the skip leaves the line before the layer and is added to its output behind it
                a, b, r, h = x - .27*gap, x + w + .40*gap, .025, y + .115
                ax.plot([a, a, a + .03, b - .03, b, b], [y, h - .03, h, h, h - .03, y + r], solid_joinstyle='round', zorder=1, **LINE)
                ax.add_patch(plt.Circle((b, y), r, fc='white', ec='.35', lw=.6, zorder=2)); ax.plot([b - .6*r, b + .6*r], [y, y], zorder=3, **LINE); ax.plot([b, b], [y - .6*r, y + .6*r], zorder=3, **LINE)
            x += w + gap

def spectra_figure(npz, path):
    # Shows: Functional dimension at the same number of parameters: a drawing of the two kinds of networks with a skip at every layer, and one line plot, index of the singular value across, value up on a log scale, four networks. The standard transformer drops to rounding level first.
    # Methods:
    # 1. Four small networks with random weights and the same number of parameters: a linear embedding, eight residual layers under pre-RMSNorm, an RMSNorm and a linear readout. Three hybrids have three linear attention layers and one softmax attention layer, the standard transformer has four softmax attention layers, each followed by a GELU layer.
    # 2. Exact Jacobian of the outputs in all parameters on a batch with twice as many outputs as parameters; singular values divided by the largest.
    # 3. Line: median over 20 draws of weights and inputs; band: smallest to largest value.
    # 4. Vertical lines and table: functional dimension predicted by the theorems.
    Z = np.load(npz); W, H, h = 5.5, 2.10, .47; fig = plt.figure(figsize=(W, H)); top = fig.add_axes([0, 1 - h/H, 1, h/H]); top.set_xlim(0, W); top.set_ylim(0, h); top.axis('off'); network_rows(top)
    ax = fig.add_axes([.52/W, .36/H, (W - .52 - .14)/W, (H - .36 - h - .07)/H]); T = ax.transAxes; P = Z['0'].shape[1]; x = np.arange(1, P + 1)
    for x0, ha, head in ((.02, 'left', f'{P:,} parameters each'), (.47, 'right', 'functional\ndimension'), (.60, 'right', 'redundant\nparameters')):
        ax.text(x0, .545, head, transform=T, fontsize=8, ha=ha, va='center', linespacing=.95)
    for i, ((name, layers), (col, ls)) in enumerate(zip(NETWORKS, STYLES)):
        S = np.maximum(Z[str(i)], 1e-18); red = redundant(D_MODEL, layers); y = .40 - .105*i
        ax.fill_between(x, S.min(0), S.max(0), color=col, alpha=.13, lw=0); ax.plot(x, np.median(S, 0), color=col, ls=ls, lw=1.4); ax.axvline(P - red, color=col, lw=.7, ls=(0, (1.2, 1.4)))
        ax.plot([.02, .095], [y, y], transform=T, color=col, ls=ls, lw=1.4); ax.text(.11, y, name, transform=T, fontsize=8, va='center')
        ax.text(.47, y, f'{P - red:,}', transform=T, fontsize=8, ha='right', va='center'); ax.text(.60, y, str(red), transform=T, fontsize=8, ha='right', va='center')
    ax.set_yscale('log'); ax.set_ylim(1e-18, 6); ax.set_xlim(-.006*P, 1.002*P); ax.set_yticks([1, 1e-5, 1e-10, 1e-15]); ax.minorticks_off()
    ax.set_xticks([1, 500, 1000, 1500, P], ['1', '500', '1,000', '1,500', f'{P:,}']); ax.set_ylabel('$s_i/s_1$', labelpad=1); ax.set_xlabel('index $i$ of the singular value, largest first', labelpad=2)
    fig.savefig(path); return fig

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
