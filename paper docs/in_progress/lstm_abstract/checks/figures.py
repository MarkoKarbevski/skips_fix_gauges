"""Draws the spectra of the paper from output/spectra.npz."""
import os, sys, numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from spectra import NETWORKS, D_MODEL
from layers import redundant

plt.rcParams.update({'font.family': 'STIXGeneral', 'mathtext.fontset': 'stix', 'font.size': 9, 'axes.labelsize': 9, 'xtick.labelsize': 7.5, 'ytick.labelsize': 7.5,
                     'axes.spines.top': False, 'axes.spines.right': False, 'pdf.fonttype': 42, 'axes.linewidth': .7})
STYLES = [('#C4420F', (0, (4, 1.6))), ('#C4420F', '-'), ('#2B5FC1', (0, (4, 1.6))), ('#2B5FC1', '-')]        # color: plain or projected; dashed: no skips

def network_table(ax, P, x0=1.62, x1=4.52):
    """one row for each network: the style of its curve, its name, a drawing from the embedding E to the readout D with the identity skip of every layer,
    and the predicted numbers; ax has the unit 1 inch"""
    LSTM, TRAINED, LINE = '#F4F4F4', '#DBDBDB', dict(color='.35', lw=.7); top = ax.get_ylim()[1]
    for x, ha, head in ((0, 'left', f'{P} parameters each'), (4.98, 'right', 'functional\ndimension'), (5.5, 'right', 'redundant')): ax.text(x, top - .01, head, fontsize=8, ha=ha, va='top', linespacing=.95)
    for i, ((name, layers, skips), (col, ls)) in enumerate(zip(NETWORKS, STYLES)):
        y = top - .385 - .235*i; proj = layers[0][1].get('proj') is not None; red = redundant(D_MODEL, layers, skips)
        ax.plot([0, .27], [y, y], color=col, ls=ls, lw=1.4); ax.text(.34, y, name, fontsize=8, va='center')
        ax.text(4.98, y, str(P - red), fontsize=8, ha='right', va='center'); ax.text(5.5, y, str(red), fontsize=8, ha='right', va='center')
        boxes = [('$E$', .17, TRAINED)] + [b for _ in layers for b in ([('LSTM', .34, LSTM), ('$P$', .17, TRAINED)] if proj else [('LSTM', .34, LSTM)])] + [('$D$', .17, TRAINED)]
        x = x0; gap = (x1 - x0 - sum(w for _, w, _ in boxes))/(len(boxes) - 1); ax.plot([x0 - .10, x1 + .10], [y, y], zorder=1, **LINE)
        for box, w, fill in boxes:
            ax.add_patch(plt.Rectangle((x, y - .067), w, .134, fc=fill, ec='.35', lw=.6, zorder=2)); ax.text(x + w/2, y - .004, box, fontsize=7.5, ha='center', va='center', zorder=3)
            if box == 'LSTM' and skips[0]:          # the skip leaves the line before the layer and is added to its output behind it
                a, b, r, h = x - .27*gap, x + w + (gap + .17 if proj else 0) + .40*gap, .025, y + .105
                ax.plot([a, a, a + .03, b - .03, b, b], [y, h - .03, h, h, h - .03, y + r], solid_joinstyle='round', zorder=1, **LINE)
                ax.add_patch(plt.Circle((b, y), r, fc='white', ec='.35', lw=.6, zorder=2)); ax.plot([b - .6*r, b + .6*r], [y, y], zorder=3, **LINE); ax.plot([b, b], [y - .6*r, y + .6*r], zorder=3, **LINE)
            x += w + gap

def spectra_figure(npz, path):
    # Shows: Functional dimension of four LSTM networks with 768 parameters each: a drawing of the networks with their numbers and one line plot, index of the singular value across, value up on a log scale. Without projections the networks have 752 and, with skips, 768 degrees of freedom; with projections 704 and 752.
    # Methods:
    # 1. Four small networks with random weights and the same number of parameters: a linear embedding, five LSTM layers of 4 cells or three layers of 6 cells with a recurrent projection to width 4, and a linear readout, without skips or with an identity skip at every layer, without normalization.
    # 2. Exact Jacobian of the outputs in all parameters on 129 random sequences of four tokens; singular values divided by the largest.
    # 3. Line: median over 20 draws of weights and inputs; band: smallest to largest value.
    # 4. Vertical lines and table: functional dimension predicted by Theorem 1.
    Z = np.load(npz); W, H, h = 5.5, 2.55, 1.215; P = Z['0'].shape[1]; fig = plt.figure(figsize=(W, H)); top = fig.add_axes([0, 1 - h/H, 1, h/H]); top.set_xlim(0, W); top.set_ylim(0, h); top.axis('off'); network_table(top, P)
    ax = fig.add_axes([.52/W, .36/H, (W - .52 - .05)/W, (H - .36 - h - .03)/H]); x = np.arange(1, P + 1); lo = 601
    for i, ((name, layers, skips), (col, ls)) in enumerate(zip(NETWORKS, STYLES)):
        S = np.maximum(Z[str(i)], 1e-18); red = redundant(D_MODEL, layers, skips)
        ax.fill_between(x, S.min(0), S.max(0), color=col, alpha=.12, lw=0); ax.plot(x, np.median(S, 0), color=col, ls=ls, lw=1.4)
        if red: ax.axvline(P - red + .5, color='.45', lw=.7, ls=(0, (1.2, 1.4)), zorder=0)
    ax.set_yscale('log'); ax.set_ylim(3e-19, 1e-2); ax.set_xlim(lo - 1, P + 1); ax.set_yticks([1e-3, 1e-8, 1e-13, 1e-18]); ax.minorticks_off()
    ax.set_xticks([lo, 650, 704, 752, P]); ax.set_ylabel('$s_i/s_1$', labelpad=1); ax.set_xlabel(f'index $i$ of the singular value, largest first, from {lo} on', labelpad=2)
    fig.savefig(path); return fig

if __name__ == '__main__':
    out = sys.argv[1] if len(sys.argv) > 1 else '../figs'; os.makedirs(out, exist_ok=True); spectra_figure('output/spectra.npz', f'{out}/spectra.pdf')
