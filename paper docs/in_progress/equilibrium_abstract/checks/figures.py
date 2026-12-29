"""Figures 1 and 2 of the paper, written to ../figs/.  Figure 2 reads output/spectra.npz, which spectra.py writes."""
import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyBboxPatch

plt.rcParams.update({'font.family': 'serif', 'font.serif': ['STIXGeneral', 'Times New Roman'], 'mathtext.fontset': 'stix', 'font.size': 9, 'axes.titlesize': 9, 'axes.labelsize': 9, 'xtick.labelsize': 8, 'ytick.labelsize': 8, 'legend.fontsize': 8,
                     'pdf.fonttype': 42, 'axes.spines.top': False, 'axes.spines.right': False, 'axes.linewidth': .7, 'xtick.major.width': .7, 'ytick.major.width': .7})
BLUE, ORANGE, GRAY, LIGHT = '#2f6db3', '#d9702b', '#6b6b6b', '#8fb7e0'


def figure1():
    fig = plt.figure(figsize=(5.5, 1.95)); ax = fig.add_axes([0, 0, 1, 1]); ax.set_xlim(0, 5.5); ax.set_ylim(0, 1.95); ax.axis('off')
    title = lambda x, t: ax.text(x, 1.83, t, fontweight='bold', va='center')
    text = lambda x, y, t, **k: ax.text(x, y, t, ha=k.pop('ha', 'center'), va='center', **{'fontsize': 8, 'linespacing': 1.05, **k})
    line = lambda p, **k: ax.plot([a for a, _ in p], [b for _, b in p], **{'color': 'black', 'lw': .9, 'zorder': 2, 'solid_joinstyle': 'miter', **k})

    def arrow(p, q, **k): ax.annotate('', q, p, arrowprops={'arrowstyle': '-|>', 'lw': .9, 'shrinkA': 0, 'shrinkB': 0, 'mutation_scale': 7, 'color': 'black', **k})
    # (a) the network
    title(.02, '(a) One layer per step'); y = .92
    ax.add_patch(FancyBboxPatch((.52, y - .16), .56, .32, boxstyle='round,pad=0,rounding_size=.05', facecolor='#e8eff8', edgecolor=BLUE, lw=.9, zorder=3)); text(.8, y, 'layer $g$', zorder=4, fontsize=9)
    text(.12, y, '$x$', fontsize=9.5); arrow((.21, y), (.52, y)); line([(1.08, y), (1.29, y)]); ax.add_patch(Circle((1.37, y), .075, facecolor='white', edgecolor='black', lw=.9, zorder=3)); text(1.37, y, '$+$', zorder=4, fontsize=9)
    arrow((1.445, y), (1.7, y)); text(1.79, y, '$z$', fontsize=9.5); line([(1.79, y + .1), (1.79, 1.5), (.8, 1.5)]); arrow((.8, 1.5), (.8, y + .16)); arrow((1.79, y - .1), (1.79, .42)); text(1.79, .33, '$y$', fontsize=9.5); text(1.86, .65, '$D$', ha='left')
    line([(1.37, 1.5), (1.37, y + .16)], color=ORANGE, ls=(0, (3, 1.6))); arrow((1.37, y + .17), (1.37, y + .075), color=ORANGE); text(1.31, 1.27, 'skip', ha='right', color=ORANGE)
    text(.98, .1, 'The output $z$ is also the input.')
    # (b) what cancels
    title(2.2, '(b) The skip cancels')
    text(2.92, 1.5, r'$z \,=\, z + g(z,\, x)$', fontsize=10); text(2.92, 1.24, r'$\Updownarrow$', fontsize=9); text(2.92, .98, r'$0 \,=\, g(z,\, x)$', fontsize=10); text(2.92, .72, r'$\Updownarrow$', fontsize=9); text(2.83, .46, r'$0 \,=\, g(z,\, x)$', fontsize=10); text(3.245, .455, '$M$', fontsize=10, color=ORANGE)
    text(2.92, .1, 'Any invertible $M$: $d^2$ free numbers.', color=ORANGE)
    # (c) what it changes
    title(3.98, '(c) What the skips change'); zero = 1.03; line([(4.0, zero), (5.47, zero)], lw=.7, color=GRAY)
    for x, s, a, b in ((4.25, 1, 'many layers,', 'per layer'), (4.79, -1, 'one layer', 'per step'), (5.24, 1, 'two layers', 'per step')):
        c = BLUE if s > 0 else ORANGE; ax.bar(x, .36*s, width=.27, bottom=zero, color=c, zorder=2); text(x, zero + .47, '$+d^2$', color=c, fontsize=9.5) if s > 0 else text(x, zero + .12, '$-d^2$', color=c, fontsize=9.5); text(x, .52, a, fontsize=7.5); text(x, .39, b, fontsize=7.5)
    line([(4.555, .32), (4.555, 1.62)], lw=.6, color=GRAY, ls=(0, (2, 2)))
    text(5.0, 1.655, 'at equilibrium', fontsize=7.5, color=GRAY)
    text(4.74, .1, 'Degrees of freedom, for width $d$.')
    fig.savefig('../figs/cell.pdf'); fig.savefig('../figs/cell.png', dpi=220); plt.close(fig)


def figure2():
    d = np.load('output/spectra.npz'); fig, (a, b) = plt.subplots(1, 2, figsize=(5.5, 2.15), gridspec_kw={'wspace': .3, 'left': .095, 'right': .985, 'top': .9, 'bottom': .19})

    def curve(ax, key, col, label, ls='-', lw=1.4, z=2, band=True): s = np.maximum(d[f'curve {key}'], 1e-18); m = np.median(s, 0); i = np.arange(1, len(m) + 1); ax.plot(i, m, color=col, ls=ls, lw=lw, label=label, zorder=z); band and ax.fill_between(i, s.min(0), s.max(0), color=col, alpha=.18, lw=0)
    curve(a, 'none', BLUE, 'no skip'); curve(a, 'learned', LIGHT, 'learned skip', ls='--', lw=1.2, z=3); curve(a, 'identity', ORANGE, 'identity skip')
    a.text(163, 3e-11, '160', color=BLUE, fontsize=8, ha='left', va='center'); a.text(141, 3e-11, '144', color=ORANGE, fontsize=8, ha='right', va='center'); a.set_title('(a) At the equilibrium', loc='left', fontweight='bold')
    for T, c in ((2, '#c4c4c4'), (4, '#9d9d9d'), (8, '#747474'), (16, '#3f3f3f')): curve(b, T, c, f'{T} steps', lw=1.2, band=False)
    curve(b, 'identity', ORANGE, 'equilibrium', z=4, band=False); b.set_title('(b) Identity skip, step by step', loc='left', fontweight='bold')
    for ax in (a, b): ax.set_yscale('log'); ax.set_ylim(1e-18, 3); ax.set_yticks([1, 1e-5, 1e-10, 1e-15]); ax.set_xlabel('index $i$'); ax.legend(loc='lower left', frameon=False, handlelength=1.6, labelspacing=.25, borderaxespad=.1)
    a.set_xlim(0, 199); a.set_xticks([0, 50, 100, 150, 196]); b.set_xlim(0, 183); b.set_xticks([0, 50, 100, 144, 164, 180]); b.set_xticklabels(['0', '50', '100', '144', '164', '']); a.set_ylabel('singular value $s_i$')
    fig.savefig('../figs/spectra.pdf'); fig.savefig('../figs/spectra.png', dpi=220); plt.close(fig)


if __name__ == '__main__': figure1(); figure2()
