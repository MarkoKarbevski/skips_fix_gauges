"""Figures 1 and 2 of the paper, written to ../figs/.  Figure 2 reads output/spectra.npz, which spectra.py writes."""
import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Circle, Rectangle
from kan_layers import bsplines, silu, torch

plt.rcParams.update({'font.family': 'serif', 'font.serif': ['STIXGeneral', 'Times New Roman'], 'mathtext.fontset': 'stix', 'font.size': 9, 'axes.titlesize': 9, 'axes.labelsize': 9, 'xtick.labelsize': 8, 'ytick.labelsize': 8, 'legend.fontsize': 8,
                     'pdf.fonttype': 42, 'axes.spines.top': False, 'axes.spines.right': False, 'axes.linewidth': .7, 'xtick.major.width': .7, 'ytick.major.width': .7})
BLUE, ORANGE, GRAY, LIGHT = '#2f6db3', '#d9702b', '#6b6b6b', '#c9c9c9'


def figure1():
    fig = plt.figure(figsize=(5.5, 2.15)); ax = fig.add_axes([0, 0, 1, 1]); ax.set_xlim(0, 5.5); ax.set_ylim(0, 2.15); ax.axis('off')
    s = torch.linspace(-1, 1 - 1e-9, 200); B = torch.cat([bsplines(s, 3, 3), silu(s)[:, None]], 1).numpy(); g = np.random.default_rng(7)

    def curve(): c = g.normal(size=7); y = B @ c; return (y - y.mean())/np.abs(y - y.mean()).max()

    def box(x, y, c, w=.46, h=.27, color=BLUE, shift=0., ghost=False):
        ax.add_patch(Rectangle((x - w/2, y - h/2), w, h, facecolor='white', edgecolor=GRAY, lw=.6, zorder=3))
        for k in range(1, 3): ax.plot([x - w/2 + w*k/3]*2, [y - h/2, y - h/2 + .05], color=GRAY, lw=.6, zorder=4)
        X = x + s.numpy()*w/2*.94
        if ghost: ax.plot(X, y + c*h*.26, color=LIGHT, lw=1., zorder=4)
        ax.plot(X, y + (c + shift)*h*.26, color=color, lw=1.2, zorder=5)

    def node(x, y, t): ax.add_patch(Circle((x, y), .115, facecolor='white', edgecolor='black', lw=.8, zorder=6)); ax.text(x, y - .005, t, ha='center', va='center', zorder=7, fontsize=8)
    # (a) the network
    ax.text(.02, 2.03, '(a) A KAN', fontweight='bold', va='center')
    inp, hid, out = [(.22, 1.42), (.22, .52)], [(1.17, 1.42), (1.17, .52)], (2.06, .97)
    for i, p in enumerate(inp):
        for j, q in enumerate(hid): ax.plot([p[0], q[0]], [p[1], q[1]], color=GRAY, lw=.8, zorder=1); f = .5 if i == j else .29; box(p[0] + (q[0] - p[0])*f, p[1] + (q[1] - p[1])*f, curve(), w=.4, h=.24)
    for j, q in enumerate(hid): ax.plot([q[0], out[0]], [q[1], out[1]], color=GRAY, lw=.8, zorder=1); box(.55*q[0] + .45*out[0], .55*q[1] + .45*out[1], curve(), w=.4, h=.24)
    for p, t in zip(inp + hid + [out], ('$x_1$', '$x_2$', '$h_1$', '$h_2$', '$y$')): node(*p, t)
    ax.text(1.1, .1, 'Every edge carries a function,\nevery node adds.', ha='center', va='center', fontsize=8, linespacing=1.05)
    # (b) what is free
    ax.text(2.42, 2.03, '(b) What is free', fontweight='bold', va='center')
    c1, c2 = curve()*.6, curve()*.6; h = (3.62, 1.36)
    for y, c, d in ((1.66, c1, .75), (1.06, c2, -.75)):
        ax.plot([2.5, h[0]], [y, h[1]], color=GRAY, lw=.8, zorder=1); box(2.88, y, c, w=.5, h=.34, color=ORANGE, shift=d, ghost=True); ax.text(3.17, y + (.1 if d > 0 else -.1), '$+a$' if d > 0 else '$-a$', color=ORANGE, va='center', fontsize=8.5)
    node(*h, '$h_1$'); ax.text(3.0, .72, 'a constant', ha='center', va='center', fontsize=8)
    ax.text(3.0, .42, r'$v \cdot c_k \,=\, \left(2v\right)\cdot\left(\frac{1}{2}c_k\right)$', ha='center', va='center', color=ORANGE, fontsize=9); ax.text(3.0, .1, 'a scale', ha='center', va='center', fontsize=8)
    # (c) the basis
    ax.text(3.98, 2.03, '(c) What fixes the basis', fontweight='bold', va='center')
    for x0, kind in ((4.02, 'kan'), (4.82, 'matrix')):
        y0, w = .95, .62; ax.add_patch(Rectangle((x0, y0), w, w, facecolor='white', edgecolor=GRAY, lw=.7))
        if kind == 'kan':
            for k in range(1, 5): ax.plot([x0 + w*k/5]*2, [y0, y0 + w], color=BLUE, lw=.8); ax.plot([x0, x0 + w], [y0 + w*k/5]*2, color=BLUE, lw=.8)
        else:
            cx, cy = x0 + w/2, y0 + w/2
            for a, col, z in ((0, GRAY, 1), (33, ORANGE, 2)):
                for b in (a, a + 90): r = np.deg2rad(b); ax.add_patch(FancyArrowPatch((cx - .24*np.cos(r), cy - .24*np.sin(r)), (cx + .26*np.cos(r), cy + .26*np.sin(r)), arrowstyle='-|>', mutation_scale=6, lw=.9, color=col, zorder=z))
        ax.text(x0 + w/2, y0 - .1, '$h_1$', ha='center', va='center', fontsize=8); ax.text(x0 - .08, y0 + w/2, '$h_2$', ha='center', va='center', fontsize=8)
        ax.text(x0 + w/2, 1.72, 'read by a KAN' if kind == 'kan' else 'by a matrix', ha='center', va='center', fontsize=8)
        ax.text(x0 + w/2, .52, 'it bends at\nfixed knots' if kind == 'kan' else 'every basis\nis as good', ha='center', va='center', fontsize=8, linespacing=1.05)
    fig.savefig('../figs/kan_graph.pdf'); fig.savefig('../figs/kan_graph.png', dpi=220); plt.close(fig)


def figure2():
    d = np.load('output/spectra.npz'); fig, (a, b) = plt.subplots(1, 2, figsize=(5.5, 2.15), gridspec_kw={'width_ratios': [1.25, 1], 'wspace': .38, 'left': .095, 'right': .985, 'top': .9, 'bottom': .19})
    for name, col, ls, fd in (('KAN, no skips', BLUE, '-', 228), ('KAN, identity skips', '#8fb7e0', '--', 228), ('MLP, no skips', ORANGE, '-', 252), ('MLP, identity skips', GRAY, '-', 279)):
        s = np.maximum(d[name], 1e-18); m = np.median(s, 0); i = np.arange(1, len(m) + 1); a.plot(i, m, color=col, ls=ls, lw=1.4 if ls == '-' else 1.1, label=name, zorder=3 if ls == '--' else 2); a.fill_between(i, s.min(0), s.max(0), color=col, alpha=.18, lw=0)
    for x, col, side in ((228, BLUE, -1), (252, ORANGE, 1), (279, GRAY, 1)): a.text(x + 3*side, 3e-12, str(x), color=col, ha='right' if side < 0 else 'left', va='center', fontsize=8)
    a.set_yscale('log'); a.set_ylim(1e-18, 3); a.set_yticks([1, 1e-5, 1e-10, 1e-15]); a.set_xlim(0, 292); a.set_xticks([0, 100, 200, 288]); a.set_xlabel('index $i$'); a.set_ylabel('singular value $s_i$'); a.legend(loc='lower left', frameon=False, handlelength=1.6, labelspacing=.25, borderaxespad=.1); a.set_title('(a) 288 parameters each', loc='left', fontweight='bold')
    G, v = d['grids'], d['left']
    for k, (name, col, mk) in enumerate((('basis', BLUE, 'o'), ('scale', ORANGE, 's'), ('origin', GRAY, '^'))):
        m = np.median(v[:, :, k], 1); b.plot(G, m, color=col, marker=mk, ms=3.2, lw=1.2); b.fill_between(G, np.quantile(v[:, :, k], .1, 1), np.quantile(v[:, :, k], .9, 1), color=col, alpha=.15, lw=0)
    b.set_xscale('log'); b.set_yscale('log'); b.set_xticks([3, 5, 10, 20, 50, 100]); b.set_xticklabels(['3', '5', '10', '20', '50', '100']); b.minorticks_off(); b.set_xlabel('grid intervals $G$'); b.set_ylabel('part not absorbed'); b.set_yticks([1, 1e-2, 1e-4, 1e-6]); b.set_ylim(1e-7, 4)
    b.text(11, .32, 'change of basis', color=BLUE, fontsize=8, ha='left', va='center'); b.text(13, 6e-3, 'scale', color=ORANGE, fontsize=8, ha='left', va='center'); b.text(4.2, 1.2e-4, 'origin', color=GRAY, fontsize=8, ha='left', va='center'); b.set_title('(b) A finer grid absorbs more', loc='left', fontweight='bold')
    fig.savefig('../figs/spectra.pdf'); fig.savefig('../figs/spectra.png', dpi=220); plt.close(fig)


if __name__ == '__main__': figure1(); figure2()
