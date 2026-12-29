"""Figures 1 to 3 of the paper, written to ../figs/.  Figures 2 and 3 read the files in output/."""
import re
import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyBboxPatch, Patch, Rectangle
from public_models import collect

plt.rcParams.update({'font.family': 'serif', 'font.serif': ['STIXGeneral', 'Times New Roman'], 'mathtext.fontset': 'stix', 'font.size': 9, 'axes.titlesize': 9, 'axes.labelsize': 9, 'xtick.labelsize': 8, 'ytick.labelsize': 8, 'legend.fontsize': 8,
                     'pdf.fonttype': 42, 'axes.spines.top': False, 'axes.spines.right': False, 'axes.linewidth': .7, 'xtick.major.width': .7, 'ytick.major.width': .7})
A, B, C, D, E, F, GRAY = '#d9702b', '#2f6db3', '#1b9e8a', '#e6b84c', '#9cc3ea', '#a6a6a6', '#6b6b6b'      # the reasons, in the order of public_models.py
LIGHT = {A: '#f7e1d3', B: '#dfe9f5', C: '#d5efeb'}


def figure1():
    fig = plt.figure(figsize=(5.5, 3.0)); ax = fig.add_axes([0, 0, 1, 1]); ax.set_xlim(0, 5.5); ax.set_ylim(0, 3.0); ax.axis('off')
    text = lambda x, y, t, **k: ax.text(x, y, t, ha=k.pop('ha', 'center'), va='center', **{'fontsize': 7.5, 'linespacing': 1.0, 'zorder': 5, **k})
    line = lambda p, **k: ax.plot([a for a, _ in p], [b for _, b in p], **{'color': 'black', 'lw': .8, 'zorder': 2, 'solid_joinstyle': 'miter', **k})

    def arrow(p, q, **k): ax.annotate('', q, p, arrowprops={'arrowstyle': '-|>', 'lw': .8, 'shrinkA': 0, 'shrinkB': 0, 'mutation_scale': 6, 'color': 'black', **k})

    def box(x, y, w, h, t, face='white', edge='black', **k): ax.add_patch(FancyBboxPatch((x, y - h/2), w, h, boxstyle='round,pad=0,rounding_size=.035', facecolor=face, edgecolor=edge, lw=.8, zorder=3)); text(x + w/2, y, t, **k)

    def badge(x, y, t, c): ax.add_patch(Circle((x, y), .075, facecolor=c, edgecolor='white', lw=.6, zorder=6)); text(x, y - .004, t, color='white', fontsize=7.5, fontweight='bold', zorder=7)
    # the network
    text(.02, 2.9, 'MACE-MP-0a medium, from the element of an atom to its energy', ha='left', fontweight='bold', fontsize=9); y, s = 2.33, 1.93
    text(.17, y, 'element\n$z$'); arrow((.37, y), (.5, y)); box(.5, y, .42, .3, 'row $z$\nof $E$'); arrow((.92, y), (1.28, y)); text(1.03, y + .12, '$h^{(0)}$')
    for t, x in ((1, 1.12), (2, 3.02)):
        ax.add_patch(FancyBboxPatch((x + .02, 1.73), 1.53, .93, boxstyle='round,pad=0,rounding_size=.05', facecolor='#f4f4f4', edgecolor='none', zorder=0)); text(x + .09, 2.58, f'layer {t}', ha='left', color=GRAY)
        box(x + .16, y, .47, .3, 'messages'); arrow((x + .63, y), (x + .71, y)); box(x + .71, y, .44, .3, 'products', LIGHT[C], C); badge(x + 1.13, y + .16, 'C', C); arrow((x + 1.15, y), (x + 1.23, y))
        plus = x + 1.485; box(x + 1.23, y, .13, .3, '$M$'); arrow((x + 1.36, y), (plus - .06, y)); ax.add_patch(Circle((plus, y), .06, facecolor='white', edgecolor='black', lw=.8, zorder=3)); text(plus, y, '$+$', fontsize=8)
        c, l = ((A, 'A'), (B, 'B'))[t - 1]; line([(x + .07, y), (x + .07, s), (x + .24, s)]); box(x + .24, s, .91, .24, 'matrix for element $z$', LIGHT[c], c); badge(x + 1.13, s + .13, l, c); line([(x + 1.15, s), (plus, s)]); arrow((plus, s), (plus, y - .06))
        if t == 2: box(x + 1.23, y, .13, .3, '$M$', LIGHT[B], B)
    arrow((2.665, y), (3.18, y)); text(2.91, y + .12, '$h^{(1)}$'); arrow((2.76, y), (2.76, 2.72)); text(2.76, 2.78, 'energy')
    arrow((4.565, y), (4.8, y)); text(4.7, y + .12, '$h^{(2)}$'); box(4.8, y, .29, .3, '16\nunits', LIGHT[B], B); arrow((5.09, y), (5.18, y)); text(5.34, y, 'energy')
    # what is left
    line([(.02, 1.58), (5.48, 1.58)], lw=.5, color='#cccccc')

    def stack(x, y, w, h, n, c, part=None):
        for i in reversed(range(n)): ax.add_patch(Rectangle((x + .035*i, y + .035*i), w, h, facecolor='white', edgecolor=c, lw=.7, zorder=3 - .1*i))
        if part: ax.add_patch(Rectangle((x + part[0], y + part[1]), part[2], part[3], facecolor=c, edgecolor='none', alpha=.55, zorder=3.5))

    def head(x, l, c, t): badge(x + .08, 1.42, l, c); text(x + .2, 1.42, t, ha='left', fontweight='bold', fontsize=8)
    foot = lambda x, t, c: text(x, .1, t, color=c, fontsize=8)
    head(.02, 'A', A, 'First skip'); stack(.12, .52, .5, .5, 3, A, (0, .3, .5, .07)); text(.4, .36, '89 matrices\n$128\\times128$'); arrow((.83, .8), (1.0, .8)); ax.add_patch(Rectangle((1.08, .58), .5, .4, facecolor=LIGHT[A], edgecolor=A, lw=.7)); [line([(1.08, .58 + .08*i), (1.58, .58 + .08*i)], lw=.4, color=A) for i in range(1, 5)]; text(1.33, .36, '89 rows\nof 128'); foot(.87, r'1.46 M $\to$ 0.01 M numbers', A)
    head(1.95, 'B', B, 'Last hidden state'); stack(2.03, .52, .5, .5, 3, B, (0, 0, .0625, .5)); text(2.31, .36, '90 matrices\n$128\\times128$'); arrow((2.74, .8), (2.91, .8)); stack(3.05, .52, .0625, .5, 3, B); text(3.14, .36, '90 matrices\n$128\\times16$'); foot(2.73, r'1.48 M $\to$ 0.18 M numbers', B)
    head(3.8, 'C', C, 'Products')
    for i, t in enumerate(('$a\\,b\\,c$', '$a\\,c\\,b$', '$b\\,a\\,c$', '$b\\,c\\,a$', '$c\\,a\\,b$', '$c\\,b\\,a$')): X, Y = 3.98 + .36*(i % 2), 1.14 - .23*(i//2); ax.add_patch(FancyBboxPatch((X - .15, Y - .085), .3, .17, boxstyle='round,pad=0,rounding_size=.03', facecolor='white', edgecolor=C, lw=.7)); text(X, Y, t)
    text(4.16, .36, '6 weights for\none product'); arrow((4.6, .8), (4.77, .8)); ax.add_patch(FancyBboxPatch((4.9, .715), .3, .17, boxstyle='round,pad=0,rounding_size=.03', facecolor=LIGHT[C], edgecolor=C, lw=.7)); text(5.05, .8, '$a\\,b\\,c$'); text(5.05, .36, 'one\nweight'); foot(4.62, r'1.30 M $\to$ 0.48 M numbers', C)
    fig.savefig('../figs/mace.pdf'); fig.savefig('../figs/mace.png', dpi=220); plt.close(fig)


SHOW = (('MACE-MP, 256 channels', 'MACE-MP, 256 channels'), ('MACE-MP-0a small', 'MACE-MP-0a small'), ('MACE-MP-0a medium', 'MACE-MP-0a medium'), ('MACE-MP-0a large', 'MACE-MP-0a large'), ('MACE-MH-1', 'MACE-MH-1'), ('MACE-OFF23 medium', 'MACE-OFF23 medium'), ('MACE-MPA-0 medium', 'MACE-MPA-0 medium'), ('MACE-OMAT-0 small', 'MACE-OMAT-0 small'), None,
        ('NequIP, tutorial', 'NequIP tutorial'), ('NequIP, aspirin', 'NequIP paper, aspirin'), ('NequIP, GNoME', 'GNoME'), ('NequIP-OAM-L', 'NequIP-OAM-L'), None, ('Allegro, tutorial', 'Allegro tutorial'), ('Allegro-OAM-L', 'Allegro-OAM-L'), None, ('SevenNet-0', 'SevenNet-0'))
LABEL = {'A': 'matrix where a row is enough', 'B': 'last hidden state', 'C': 'repeated products', 'D': 'outputs that nothing reads', 'E': 'more features than elements', 'F': 'bases and factors'}


def figure2():
    data = {n: (Z, N, r) for n, Z, N, r, _ in collect()}; fig = plt.figure(figsize=(5.5, 3.15)); ax = fig.add_axes([.315, .185, .565, .745]); y = 0; colours = dict(zip('ABCDEF', (A, B, C, D, E, F))); ticks = []
    for row in SHOW:
        if row is None: y += .45; continue
        name, key = row; Z, N, r = data[key]; left = 0
        for k in 'ABCDEF': ax.barh(y, 100*r[k]/N, left=left, height=.72, color=colours[k], lw=0); left += 100*r[k]/N
        t = lambda x, s, ha, **k: ax.text(x, y, s, transform=ax.get_yaxis_transform(), ha=ha, va='center', fontsize=8, **k)
        t(-.165, name, 'right'); t(-.02, str(Z), 'right', color=GRAY); ax.text(left + 1.2, y, f'{left:.1f} %' if left < 1 else f'{left:.0f} %', va='center', fontsize=8, fontweight='bold'); t(1.205, f'{N/1e6:.2f} M', 'right', color=GRAY); y += 1
    ax.set_ylim(y - .4, -.6); ax.set_xlim(0, 100); ax.set_yticks([]); ax.spines['left'].set_visible(True); ax.set_xticks([0, 25, 50, 75, 100]); ax.set_xticklabels(['0', '25', '50', '75', '100 %'])
    for x, s, ha in ((-.2, 'Model', 'right'), (-.02, 'Elements', 'right'), (.01, 'Redundant share of the parameters', 'left'), (1.205, 'Parameters', 'right')): ax.text(x, -1.15, s, transform=ax.get_yaxis_transform(), ha=ha, va='center', fontsize=8, fontweight='bold')
    fig.legend(handles=[Patch(color=colours[k], label=LABEL[k]) for k in 'ABCDEF'], loc='lower center', ncols=3, frameon=False, handlelength=1, handleheight=.8, columnspacing=1.4, labelspacing=.25, borderaxespad=.1, bbox_to_anchor=(.5, -.005))
    fig.savefig('../figs/models.pdf'); fig.savefig('../figs/models.png', dpi=220); plt.close(fig)


def figure3():
    fig, (a, b) = plt.subplots(1, 2, figsize=(5.5, 2.1), gridspec_kw={'wspace': .32, 'left': .085, 'right': .985, 'top': .89, 'bottom': .19}); curves = {}
    for file in ('mace', 'nequip'):
        for l in open(f'output/elements_{file}.txt'):
            m = re.match(r'(.+): (\d+) elements, (\d+) parameters, (\d+) redundant', l)
            if m: curves.setdefault(m[1], []).append((int(m[2]), 100*int(m[4])/int(m[3])))
    for name, label, c, mark, at in (('MACE-MP-0a medium', 'MACE-MP-0a medium', A, 'o', (9.5, 84)), ('MACE-MPA-0 medium', 'MACE-MPA-0 medium', B, 's', (1, 20)), ('NequIP-OAM-L', 'NequIP-OAM-L', C, '^', (1.05, 85)), ('SevenNet-0', 'SevenNet-0', GRAY, 'D', (1, 11.5))):
        x, y = zip(*curves[name]); a.plot(x, y, color=c, marker=mark, ms=3, lw=1.3); a.text(*at, label, color=c, fontsize=8, va='center')
    a.set_xscale('log'); a.set_xlim(.9, 100); a.set_ylim(0, 100); a.set_xticks([1, 3, 10, 30, 89]); a.set_xticklabels(['1', '3', '10', '30', '89']); a.minorticks_off(); a.set_yticks([0, 25, 50, 75, 100]); a.set_xlabel('number of elements'); a.set_ylabel('redundant share (%)'); a.set_title('(a) Number of elements', loc='left', fontweight='bold')
    rows = {}
    for l in open('output/untouched.txt'):
        m = re.match(r'MACE-MP-0a medium: (seen|unseen), (\d+) numbers.*steps of 0\.2: (.+)', l)
        if m: rows[m[1]] = (int(m[2]), np.array(m[3].split(), int))
    e = np.linspace(-6, 6, 61); x = np.linspace(-6, 6, 400)
    b.stairs(rows['unseen'][1]/rows['unseen'][0]/.2, e, fill=True, color='#cfcfcf'); b.plot(x, np.exp(-x**2/2)/np.sqrt(2*np.pi), color='black', lw=1, ls=(0, (4, 2))); b.stairs(rows['seen'][1]/rows['seen'][0]/.2, e, baseline=None, color=A, lw=1.3)
    b.text(1.05, .335, 'no effect:\n1,446,784 numbers', fontsize=8, color=GRAY, va='center'); b.text(1.6, .2, 'random numbers\nat the start', fontsize=8, va='center'); b.text(-5.9, .13, 'with effect:\n11,392 numbers', fontsize=8, color='#b4561a', va='center')
    b.set_xlim(-6, 6); b.set_ylim(0, .43); b.set_xticks([-6, -3, 0, 3, 6]); b.set_yticks([0, .2, .4]); b.set_xlabel('value'); b.set_ylabel('density'); b.set_title('(b) First skip after the training', loc='left', fontweight='bold')
    fig.savefig('../figs/elements.pdf'); fig.savefig('../figs/elements.png', dpi=220); plt.close(fig)


if __name__ == '__main__': figure1(); figure2(); figure3()
