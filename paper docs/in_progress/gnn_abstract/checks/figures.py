"""Figures 1 to 3 of the paper, written to ../figs/, from the files in output/."""
import re
import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyBboxPatch, Patch, Rectangle

plt.rcParams.update({'font.family': 'serif', 'font.serif': ['STIXGeneral', 'Times New Roman'], 'mathtext.fontset': 'stix', 'font.size': 9, 'axes.titlesize': 9, 'axes.labelsize': 9, 'xtick.labelsize': 8, 'ytick.labelsize': 8, 'legend.fontsize': 8,
                     'pdf.fonttype': 42, 'axes.spines.top': False, 'axes.spines.right': False, 'axes.linewidth': .7, 'xtick.major.width': .7, 'ytick.major.width': .7})
BASIS, FEW, NEVER, GRAY = '#d9702b', '#2f6db3', '#e6b84c', '#6b6b6b'; LIGHT = {BASIS: '#f7e1d3', FEW: '#dfe9f5', NEVER: '#faf0d4'}


def counts():
    """name -> (parameters, redundant) from output/published.txt and, for the GCN on one graph, from output/one_graph.txt"""
    out = {}
    for l in open('output/published.txt'):
        m = re.match(r'(\S+) .*?\s{2,}([\d,]+)\s+([\d,]+)\s+[\d.]+ %', l)
        if m: out[m[1]] = tuple(int(v.replace(',', '')) for v in m.groups()[1:])
        m = re.match(r'   (\S+), .*?\s(Cora|Citeseer|Pubmed|AIFB|MUTAG|BGS|AM)\s+([\d,]+) \|\s+[\d,]+ \|\s+([\d,]+) = ', l)
        if m: out[m[1], m[2]] = tuple(int(v.replace(',', '')) for v in m.groups()[2:])
    text = open('output/one_graph.txt').read()
    for g in ('citeseer', 'cora'): m = re.search(g + r': .*?; ([\d,]+) parameters.*?active units: ([\d,]+) redundant', text, re.S); out['GCN', g.capitalize()] = tuple(int(v.replace(',', '')) for v in m.groups())
    m = re.search(r'; ([\d,]+) parameters.*?\): ([\d,]+) redundant', open('output/one_graph_pubmed.txt').read(), re.S); out['GCN', 'Pubmed'] = tuple(int(v.replace(',', '')) for v in m.groups())
    return out


def figure1():
    c = counts(); d = 128; parts = {'SchNet': ((d - 5)*d, 95*d), 'EGNN': (c['EGNN'][1] - 2*d*d - 8*d, 0), 'GraphCast': (0, 1146595)}
    many = [('SchNet', 'energies of molecules'), ('EGNN', 'energies of molecules'), ('GraphSAGE', 'posts on Reddit'), ('GIN', 'classes of molecules'), ('GraphCast', 'weather'), ('MPNN', 'energies of molecules'), ('GAT', 'functions of proteins'), ('GCN', 'any graph')]
    one = [(('GCN', 'Pubmed'), 'papers, Pubmed'), (('GCN', 'Cora'), 'papers, Cora'), (('GCN', 'Citeseer'), 'papers, Citeseer'), (('GAT', 'Cora'), 'papers, Cora'), (('GAT', 'Citeseer'), 'papers, Citeseer'), (('GCNII', 'Cora'), 'papers, Cora'), (('GCNII', 'Citeseer'), 'papers, Citeseer'), (('R-GCN', 'AIFB'), 'people, AIFB'), (('R-GCN', 'AM'), 'museum, AM')]
    fig = plt.figure(figsize=(5.5, 3.1)); ax = fig.add_axes([.335, .125, .53, .87]); y = 0; t = lambda x, y, s, ha, **k: ax.text(x, y, s, transform=ax.get_yaxis_transform(), ha=ha, va='center', **{'fontsize': 8, **k})
    for title, rows in (('For many graphs', many), ('For one graph', one)):
        t(-.62, y, title, 'left', fontweight='bold', color='black'); y += 1
        for key, task in rows:
            N, r = c[key]; name = key if isinstance(key, str) else key[0]; few, never = (r*(r > 100), 0) if isinstance(key, tuple) else parts.get(key, (0, 0)); left = 0
            for v, col in ((r - few - never, BASIS), (few, FEW), (never, NEVER)): ax.barh(y, 100*v/N, left=left, height=.74, color=col, lw=0); left += 100*v/N
            ax.text(left + 1.2, y, f'{left:.1f} %' if left < 10 or left > 99 else f'{left:.0f} %', va='center', fontsize=8, fontweight='bold'); t(-.6, y, name, 'left'); t(-.02, y, task, 'right', color=GRAY); t(1.25, y, f'{N/1e6:.0f} M' if N > 3e7 else f'{N/1e6:.1f} M' if N > 9.9e5 else f'{N/1e3:.0f} k', 'right', color=GRAY); y += 1
        y += .25
    ax.set_ylim(y - .55, -.6); ax.set_xlim(0, 100); ax.set_yticks([]); ax.set_xticks([0, 25, 50, 75, 100]); ax.set_xticklabels(['0', '25', '50', '75', '100 %']); t(.01, 0, 'Redundant share of the parameters', 'left', fontweight='bold'); t(1.25, 0, 'Parameters', 'right', fontweight='bold')
    fig.legend(handles=[Patch(color=BASIS, label='free basis or scale'), Patch(color=FEW, label='few different inputs'), Patch(color=NEVER, label='no effect')], loc='lower center', ncols=3, frameon=False, handlelength=1, handleheight=.8, columnspacing=1.6, borderaxespad=.1, bbox_to_anchor=(.58, -.01))
    fig.savefig('../figs/shares.pdf'); plt.close(fig)


def tools(ax):
    text = lambda x, y, t, **k: ax.text(x, y, t, ha=k.pop('ha', 'center'), va='center', **{'fontsize': 7.5, 'linespacing': 1.0, 'zorder': 5, **k})
    def arrow(p, q, **k): ax.annotate('', q, p, arrowprops={'arrowstyle': '-|>', 'lw': .8, 'shrinkA': 0, 'shrinkB': 0, 'mutation_scale': 6, 'color': 'black', **k})
    def box(x, y, w, h, t, face='white', edge='black', **k): ax.add_patch(FancyBboxPatch((x - w/2, y - h/2), w, h, boxstyle='round,pad=0,rounding_size=.035', facecolor=face, edgecolor=edge, lw=.8, zorder=3)); text(x, y, t, **k)
    return text, arrow, box


def figure2():
    fig = plt.figure(figsize=(5.5, 1.95)); ax = fig.add_axes([0, 0, .632, 1]); ax.set_xlim(0, 3.476); ax.set_ylim(0, 1.95); ax.axis('off'); text, arrow, box = tools(ax); text(.03, 1.85, '(a) The network', ha='left', fontweight='bold', fontsize=9); dark = '#a07a10'
    for y, t in ((.82, 'mesh'), (.05, 'grid')): ax.add_patch(Rectangle((.03, y), 3.42, .68, facecolor='#f4f4f4', edgecolor='none', zorder=0)); text(.07, y + .08, t, ha='left', color=GRAY)
    G, M, h = .42, 1.2, .3; X = dict(embed=.74, update=1.2, steps=1.71, update2=2.27, output=2.71)
    text(.27, G, 'weather\nnow'); arrow((.48, G), (.58, G)); [box(X[k], G, .32, h, t) for k, t in (('embed', 'embed'), ('update', 'update'), ('update2', 'update'), ('output', 'output'))]; arrow((.9, G), (1.04, G)); arrow((1.36, G), (2.11, G)); arrow((2.43, G), (2.55, G)); arrow((2.87, G), (2.97, G)); text(3.19, G, 'forecast')
    box(.27, M, .36, h, '471\nzeros', LIGHT[NEVER], NEVER); arrow((.45, M), (.58, M), color=NEVER); [box(X[k], M, w, h, t) for k, w, t in (('embed', .32, 'embed'), ('update', .32, 'update'), ('steps', .42, '16 steps'))]; arrow((.9, M), (1.04, M)); arrow((1.36, M), (1.5, M)); arrow((X['embed'] + .06, G + .15), (X['update'] - .06, M - .15)); arrow((X['steps'] + .06, M - .15), (X['update2'] - .06, G + .15)); arrow((1.92, M), (2.11, M), color=NEVER); box(X['update2'], M, .32, h, 'update', LIGHT[NEVER], NEVER); arrow((2.43, M), (2.55, M), color=NEVER); box(X['output'], M, .32, h, 'output', LIGHT[NEVER], NEVER); arrow((2.87, M), (2.97, M), color=NEVER); text(3.19, M, 'not used', color=dark)
    for x, t in ((.27, '0.24 M'), (X['update2'], '0.53 M'), (X['output'], '0.38 M')): text(x, 1.59, t, color=dark, fontweight='bold')
    b = fig.add_axes([.672, .235, .315, .6]); e = np.arange(-12, 1.01, .25)
    for l in open('output/graphcast_weights.txt'):
        m = re.match(r'(never|act): (\d+) numbers.*0\.25: (.+)', l)
        if m: h = np.array(m[3].split(), float)/int(m[2])/.25; b.stairs(h, e, fill=True, color=NEVER if m[1] == 'never' else '#8f8f8f')
    b.set_xlim(-11, .6); b.set_ylim(0, 1.5); b.set_xticks([-10, -8, -6, -4, -2, 0]); b.set_xticklabels([f'$10^{{{i}}}$' for i in (-10, -8, -6, -4, -2, 0)]); b.set_yticks([]); b.spines['left'].set_visible(False); b.set_xlabel('absolute value of a stored number'); b.text(-7.9, 1.3, 'no effect', color=dark, fontsize=8, ha='center'); b.text(-2.1, 1.08, 'all other matrices', color=GRAY, fontsize=8, ha='center'); fig.text(.668, 1.85/1.95, '(b) The released file', fontweight='bold', fontsize=9, va='center')
    fig.savefig('../figs/graphcast.pdf'); plt.close(fig)


def figure3():
    text_ = open('output/one_graph.txt').read(); rows = []
    for g in ('texas', 'cornell', 'wisconsin', 'citeseer', 'cora'): m = re.search(g + r': (\d+) nodes, \d+ edges, (\d+) features.*?linear model ([\d,]+) of.*?rank ([\d,]+) \(', text_, re.S); rows.append((g.capitalize(), *(int(v.replace(',', '')) for v in m.groups())))
    m = re.search(r'pubmed: (\d+) nodes, \d+ edges, (\d+) features.*?linear model ([\d,]+) of.*?: rank ([\d,]+) \(', open('output/one_graph_pubmed.txt').read(), re.S); rows.append(('Pubmed', *(int(v.replace(',', '')) for v in m.groups())))
    fig = plt.figure(figsize=(5.5, 1.85)); ax = fig.add_axes([0, 0, .47, 1]); ax.set_xlim(0, 2.585); ax.set_ylim(0, 1.85); ax.axis('off'); text, arrow, box = tools(ax); text(.03, 1.75, '(a) A GCN on the graph Citeseer', ha='left', fontweight='bold', fontsize=9)
    s = 1.05/3703; top = 1.45; u = .3/16; mid = top - 1.05/2
    def matrix(x, w, rows_, n, label, name, face='white', edge='black'): h = rows_*s if rows_ > 100 else rows_*u; ax.add_patch(Rectangle((x, mid - h/2), w*u, h, facecolor=face, edgecolor=edge, lw=.8)); text(x + w*u/2, mid + h/2 + .08, str(w)); text(x + w*u/2, .27, name); text(x - .07, mid, label, rotation=90)
    matrix(.3, 16, 3703, 0, '3,703 words', '$W_0$'); text(.76, mid, 'ReLU'); matrix(1.0, 6, 16, 0, '', '$W_1$'); text(.66, .1, '59,344 numbers', fontsize=8); arrow((1.28, mid), (1.72, mid)); text(1.5, mid + .16, 'same\noutputs'); matrix(2.1, 5, 2950, 0, '2,950 rows', 'table', LIGHT[FEW], FEW); text(2.15, .1, '14,750 numbers', color=FEW, fontsize=8)
    b = fig.add_axes([.775, .27, .135, .54]); t = lambda x, y, v, **k: b.text(x, y, v, transform=b.get_yaxis_transform(), va='center', **{'fontsize': 8, 'ha': 'right', **k})
    for i, (g, n, F, lin, gcn) in enumerate(rows): b.barh(i, 100*lin/gcn, color=FEW, height=.7); t(1.04, i, f'{100*lin/gcn:.0f} %' if lin == gcn or lin/gcn < .9 else f'{100*lin/gcn:.1f} %', ha='left', fontweight='bold'); t(-2.02, i, g, ha='left'); t(-.72, i, f'{n:,}', color=GRAY); t(-.08, i, f'{F:,}', color=GRAY)
    t(-.72, -1.05, 'nodes', color=GRAY); t(-.08, -1.05, 'features', color=GRAY); b.set_ylim(5.6, -.6); b.set_xlim(0, 100); b.set_yticks([]); b.set_xticks([0, 50, 100]); b.set_xticklabels(['0', '50', '100 %']); b.text(.3, 7.75, 'degrees of freedom, GCN = 100 %', transform=b.get_yaxis_transform(), ha='center', va='center', fontsize=8); fig.text(.5, 1.75/1.85, '(b) A linear model against the GCN', fontweight='bold', fontsize=9, va='center')
    fig.savefig('../figs/one_graph.pdf'); plt.close(fig)


if __name__ == '__main__': figure1(); figure2(); figure3()
