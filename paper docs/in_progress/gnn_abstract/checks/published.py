"""The networks of graph_networks.py and GraphCast at the sizes of their publications or public codes.

  1  used on many graphs: parameters, redundant parameters by the count, and a test of the reduction with random weights at full size
  2  used on one graph: parameters against the numbers that the network produces there
usage: python published.py"""
import sys, time
import torch
import graph_networks as gn, graphcast, reductions

torch.set_num_threads(2)
MANY = [('GCN', 'gcn', dict(F=1433, h=16, C=7), dict(F=1433), 'Cora sizes: 1,433 features, 16 hidden units, 7 classes'), ('GAT', 'gat_ppi', dict(F=50, d=256, H=4, C=121, Hout=6), dict(F=50), 'protein graphs: heads 4 x 256, 4 x 256, 6 x 121'), ('GIN', 'gin', dict(F=7, h=64, C=2, layers=4), dict(F=7), 'molecules (MUTAG): 4 layers with 64 units'), ('MPNN', 'mpnn', dict(F=13, d=50, e=50, depth=4, bonds=4, steps=6, h=200, C=1, sets=12), dict(F=13, bonds=4), 'molecules (QM9): states of 50 numbers, edge networks with 4 layers of 50'), ('GraphSAGE', 'sage', dict(F=602, d=128, C=41), dict(F=602), 'posts on Reddit: 602 features, 2 x 128 units per layer, 41 classes'), ('SchNet', 'schnet', dict(d=128, T=6, types=5, basis=50, rows=100), dict(F=1, types=5), 'molecules (QM9): 128 features, 6 interactions, table of 100 elements, 5 used'), ('EGNN', 'egnn', dict(F=5, d=128, T=7, powers=3), dict(F=1, types=5), 'molecules (QM9): 128 features, 7 layers, 5 elements')]
print('used on many graphs                                                                        parameters  redundant   share   change by the reduction')
for name, key, sizes, graph, text in MANY:
    t = time.time(); change, k, N, count = reductions.test(key, few=gn.Graphs(2, 9, seed=1, **graph), **sizes); assert k == count; print(f'{name:10s} {text:78s} {N:11,d} {count:9,d}  {100*count/N:5.1f} %   {change:.0e}   {time.time() - t:.0f} s', flush=True)
d, L = 512, 16
for name, F, C in (('GraphCast', 474, 227),): s = graphcast.shapes(d, L, F, C); N = sum(int(torch.tensor(v).prod()) for v in s.values()); a, b = graphcast.count(d, L, F, C); print(f'{name:10s} {"weather: 512 features, 16 steps on the mesh, 474 inputs, 227 outputs":78s} {N:11,d} {a + b:9,d}  {100*(a + b)/N:5.1f} %   of these {a:,} never act = {100*a/N:.1f} %')

print('\nused on one graph                       parameters | numbers in the output, nodes x (classes - 1) | redundant at least')
GRAPHS = {'Cora': (2708, 1433, 7), 'Citeseer': (3327, 3703, 6), 'Pubmed': (19717, 500, 3)}; heads = {'Cora': 1, 'Citeseer': 1, 'Pubmed': 8}; deep = {'Cora': (64, 64), 'Citeseer': (32, 256), 'Pubmed': (16, 256)}
def row(name, graph, N, out): print(f'   {name:22s} {graph:9s} {N:13,d} | {out:11,d} | ' + (f'{N - out:13,d} = {100*(N - out)/N:.1f} %' if N > out else 'no statement'))
for g, (n, F, C) in GRAPHS.items():
    row('GCN, 16 units', g, F*16 + 16*C, n*(C - 1)); row('GAT, 8 heads x 8', g, 8*(F*8 + 2*9 + 8) + heads[g]*(64*C + 2*(C + 1) + C), n*(C - 1)); row('APPNP, 64 units', g, F*64 + 64*C, n*(C - 1)); L, h = deep[g]; row(f'GCNII, {L} layers x {h}', g, F*h + h + L*h*h + h*C + C, n*(C - 1))
for g, n, R, C, B, h in (('AIFB', 8285, 45, 4, 0, 16), ('MUTAG', 23644, 23, 2, 30, 16), ('BGS', 333845, 103, 2, 40, 16), ('AM', 1666764, 133, 11, 40, 10)):
    R = 2*R + 1; N = (B or R)*(n*h + h*C) + 2*R*B; row(f'R-GCN, {h} units' + (f', {B} bases' if B else ''), g, N, n*(C - 1))
