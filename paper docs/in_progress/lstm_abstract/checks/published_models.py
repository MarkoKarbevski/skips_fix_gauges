"""Evaluates the formulas of the paper at the sizes of published models (Table 2).  All sizes are those that the papers state."""
def lstm_layer(din, n, d=None):
    """parameters of an LSTM layer with one bias per gate; d: width of a recurrent projection"""
    return 4*n*(din + (d or n) + 1) + (n*d if d else 0)

def line(name, layers, inside, outside, total):
    """layers: parameters of the LSTM layers; inside: entries that the reductions fix there; outside: entries that they fix in the readout"""
    print(f'{name:12s} LSTM layers {layers:13,d}   fixed there {inside:10,d} = {100*inside/layers:6.3f} %   entire model {total:15,d}   redundant {inside + outside:10,d} = {100*(inside + outside)/total:7.4f} %')

# Zaremba et al. 2014: two plain layers, vocabulary 10,000, no skips
for name, n in (('Medium LSTM', 650), ('Large LSTM', 1500)):
    V, layers = 10000, 2*lstm_layer(n, n); line(name, layers, n*n + n, n + 1, V*n + layers + n*V + V)
# Jozefowicz et al. 2016: two layers of 8192 cells with a recurrent projection to 1024, vocabulary 793,471, no skips
V, n, d = 793471, 8192, 1024; layers = 2*lstm_layer(d, n, d); line('BIG LSTM', layers, 3*d*d + d, d + 1, V*d + layers + d*V + V)
# Merity et al. 2017: three plain layers of 1150, 1150 and 400 cells, word vectors of width 400, readout tied to them.  Counts of symmetries: the layers have different widths
V, d, n = 10000, 400, 1150; layers = lstm_layer(d, n) + lstm_layer(n, n) + lstm_layer(n, d); line('AWD-LSTM', layers, d, 1, V*d + layers + V)
# Beck et al. 2025, xLSTM 7B: 32 mLSTM layers and 32 SwiGLU layers under pre-RMSNorm, identity skips.  Counts of the symmetries inside the mLSTM layers
d, H, dk, dv, L, V = 4096, 8, 256, 512, 32, 50304
mlstm = 2*d*H*dk + 3*d*d + 2*(d*H + H) + H*dv; sym = H*(dk*dk + d + dv); up = 64*-(-int(d*2.6667)//64); swiglu = 3*d*up; total = 2*V*d + L*(mlstm + swiglu + 2*d) + d
print(f'xLSTM 7B     one mLSTM layer {mlstm:,d}, redundant {sym:,d} = {100*sym/mlstm:.3f} %; entire model {total:,d} (published: 6,865,424,896), SwiGLU width {up}; all mLSTM layers {L*sym:,d} = {100*L*sym/total:.4f} %')
print(f'             softmax attention with {H} heads of width {dv}: {2*H*dv*dv:,d} of {4*d*d:,d} = {100*2*H*dv*dv/(4*d*d):.2f} %')
