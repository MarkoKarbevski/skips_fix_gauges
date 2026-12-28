"""Evaluates the formulas of the paper, and the counts of symmetries of Appendix F, at the sizes of published networks (Table 2).
All sizes are those that the papers state, unless a comment says otherwise."""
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
# Wu et al. 2016, GNMT: plain layers without biases.  Encoder: a layer in both directions, a layer that reads both outputs, six more layers.  Decoder: eight
# layers.  Word vectors for each language.  Counts of symmetries: the bases of the two tables; the clipped logits leave none in the softmax.  Not in the
# paper: 32,000 words for its 32K, and that every decoder layer reads the attention context beside its input
V, d = 32000, 1024; plain = lambda din: 4*d*(din + d); layers = 2*plain(d) + plain(2*d) + 6*plain(d) + 8*plain(2*d); attention = 2*d*d + d
line('GNMT', layers, 2*d*d, 0, 3*V*d + layers + attention)
# Peters et al. 2018, ELMo: two projected layers for each direction, the second with a skip; word vectors and softmax are shared.  Counts of symmetries: the bases
# of the word vectors and of the hidden states, the shift of the word vectors, the softmax.  From the authors' code: the biases, 793,471 words, the character
# embedding (261 of width 16) and the widths of the 2048 filters, in front of two highway layers and the map to width 512
V, n, d, F = 793471, 4096, 512, 2048; layers = 4*lstm_layer(d, n, d); filters = {1: 32, 2: 32, 3: 64, 4: 128, 5: 256, 6: 512, 7: 1024}
characters = 261*16 + sum((16*w + 1)*k for w, k in filters.items()) + 2*2*(F*F + F) + F*d + d
line('ELMo', layers, 2*d*d + d, d + 1, characters + layers + d*V + V)
# He et al. 2018, a speech recognizer: eight projected layers on 4 joined frames of 80 numbers, the third one on two joined rows; two projected layers on the labels; a
# hidden layer; a softmax.  Counts of symmetries: the bases of the ten outputs, the softmax.  Not in the paper: the width 128 of the label vectors
for name, V, published in (('Speech 76', 76, 117), ('Speech 4096', 4096, 120)):
    n, d, e = 2048, 640, 128; layers = sum(lstm_layer(w, n, d) for w in [320, d, 2*d] + [d]*5 + [e, d]); total = layers + V*e + 2*d*d + d + d*V + V
    line(name, layers, 10*d*d, d + 1, total); print(f'             published: {published}M parameters; {100*(10*d*d + d + 1)/(published*1e6):.4f} % of them')
# Beck et al. 2025, xLSTM 7B: 32 mLSTM layers and 32 SwiGLU layers under pre-RMSNorm, identity skips.  Counts of the symmetries inside the mLSTM layers
d, H, dk, dv, L, V = 4096, 8, 256, 512, 32, 50304
mlstm = 2*d*H*dk + 3*d*d + 2*(d*H + H) + H*dv; sym = H*(dk*dk + d + dv); up = 64*-(-int(d*2.6667)//64); swiglu = 3*d*up; total = 2*V*d + L*(mlstm + swiglu + 2*d) + d
print(f'xLSTM 7B     one mLSTM layer {mlstm:,d}, redundant {sym:,d} = {100*sym/mlstm:.3f} %; entire model {total:,d} (published: 6,865,424,896), SwiGLU width {up}; all mLSTM layers {L*sym:,d} = {100*L*sym/total:.4f} %')
print(f'             softmax attention with {H} heads of width {dv}: {2*H*dv*dv:,d} of {4*d*d:,d} = {100*2*H*dv*dv/(4*d*d):.2f} %')
