"""Redundant parameters of one linear-attention layer at the sizes of published models (from their configuration files), and the
percentage for rotary softmax attention with heads of width 128 at the same model dimension, which is (128 + 1) / (4 d). Then the
redundant parameters of all layers of a kind together, and their percentage of all parameters of the model."""
C = 4                                                            # kernel size of the short convolutions in all of these models

def gdn(d, H, h, Hv, hv):
    """Gated DeltaNet: W_Q, W_K; W_V, W_G, W_O; kernels; beta; alpha with bias and scale; gain"""
    return 2*d*H*h + 3*d*Hv*hv + C*(2*H*h + Hv*hv) + d*Hv + (d*Hv + Hv + Hv) + hv, (2*H*h + Hv*hv) + hv
def kda(d, H, h, r):
    """Kimi Delta Attention: W_Q, W_K, W_V, W_O; kernels; beta; two matrices of rank r (decay, gate); bias and scale; gain"""
    return 4*d*H*h + C*3*H*h + d*H + 2*(d*r + r*H*h) + H*h + H + h, 3*H*h + h + 2*r*r
def kda3(d, H, h, r):
    """the same with a gate of full rank and bounded decays (Kimi K3)"""
    return 5*d*H*h + C*3*H*h + d*H + (d*r + r*H*h) + H*h + H + h, 3*H*h + h + r*r + H
def mamba2(d, H, P, n, G):
    """Mamba-2: [z, x, B, C, dt] projection, kernels with bias, dt bias, A, D, gain, output projection"""
    m = H*P; c = m + 2*G*n; return d*(m + c + H) + (C + 1)*c + 3*H + m + m*d, c + m
def mamba3(d, H, P, n, rot, norm=False):
    """Mamba-3: [z, x, B, C, dt, A, trapezoid, angles] projection, dt bias, biases and gains of B and C, D, output projection"""
    m = H*P; return d*(2*m + 2*n + 3*H + rot//2) + H + 2*H*n + 2*n + H + m*d + (m if norm else 0), m + n - rot//2 + 1
def gated_attention(d, H, h, G, rot):
    """gated softmax attention of Qwen3-Next: queries and gates, keys, values, outputs, two gains"""
    return 2*d*H*h + 2*d*G*h + d*H*h + 2*h, G*h + h - rot//2

ROWS = [('Qwen3-Next-80B', 'Gated DeltaNet', 2048, gdn(2048, 16, 128, 32, 128)), ('Qwen3.5-397B', 'Gated DeltaNet', 4096, gdn(4096, 16, 128, 64, 128)),
        ('Qwen3.8-Flash-Next', 'Gated DeltaNet', 2560, gdn(2560, 16, 128, 48, 128)), ('Kimi Linear 48B', 'KDA', 2304, kda(2304, 32, 128, 128)), ('Kimi K3', 'KDA', 7168, kda3(7168, 96, 128, 128)),
        ('Nemotron 3 Nano', 'Mamba-2', 2688, mamba2(2688, 64, 64, 128, 8)), ('Mamba-3 1.5B', 'Mamba-3', 2048, mamba3(2048, 64, 64, 128, 64)),
        ('Qwen3-Next-80B', 'gated softmax attention', 2048, gated_attention(2048, 16, 256, 2, 64))]
# number of layers of this kind in the model, and all parameters of the model (published totals; Nemotron 3 Nano: 31.6B, counted from
# its configuration)
MODELS = {('Qwen3-Next-80B', 'Gated DeltaNet'): (36, 80e9), ('Qwen3-Next-80B', 'gated softmax attention'): (12, 80e9),
          ('Qwen3.5-397B', 'Gated DeltaNet'): (45, 397e9), ('Kimi Linear 48B', 'KDA'): (20, 48e9), ('Kimi K3', 'KDA'): (69, 2.8e12),
          ('Nemotron 3 Nano', 'Mamba-2'): (23, 31.6e9), ('Mamba-3 1.5B', 'Mamba-3'): (24, 1.5e9)}
if __name__ == '__main__':
    print(f'{"model":20s} {"layer":24s} {"d_model":>7s} {"parameters":>12s} {"redundant":>9s} {"percent":>8s}  softmax attention, percent')
    for name, layer, d, (P, r) in ROWS: print(f'{name:20s} {layer:24s} {d:7d} {P:12,d} {r:9,d} {100*r/P:8.4f}  {100*129/(4*d):.2f}')
    print(f'\n{"model":20s} {"layer":24s} {"layers":>6s} {"redundant":>10s}  percent of the entire model')
    for name, layer, d, (P, r) in ROWS:
        if (name, layer) in MODELS:
            n, total = MODELS[name, layer]; print(f'{name:20s} {layer:24s} {n:6d} {n*r:10,d}  {100*n*r/total:.2g}')
    d, (P, r) = ROWS[0][2:]; H, h = 32, 128; s = H*(h*h + h)
    print(f'\nQwen3-Next: {H} rotary softmax heads of width {h} have {s:,d} redundant parameters, {s - r:,d} more than a Gated DeltaNet layer; d(d-1)/2 = {d*(d-1)//2:,d}, ratio {(s - r)/(d*(d-1)//2):.3f}')
    d, H, h = 2304, 32, 128
    print(f'Kimi Linear: 32 softmax heads of width 128 have {2*H*h*h:,d} redundant parameters without rotary embeddings, {H*(h*h + h):,d} with them; W_Q, W_K, W_V, W_O have {4*d*H*h:,d}')
    print(f'one softmax head of width 128: {2*h*h:,d}; without softmax {2*h*h+1:,d}; delta rule {h*(h-1)//2 + h*h + 1:,d}; output gate {h*(h-1)//2 + h + 1:,d}; normalized q, k {h*(h+1)//2:,d}; gate per channel {h}; SiLU 0; convolution {3*h}; gain {4*h}')
