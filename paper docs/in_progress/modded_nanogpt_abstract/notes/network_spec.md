# The function family 𝒩: definition

This document defines a parametrized family of functions `F_θ`. Everything in it is a definition.
Row vectors throughout: a vector `x ∈ R^d` is a row, and a matrix acts on the right, `x W`.
Indices of layers, heads, channels and channel groups start at 0. Positions in a sequence start at 1.

## 1. Sizes

| symbol | meaning | large instance | 
|---|---|---|
| `d` | width of the stream | 768 |
| `H` | heads per attention layer, even | 6 |
| `w = d/H` | wide head width, even | 128 |
| `u = w/2` | narrow head width, even | 64 |
| `G = 2H` | channel groups; group `g` is the channels `[g·u, (g+1)·u)` | 12 |
| `c_g ≤ u` | gate channels | 6 |
| `c_s ≤ u`, `c_s ≥ c_g` | smear channels | 12 |
| `h` | hidden units of an MLP | 2816 |
| `m` | hidden units of a coefficient net | 64 |
| `m'` | hidden units of a gate net | 64 |
| `V` | vocabulary | 50304 |
| `N_b`, `N_t` | rows of the two halves of the n-gram table | 42301440 each |
| `S` | rows of the sign pool | 8192 |

Head `i ∈ {0..H-1}` owns the channels `[i·w, (i+1)·w)`, which are the groups `2i` and `2i+1`.
For `y ∈ R^d` write `y|_i ∈ R^w` for these channels of `y`, and `y|_i^u ∈ R^u` for the first `u` of them
(group `2i`). Write `y⟨g⟩ ∈ R^u` for the channels of group `g`.

## 2. Constants (fixed, not parameters)

- `ε > 0` and `ε_q > 0`.
- `N(x) = x / sqrt(|x|²/d + ε)` for a row `x ∈ R^d` (|x|² the sum of squares).
- `N_q(y) = y / sqrt(|y|²/q + ε_q)` for a row `y ∈ R^q`, `q ∈ {u, w}`.
- Angles `θ_1, …, θ_{u/2}`, pairwise distinct, in `(0, π)`. `rot(θ)` is the 2×2 rotation matrix.
  `R_u = blockdiag(rot(θ_1), …, rot(θ_{u/2}))` (u×u), and `R_w = blockdiag(R_u, I_u)` (w×w).
- Attention scales `σ_n, σ_w > 0`, window lengths `ω_s < ω_l` (positive integers).
- `gelu`, `relu`, `tanh`, the logistic function `sig(z) = 1/(1+e^{-z})`, `cap(z) = 23·sig((z+5)/7.5)`.
- Hash maps (arbitrary fixed functions): `β : {1..V}² → {1..N_b}`, `τ : {1..V}³ → {1..N_t}`,
  `ς_β : {1..V}² → {1..S}`, `ς_τ : {1..V}³ → {1..S}`; reserved values `β_0 ∈ {1..N_b}`, `τ_0 ∈ {1..N_t}`.
- Sign pool `Σ ∈ {+1,-1}^{S×d}`, with row 1 used where there is no history.
- The number `0.1` in the coefficient nets.

## 3. Parameters θ

Tables:
- `E ∈ R^{V×d}` (token embedding), `U ∈ R^{d×V}` (readout).
- `T_b ∈ R^{N_b×d}`, `T_t ∈ R^{N_t×d}` (n-gram table).
- `VE^ℓ ∈ R^{V×d}` for `ℓ ∈ {1, 2, 8, 10}` (value embeddings).

Smear: `ws ∈ R^{c_s}` (a row), `λs ∈ R`.

Attention layers `ℓ ∈ 𝒜 = {0, 1, 2, 3, 5, 8, 10}`. Query/key width `q_ℓ = w` for `ℓ ∈ {3, 10}` and `q_ℓ = u`
otherwise. Value width `v_ℓ = u` for `ℓ ∈ {1, 8}` and `v_ℓ = w` otherwise. Per head `i`:
- `WQ^ℓ_i, WK^ℓ_i ∈ R^{d×q_ℓ}`, `WV^ℓ_i ∈ R^{d×v_ℓ}`, `WO^ℓ_i ∈ R^{v_ℓ×d}`;
- scalars `s0^ℓ, s1^ℓ ∈ R` (one pair per attention layer).

MLPs `j ∈ ℳ = {0, 1, 2, 3, 4, 5, 6, 8, 8', 9, 10}` (layer 8 has two): `C^j ∈ R^{d×h}`, `P^j ∈ R^{h×d}`.

Scalars:
- `ra^ℓ` for `ℓ ∈ {0,1,2,3,4,5,7,8,9}`; `pa^ℓ` for `ℓ ∈ {0,1,2,3,5,8}`;
- `rm^ℓ` for `ℓ ∈ {0,…,9}`; `pm^ℓ` for `ℓ ∈ {0,1,2,3,4,5,6,8,9}`;
- `λk ∈ R` (skip).

Value-embedding gates: `Γ^ℓ ∈ R^{2c_g × H}` for `ℓ ∈ {1, 2, 8}`.

Gate nets, `j ∈ {pre, post}`: `A_j ∈ R^{d×m'}`, `B_j ∈ R^{m'×n_j}`, `b_j ∈ R^{n_j}`, with `n_pre = 3H+5`,
`n_post = H+7`; and one shared scalar `γ ∈ R`. The net is `gate_j(x) = γ·(gelu(x A_j) B_j + b_j) ∈ R^{n_j}`.

Coefficient nets:
- last layer: `A_L ∈ R^{d×m}`, `B_L ∈ R^{m×14}`, `b_L ∈ R^{14}`; `μ(x) = 0.1·(gelu(x A_L) B_L + b_L) ∈ R^{14}`;
- final mix: `A_F ∈ R^{d×m}`, `B_F ∈ R^{m×10}`, `b_F ∈ R^{10}`, `D_F ∈ R^{m×10×G}`;
  `ν(x) = 0.1·(gelu(x A_F) B_F + b_F) ∈ R^{10}` and `δ(x)[k,g] = 0.1·gelu(x A_F)·D_F[:,k,g]` for `k < 10`, `g < G`.

`Params` is the total number of entries listed in this section.

## 4. The function

Input: a sequence of tokens `z = (z_1, …, z_T) ∈ {1..V}^T`, any `T ≥ 1`.
Output: `F_θ(z) ∈ R^{T×V}`, row `t` is a probability vector.

### 4.1 Inputs of the stream

1. `e_t = E[z_t]`.
2. Smear: `x_1 = e_1` and, for `t ≥ 2`, `x_t = e_t + λs · sig( e_t[0:c_s] · ws^T ) · e_{t-1}`.
3. `x0_t = N(x_t)`.
4. n-gram vector: `nb_t = T_b[β_t] ⊙ Σ[σb_t] + T_t[τ_t] ⊙ Σ[σt_t]` (⊙ is the entrywise product), where
   `β_t = β(z_{t-1}, z_t)`, `σb_t = ς_β(z_{t-1}, z_t)` for `t ≥ 2` and `β_1 = β_0`, `σb_1 = 1`;
   `τ_t = τ(z_{t-2}, z_{t-1}, z_t)`, `σt_t = ς_τ(z_{t-2}, z_{t-1}, z_t)` for `t ≥ 3` and `τ_t = τ_0`, `σt_t = 1` for `t ≤ 2`.
5. `ve^ℓ_t = VE^ℓ[z_t]` for `ℓ ∈ {1, 2, 8, 10}`.
6. Pre gate: `gate_pre(x0_t) ∈ R^{3H+5}` is split, in this order, into
   `α^1_t ∈ R^H`, `α^3_t ∈ R^H`, `a^3_t ∈ R^H`, `ξ^0_t, ξ^1_t, ξ^2_t ∈ R`, `η^0_t, η^1_t ∈ R`.

### 4.2 Attention sublayer

`Attn_ℓ(n; aux, α, a)` takes the rows `n_t ∈ R^d` (t = 1..T), optional rows `aux_t ∈ R^d`, optional
`α_t ∈ R^H`, optional `a_t ∈ R^H`, and returns rows `out_t ∈ R^d`.

For each token `t` and head `i`:
- `qh_{t,i} = N_q( s0^ℓ · n_t WQ^ℓ_i )`, `kh_{t,i} = N_q( s0^ℓ · n_t WK^ℓ_i )` (rows of width `q_ℓ`);
- `v_{t,i} = s0^ℓ · n_t WV^ℓ_i + aux_{t,i}`, where `aux_{t,i} = aux_t|_i` if `v_ℓ = w`, `aux_t|_i^u` if `v_ℓ = u`,
  and `0` if there is no `aux`.

**Not paired** (`ℓ ∈ {1, 3, 8, 10}`). Write `R = R_{q_ℓ}`. The query is `q_{t,i} = qh_{t,i} R^{t}`.
The key is `k_{t,i} = kh_{t,i} R^{t}`, except that for `ℓ ∈ {3, 10}` and `t ≥ 2` its last `u` entries are
replaced by the last `u` entries of `kh_{t-1,i}` (key offset).
Token `t` attends to the tokens `s` with `max(1, t-ω) ≤ s ≤ t`, where `ω = ω_l` for `ℓ ∈ {3, 10}` and `ω = ω_s`
for `ℓ ∈ {1, 8}`. With `σ = σ_w` for `ℓ ∈ {3,10}` and `σ = σ_n` otherwise,
`π_{t,s,i} = softmax over these s of ( σ · q_{t,i} · k_{s,i}^T )` and `y_{t,i} = Σ_s π_{t,s,i} v_{s,i}`.

**Paired** (`ℓ ∈ {0, 2, 5}`; here `q_ℓ = u`, `R = R_u`). For `j ∈ {0..H/2-1}` form one sequence of length `2T`:
position `2t-1` holds the query, key and value of `(t, j)` and position `2t` those of `(t, j + H/2)`.
The phase of `(t, i)` is `φ(t,i) = 2(t-1) + (i mod 2)`: its query is `qh_{t,i} R^{φ(t,i)}` and its key is
`kh_{t,i} R^{φ(t,i)}`. Position `p` attends to the positions `p'` with `max(1, p-ω_s) ≤ p' ≤ p` of the same
sequence `j`, with weights `softmax( σ_n · query_p · key_{p'}^T )`, and `y` at position `p` is the weighted sum
of the values at these `p'`. Then `y_{t,j}` is `y` at position `2t-1` of sequence `j`, and `y_{t,j+H/2}` is
`y` at position `2t` of sequence `j`.

Then, in this order:
- if `α` is given (`ℓ ∈ {1, 3}`): `y_{t,i} ← y_{t,i} - tanh(α_{t,i}) · ( (y_{t,i}·v_{t,i}^T) / max(|v_{t,i}|², 1e-8) ) · v_{t,i}`;
- if `a` is given (`ℓ ∈ {3, 10}`): `y_{t,i} ← a_{t,i} · y_{t,i}`;
- `out_t = c_ℓ · Σ_i y_{t,i} WO^ℓ_i`, with `c_ℓ = s1^ℓ · pa^ℓ` for `ℓ ≠ 10` and `c_{10} = s1^{10}`.

### 4.3 MLP

`Mlp_j(n) = relu(n C^j)² P^j` (the square is entrywise).

### 4.4 The layers

All operations are per token `t`; the index `t` is left out. Start: `x ← x0 + η^0 · nb`, and `c0 := x`.

- **Layer 0.** `x ← ra^0 x + Attn_0(N(x)) + ξ^0 x0`. Then `x ← rm^0 x + pm^0 Mlp_0(N(x))`.
- **Layer 1.** `g = 2·sig( [ N(x)[0:c_g] , ve^1[0:c_g] ] Γ^1 ) ∈ R^H`; `aux|_i = g_i · ve^1|_i` for every head `i`;
  `x ← ra^1 x + Attn_1(N(x); aux, α^1) + ξ^1 x0 + η^1 nb`. Then `x ← rm^1 x + pm^1 Mlp_1(N(x))`.
- **Layer 2.** `g = 2·sig( [ N(x)[0:c_g] , ve^2[0:c_g] ] Γ^2 )`; `aux|_i = g_i · ve^2|_i`;
  `x ← ra^2 x + Attn_2(N(x); aux) + ξ^2 x0`. Then `x ← rm^2 x + pm^2 Mlp_2(N(x))`.
- **Layer 3.** `x ← ra^3 x + Attn_3(N(x); α = α^3, a = a^3)`. Then `x ← rm^3 x + pm^3 Mlp_3(N(x))`, and `c3 := x`.
- **Layer 4.** Post gate: `gate_post(x) ∈ R^{H+7}` is split, in this order, into
  `a^{10} ∈ R^H`, `ξ^4, ξ^5, ξ^7 ∈ R`, `η^4, η^5, η^9 ∈ R`, `κ ∈ R`.
  `x ← ra^4 x + ξ^4 x0 + η^4 nb`. Then `x ← rm^4 x + pm^4 Mlp_4(N(x))`.
- **Layer 5.** `x ← ra^5 x + Attn_5(N(x)) + ξ^5 x0 + η^5 nb`. Then `x ← rm^5 x + pm^5 Mlp_5(N(x))`.
- **Layer 6.** `x ← x + sig(λk) · κ · c3`. Then `x ← rm^6 x + pm^6 Mlp_6(N(x))`.
- **Layer 7.** `x ← ra^7 x + ξ^7 x0`. Then `x ← rm^7 x`, and `c7 := x`.
- **Layer 8.** `g = 2·sig( [ N(x)[0:c_g] , ve^8[0:c_g] ] Γ^8 )`; `aux|_i = g_i · ve^8|_i`;
  `x ← ra^8 x + Attn_8(N(x); aux)`. Then `x ← rm^8 x + pm^8 ( Mlp_8(N(x)) + Mlp_{8'}(N(x)) )` (both read the same `N(x)`).
- **Layer 9.** `x ← ra^9 x + η^9 nb`. Then `x ← rm^9 x + pm^9 Mlp_9(N(x))`.
- **Layer 10.** `c9 := x`, and `μ = μ(x) ∈ R^{14}` (entries `μ_0 … μ_13`).
  `aux = m_i · ve^{10}|_i + (μ_0 c0 + μ_1 c7 + μ_2 x)|_i` on head `i`, with `m_i = μ_6` for `i < H/2` and `m_i = μ_7` for `i ≥ H/2`.
  `x' = (1 + μ_5) x + μ_3 c0 + μ_4 c7`.
  `x'' = μ_8 x' + μ_9 Attn_{10}( N(c7); aux, a = a^{10} ) + μ_{10} c0 + μ_{11} nb`.
  `n10 := N(x'')`, and `x ← μ_{12} x'' + μ_{13} Mlp_{10}(n10)`.

(In the attention of layers 1 and 8, where `v_ℓ = u`, only `aux|_i^u` enters, as §4.2 says.)

### 4.5 Final mix and output

Sources: `src_0 = c0`, `src_1 = c7`, `src_2 = c9`, `src_3 = ve^1`, `src_4 = c3`, `src_5 = ve^2`, `src_6 = ve^{10}`,
`src_7 = ve^8`, `src_8 = n10`, `src_9 = N(c7)`.
With `ν = ν(x)` and `δ = δ(x)` at the current `x`: for every group `g`,

`xf⟨g⟩ = x⟨g⟩ + Σ_{k=0}^{9} ( ν_k + δ[k,g] ) · src_k⟨g⟩`.

Output: `F_θ(z)_t = softmax( cap( N(xf_t) U ) )` (cap entrywise, softmax over the `V` entries).

## 5. Small instances for computation

| name | `H` | `w` | `u` | `d` | `G` | `c_g` | `c_s` | `h` | `m` | `m'` | `V` | `N_b` | `N_t` | `S` | `ω_s` | `ω_l` |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| S1 | 2 | 4 | 2 | 8 | 4 | 1 | 2 | 9 | 3 | 3 | 10 | 5 | 5 | 4 | 2 | 4 |
| S2 | 4 | 4 | 2 | 16 | 8 | 1 | 2 | 17 | 3 | 3 | 18 | 7 | 7 | 4 | 2 | 4 |
| S3 | 2 | 8 | 4 | 16 | 4 | 2 | 3 | 17 | 4 | 4 | 18 | 7 | 7 | 6 | 2 | 4 |

In these instances take `ε = 0.1`, `ε_q = 0.1`, `σ_n = 1.3`, `σ_w = 0.85`, angles `θ_j = 0.7^{j}·1.1` (j = 1..u/2),
hash maps and the sign pool drawn once at random from a fixed seed (uniformly; `β_0 = N_b`, `τ_0 = N_t`),
sequences of length `T = 6`.
