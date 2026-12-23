# Independent verification of `SkipsLean/PositionDepth/` (skipless transformers with rotary embeddings and position biases)

23 December 2026. Independent check of the note "Skipless transformers with rotary
embeddings and with position biases" and of `SkipsLean/PositionDepth/`. The scratch files named below
are not part of the library.

**Versions.** The wording remarks at the end were followed before publication, and the Lean checks were
repeated on the published files.

**Result in one line.** I found no error in the note, no wrong or vacuous Lean statement, and no
network whose rank differs from the theorem. The findings are small points of wording (end of file).

---

## Task 1. The note, line by line — verdict: correct

Recomputed by hand, step by step; the linear systems of Sections 3–4 also by script (Task 1b).
Not checked: the argument "along a ray" for ε > 0, which is in the extended abstract (C.4) and not
in this note; its formal version is in the Lean folder.

**Section 1.** q_t R^t (k_s R^s)^T = q_t R^{t−s} k_s^T, so K(t,s) = R^{t−s} (orientation of R is a
convention). ALiBi as K = I, b_i(t,s) = −μ_i (t−s): correct. Commutant of R for the standard angles
θ_j = 10000^{−2j/d_h} ∈ (0,1]: d_h different eigenvalues e^{±iθ_j}, dimension d_h. Correct.

**Section 2, the weight of token s.** e^{score_s − score_u}/(1+…) = e^{b(t,s)−b(t,u)} e^{−λr}/(1+…).
Correct. (The new version takes u as the token with the largest n_t Γ n_u^T, without the bias; that
is the right choice.) Power series in c_j e^{−λ r_j}: the Separation lemma applied to
ψ(c_1x_1,…,c_Nx_N). Correct.

**Lemma 2.**
- The relation: Σ q^i_{ts} r^i_{ts} = Σ κ^i_{ts} n_tΓ_i(t,s)n_s^T with κ^i_{tu} = Σ_s q^i_{ts},
  κ^i_{ts} = −q^i_{ts}; the rows of κ add up to 0, and κ ≠ 0 when q ≠ 0. Correct.
- Parity: the terms with t = s are even in n_t and contain no other row; a term (t,s') with s' ≠ s
  does not contain n_s. So the part odd in n_t and in n_s is exactly
  n_t(Σ_i κ^i_{ts}Γ_i(t,s) + κ^i_{st}Γ_i(s,t)^T)n_s^T. Correct, also for three or more tokens.
- Rows on the sphere (ε = 0): a polynomial that vanishes on an open part of a product of spheres
  (connected, d ≥ 2) vanishes on all of it; n_t → −n_t stays on the sphere; a bilinear form that
  vanishes on two spheres is 0. Correct.
- "Dense": the bad n lie in countably many zero sets of polynomials that are not 0. Correct.
- Almost all weights: in entry (k,l), k ≠ l, the monomials of q W_Q K(t,s) W_K^T are
  W_Q[k,·]W_K[l,·], those of q' W_K K(s,t)^T W_Q^T are W_K[k,·]W_Q[l,·]: disjoint. Neither term is 0
  when its coefficient and its kernel are not 0; heads have separate variables. Correct. It uses
  d ≥ 2 and K ≠ 0 at both orders of every pair of different tokens, as stated.

**Section 3, the identities at π = I.** ñ = nZ − c(n)n with c(n) = nZn^T/d is the derivative of
h/√(ε+|h|²/d) along hZ for every ε ≥ 0. At π = I: ẇ = ñS + nṠ = out Z' − c(n) out. Correct in the
three cases.

**Formula (2) for κ.** The derivative of n_tΓ(t,s)n_s^T along (ñ, Γ̇) is
aX_sb^T − (c(a)+c(b)) aΓ_sb^T; for s = t it is aX_ta^T − 2c(a) aΓ_ta^T. The difference is (2).
Correct. The bias has derivative 0.

**The row of ẇ − out Z'.** With weights (1−τ, τ) on (t,u) the weight of u moves by τ(1−τ)κ. Row t of
ẇ is τ(1−τ)κΔC_i + ãS + aṠ + τ(b̃−ã)C_i + τΔĊ_i; minus aSZ' + τΔC_iZ' this is the display. Correct.

**Proposition 3, no normalization.** Coefficients of τ and τ²: ΔD_i + κΔC_i = 0, κΔC_i = 0. So
D_i = 0, κ = 0, and the part linear in b gives X_u = 0. Correct.

**Proposition 3, ε = 0.** With aS and ΔC_i independent the multiple is −c(a) − κτ, and the
coefficient of τ is the displayed equation. b = −a gives D_i = ρ_i(S−2C_i). Two heads: I recomputed
the four scalar equations (entries p, q for (a,b); q, p for (b,a)). They use κ(a,b), κ(b,a) as two
numbers and the same pair of tokens, so they hold with a kernel: d_h < d gives ρ_i s_q = 0; d_h = d
gives ρ(s−2c_0)s/(s−c_0) = γc_0 = −γc_0. Then (κ−γ)bC_i + κa(S−C_i) = 0 and independence. Correct.
**One head:** D_i = 0 and (κ−γ)bS = 0. In (2) the terms aX_ub^T and (c(a)+c(b))aΓ_ub^T are odd in b
(c is even), so the even part of κ is −aX_ta^T + 2c(a)aΓ_ta^T, free of b, equal to c(b) − c(a):
c is constant, κ = 0. Correct. Odd part in b of κ = 0: a(X_u − 2cΓ_u)b^T = 0, X_u = 2cΓ_u, and with
Z = Y + cI this is Γ̇_u = −YΓ_u − Γ_uY^T. Correct.

**Proposition 3, ε > 0.** With e = ΔC_iS^{-1}: c(a+τe) = c(a) + τℓ(a,e) + τ²c(e).
τ³: c(e)eS = 0, so c(e) = 0. τ²: −κeS = −c(e)aS − ℓ(a,e)eS, so κ = ℓ(a,e). Correct.
ℓ(a,(b−a)C_iS^{-1}) has degree 2. The part of degree 4 of (2) is
−(c(a)+c(b))aΓ_ub^T + 2c(a)aΓ_ta^T with degrees (3,1), (1,3), (4,0) in (a,b); the (3,1) part is
−c(a)aΓ_ub^T = 0, and Γ_u ≠ 0 (K(t,u) ≠ 0, W_Q and W_K of rank d_h), so c = 0. Then κ = 0, X_u = 0,
and τ¹ gives ΔD_i = 0. Correct.

**"The attention weights do not move."** κ = 0 was derived in each case as an identity in a and b,
for every u ≠ t that t sees. So in row t all scores move like the score of (t,t), and the derivative
of the softmax is 0 for every π. Then ẇ = Σ_i π^i n(ZC_i + Ċ_i) − c·out = out Z' − c·out ∈ Rad(out)
(c = 0 unless ε = 0). Correct.

**Proposition 4.** The conditions are AKW_K^T + W_QKB^T = 0 for K = R, R². A = W_QG with
G = −RB^T(W_K^T)^+R^{-1}; B^T = −R^{-1}GRW_K^T; then W_Q(GR² − RGR)W_K^T = 0, so GR = RG. G ↦ (A,B)
is injective: dimension c. Values and outputs d_h². Count g + Σ_i(c + d_h²). Correct.

**Section 4, last sentences (new).** With the pairs (t,t) and (t,t−1) only, a direction must satisfy:
W_Q(G − R^{-1}GR)W_K^T is antisymmetric (the score of (t,t) is a quadratic form and sees only the
symmetric part of Γ(t,t)). For d_h = d that leaves d(d−3)/2 more directions per head, 2 for d = 4.
The note's example (three tokens, each sees itself and the token before it, one head, d_h = d = 4,
rank 2 below the count) is right: measured 6 of 6 networks, in the three cases (`band_check.py`).

**Section 5.** The derivative of the block in n written with π is
u ↦ Σ_i weightDot(π^i, λ(…))nC_i + π^i u C_i, of degree 1 in λ; at π = I it is u ↦ uS. Freedom of
the weights makes every coefficient of the determinant 0 if it vanishes for all large λ and all n.
Correct. For ε = 0 see finding 2.

### Task 1b. The linear systems of Sections 3–4 by script (`flat_system_check.py`, output `flat_system_output.txt`)

Unknowns Z, Z' and the directions of W_Q, W_K, W_V, W_O; equations at random n and random free π.
**138 of 138** systems inside the conditions of the theorem have the claimed dimension
(T = 3 causal and unmasked, T = 4 causal, and T = 2 for K = 1; rotary and K = 1; d = 2, 3, 4; one
and two heads; three cases); smallest ratio of the singular values at the claimed rank 1.0e11. For
ε = 0 my system leaves Z' free and then has one more solution (Z' = I, since out·I ∈ Rad(out)); with
Z' = S^{-1}(ZS+Ṡ), as the note defines it, the count is the note's. Outside the conditions, 36
systems with rotary embeddings on two tokens: causal mask: +2 for one head of width 4 = d, +4 for
two such heads, +0 for d_h = 2; no mask: +0 everywhere.

---

## Task 2. The Lean definitions — verdict: they mean what the note says; the network is the practitioner's

- `kernelProd K WQ WK t s = (√d_h)^{-1} • (WQ * K t s * WKᵀ)`: Γ(t,s) of equation (1).
- `pairScores Γ b n` = n_tΓ(t,s)n_s^T + b(t,s). `posScores_eq_pairScores` ties it to the block.
- `pairScoreDot`: ñ_tΓn_s^T + n_tΓñ_s^T + n_tΓ̇n_s^T; no bias. This is the derivative of the scores.
- `pairHeadsDot`: Σ_i (weightDot(π_i, pairScoreDot_i)·n·C_i + π_i·ñ·C_i + π_i·n·Ċ_i), with
  `weightDot P Q t s = P_ts(Q_ts − Σ_r P_tr Q_tr)`, the derivative of a softmax. This is ẇ(n,π).
- `dotAttentionPos`: `pairHeadsDot` with Γ = kernelProd K (λQ) Km, Γ̇ = kernelProd K Q̇ Km +
  kernelProd K (λQ) K̇m, Ċ = V̇·O + V·Ȯ, weights `offWeights` (free entries off the diagonal, row
  sums 1, zero where the mask forbids). Correct product rule.
- `IsAttentionPosBlock`: the map of block k is Σ_s softmax_{s seen}((√d_h)^{-1} Σ_{j,j'} q_{t'j}
  K(t',s')_{jj'} k_{s'j'} + b_i(t',s'))_{ts} · v_s, up to renaming columns. Correct.
- `KernelAt sees K R t s₁ s₂`: s₁, s₂ ≠ t, t sees both, det R a unit, K(t,s₁) = R, K(t,s₂) = R·R,
  K(t',s') ≠ 0 for t' ≠ s' (when d_h > 0): the note's conditions. **Plus** `comm`: a matrix that
  commutes with R commutes with K(t',s') whenever t' sees s'. The note does not need it for the
  lower bound; Lean needs it for the upper bound, so the equality is stated only with it.
- `rotKernel R pos t s = R^{pos t} * (R^{pos s})ᵀ`; in `posScores` the score is
  c·q_t·(K(t,s) k_s) = ⟨q_t R^{pos t}, k_s R^{pos s}⟩/√d_h: query and key each rotated by its own
  position. `rotKernel_eq_pow`: for orthogonal R it is R^{pos t − pos s}.
- `rotaryPow ϑ k`: block diagonal on `pl × Fin 2`, block [[cos kϑ_c, −sin kϑ_c],[sin kϑ_c, cos kϑ_c]]:
  the pairs of adjacent coordinates of RoPE.
- `standardAngle m j = 10000^(−2j/(2m))`, j = 0..m−1: the angles of Su et al. with d_h = 2m.
- `commutant R` = {Γ : ΓR = RΓ} as a subspace; `finrank_commutant_rotaryPow_standard`: 2m.
- `Arch.attentionRotaryMlp sees σ χ H m hid pos b` = `Arch.attentionPosMlp` with
  d_h = `Fin (m ℓ) × Fin 2` and K_ℓ = rotKernel (rotaryPow (standardAngle (m ℓ)) 1) pos.
  Network (`hidden`, `eval`): h_0 = xE, h_ℓ = h_{ℓ−1}M_ℓ + f_ℓ(χ(h_{ℓ−1})W_read)W_write,
  y = χ(h_L)D; M = 0 skipless, M = 1 identity skips; χ = id or `rmsNorm ε`
  (v/√(|v|²/d + ε), no gain). Softmax (`attnWeights`): exp over the tokens that t sees, 0 elsewhere.
  Values are not rotated. MLP: σ(nW_r)W_w; gated: σ(nW_g)⊙(nW_v) then the write; `gelu z = zΦ(z)`,
  `silu z = z/(1+e^{−z})`.

So: queries and keys rotated by position times the standard angles, scores divided by √d_h, plus an
optional fixed bias, softmax over the visible tokens, pre-norm before every read and before the
readout. This is the transformer with rotary embeddings of practice, with these (stated)
restrictions: no bias vectors, no gain in RMSNorm, one mask for all blocks, inputs are real matrices
x ∈ ℝ^{T×d_in} embedded by xE (not one-hot tokens), each block is either attention or MLP.
My own numpy/torch network (Task 4) was written from the practitioner's description, not from the
Lean text, and has the ranks of the Lean theorems.

---

## Task 3. The final theorems — verdict: correct counts, no hidden or vacuous hypothesis, standard axioms

**Statements** (`Theorem.lean`, `Rotary.lean`, `Bias.lean`; all of the form
`∀ᵐ θ ∂μ, funDim A 0 θ + count = finrank ℝ (Params A dIn dOut)`):
- count = (L+1)·g + Σ_ℓ |H_ℓ|·(c_ℓ + d_h²) [+ Σ_ℓ |hid_ℓ| for SwiGLU/GeGLU], with
  g = d², d(d−1)/2, d(d−1)/2+1 for χ = id, rmsNorm ε (ε > 0), rmsNorm 0. In `Rotary.lean`
  c + d_h² = 2m + (2m)²; in `Bias.lean` the sum is 2·Σ|H|·d_h². These are the note's numbers.
  (Natural-number division d(d−1)/2 is exact.)
- Gain: `funDim A 1 θ = funDim A 0 θ + L·d²` and `+ L·(d(d−1)/2)` for ε > 0. As in the note; none
  for ε = 0, as the index says.
- `funDim` = `sSup {r | ∃ n X, r = jacobianRank A S X θ}`, `jacobianRank` = rank of the derivative in
  θ of the outputs on the batch X: the largest rank over all finite batches (the set is bounded by
  the number of parameters, so the supremum is a maximum).
- Hypotheses: μ an additive Haar measure on the parameters (Borel σ-algebra, instance in
  `Generic/Params.lean`); d ≥ 2; d ≤ d_in, d ≤ d_out; `AttentionOrMlp` (every block: attention with
  d_h ≤ d ≤ H·d_h and no hidden units, or MLP with ≥ d hidden units and no heads); σ = tanh ∨ gelu,
  resp. silu ∨ gelu; every token sees itself; rotary: `pos t = pos s₁ + 1`, `pos t = pos s₂ + 2`,
  t sees s₁ and s₂ (any positions `pos : T → ℕ`, any mask, any bias b); bias: t₁ ≠ t₂, t₂ sees t₁.
  These are the conditions of the note. The gain theorems ask in addition 0 < m_ℓ (0 < d_h) in every
  block, also MLP blocks, where it has no role (now said in the doc-comments and the index).
- For ε = 0 Lean's `rmsNorm 0` maps a zero row to 0; the theorems `exists_ae_exists_batch_…` give the
  same rank on batches near an input with equal rows on which no hidden state has a zero row.

**Not vacuous.** Two concrete networks compile against the theorems with every hypothesis
discharged (`VerifInstance.lean`, `VerifInstance2.lean`, no error, no warning):
T = Fin 3, causal mask, d = 2, one rotary head of width 2, no normalization:
`funDim + 14 = finrank` (P = 24, fd = 10; my numerical rank for this architecture is 10); and
two blocks (rotary attention, SwiGLU with 2 hidden units), ε = 0, no mask, any bias:
`funDim + 14 = finrank`. A Haar measure on the parameters exists (`Measure.addHaar`, by instance).

**Axioms.** `#print axioms` of the 40 theorems of the three files (12 + 2 `keepsEqualRows` in
`Theorem.lean`, 13 in `Rotary.lean`, 13 in `Bias.lean`), run on the library after the 07:57 edit and
its rebuild: all 40 depend on `[propext, Classical.choice, Quot.sound]` only
(`VerifAxioms.lean`, `axioms_output.txt`). No `sorry`, `native_decide`, `axiom`, `unsafe` in the
folder (grep). The coordinator's `build2.log` ends in "Build completed successfully (9092 jobs)"
with no "declaration uses sorry". Before the edit I had also compiled `Theorem.lean`,
`Rotary.lean`, `Bias.lean` from source with `lake env lean` (no message); after the edit they
differ in doc-comments only (git diff).

---

## Task 4. Numerical check — verdict: 117 of 117 networks have the predicted rank; violation measured

Scripts: `rank_check.py` (torch, double precision, autograd Jacobian in all weights at random
inputs), `rank_check_mp.py` (the same network in mpmath, 110 digits, independent forward pass),
`violation_check.py`, `violation_probe.py`, `band_check.py`. All run with `python3 -I`.
Weights N(0,1)·s/√fan-in with s = 1.3 without normalization and 1.0 with it.

**Main run** (`rank_check_output.txt`, every line prints s_r, s_{r+1} and their ratio at the
predicted rank r, and where the largest gap of the whole spectrum is):

| family | networks | predicted rank |
|---|---|---|
| rotary embeddings, no bias | 81 | 81 |
| rotary embeddings + random bias | 18 | 18 |
| random bias alone (2d_h² per head) | 18 | 18 |

Coverage: T = 3 (59) and 4 (58); causal (59) and no mask (58); d = 2 (40), 3 (20), 4 (57); one head
(41) and two (76); d_h = 2 (79) and 4 (38, two angles); no normalization, ε = 0.1, ε = 0 (39 each);
1 block (17), 2 (85), 3 (15); tanh, GELU, SwiGLU, GeGLU blocks in 22 networks each; up to 288
parameters. In all 117 the largest gap of the spectrum is at the predicted rank;
s_r/s_{r+1} is between 4.3e6 and 2.6e14 (median 2.3e11), s_{r+1} ≤ 4.0e-16, s_r ≥ 5.8e-10
(relative to the largest singular value).

**mpmath, 110 digits** (`rank_check_mp_output.txt`; the two Jacobians agree to ≤ 8.5e-14 entrywise):
- the weakest network of the main run (rot034, T = 4, causal, d = 4, ε = 0.1, A+A+GELU, r = 128):
  s_128 = 5.8e-10, s_129 = 2.5e-56. Rank 128, as predicted.
- a network where double precision is **not** enough (T = 3, causal, d = 4, one head of width 4,
  ε = 0, A+A, seed 9100, r = 99): double gives s_98, s_99, s_100 = 1.0e-13, 6.9e-14, 1.3e-16
  (ratio 530); mpmath gives s_99 = 6.9e-14, s_100 = 3.5e-56. Rank 99, as predicted.

**The condition violated** (rotary embeddings on two tokens, formula of Theorem 1 (i) as "pred";
`violation_output.txt`, 96 networks with 4× the inputs; mpmath for five of them):

| two tokens | rank − pred |
|---|---|
| causal mask, one head of width d = 4 (no norm., ε = 0.1, ε = 0; A, A+tanh) | **−2** (12 of 12) |
| causal mask, one head of width 4, two attention blocks | **−4** (6 of 6) |
| causal mask, two heads of width d = 4 | **−4** (6 of 6) |
| causal mask, d_h = 2 (d = 2, 3, 4; one or two heads) | 0 (24 of 24) |
| no mask, all widths | 0 (48 of 48) |

mpmath: causal, d = d_h = 4, one head: rank 42 = 44 − 2 (no normalization; s_42 = 5.6e-10,
s_43 = 3.9e-56), 62 = 64 − 2 (ε = 0.1), 60 = 62 − 2 (ε = 0), 98 = 102 − 4 (A+A, ε = 0.1);
no mask: 44 = 44. So on two tokens with a causal mask and one head of width d_model = 4 the
functional dimension is 2 below the formula; for d_model = 2 it equals the formula. The reason is
the one of Task 1 (Section 4): d(d−3)/2 more directions per head when d_h = d. Without a mask two
tokens give the kernels R and R^{-1}, which force GR² = R²G, and the count holds.
The note's own example (three tokens, band mask, one head of width 4): −2 in 6 of 6, also for four
tokens; −4 for two heads of width 4; 0 for d_h = 2 (`band_output.txt`).

**A caution from my own first run** (`violation_output_first_run_too_few_inputs.txt`): on two tokens,
with only as many inputs as rows ≈ 2P and a tolerance of 1e-11, I first read ranks 10 to 31 too
low. Both were my errors (rank not yet saturated; real singular values of 1e-12 cut). The numbers
above use 4× the inputs and the rounding floor, and mpmath where s_r < 1e-12. The main run is not
affected: a rank equal to the proven upper bound cannot come from too few inputs.

---

## Task 5. Overclaims — verdict: none in the theorem or the index; one sentence of the introduction

See findings 1–3.

---

## Findings, most serious first

No finding affects a statement, a proof step or a Lean theorem. All are wording.

1. **Note, introduction: "This note removes the two conditions."** For rotary embeddings it trades
   the condition for another one (some token attends to the two tokens before it). Where that fails
   the formula can be false: two tokens with a causal mask and a head of width d = 4 have rank 2
   below it per head (measured, mpmath). Theorem 1 states the condition and Section 4 now says it
   cannot be dropped; the introduction should say it too ("for rotary embeddings on at least three
   tokens …").
2. **Note, Section 5, new sentence for ε = 0: "its kernel is Rad(h) somewhere."** The induction
   needs slightly more: no direction outside Rad(h) is mapped into Rad(out) (the kernel of the
   network after the block). The same argument gives it (a minor of the derivative followed by the
   projection off the rows of out; at π = I, ũS ∈ ℝ·nS forces ũ = 0), and the earlier note says it
   this way. One clause to add.
3. **Index (`STATEMENTS.md`): `KernelAt` is more than the note's conditions.** It also asks that
   every matrix commuting with R commutes with K(t',s') at all pairs that see each other (field
   `comm`, used for the upper bound). The row "Theorem 1 for any kernel with `KernelAt`" is
   correct as written, but a reader of the note's sentence "for every kernel K with K(t,s) ≠ 0 …"
   may take the equality to hold for those kernels; only the lower bound does. Half a sentence.
4. **Note, Theorem 1 (i):** d_h even and "the standard angles" are in Section 1 only; the count
   d_h² + d_h is for angles with d_h different eigenvalues. Not wrong, implicit.
5. **Note, Checks, third item:** "solution space of dimension g + d² + Σ(c + d_h²), where d² counts
   the choices of Z'": true with Z' = S^{-1}(ZS+Ṡ). If Z' is an unknown of its own and the condition
   for ε = 0 is "∈ Rad(out)", the dimension is one more (Z' = I). My 138 systems agree with the
   note after this is accounted for.
6. **For information, not a defect:** the condition of (i) can be weakened. Proposition 4 works
   with the two kernels at two different tokens, and with R and R^{-1}; on two tokens without a mask
   the formula holds in 48 of 48 networks. The note and Lean do not claim it.
