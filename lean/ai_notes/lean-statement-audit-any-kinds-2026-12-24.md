# Theorem 4.3 and Lemma B.1 for networks of all kinds of block, compared with the paper (24 December 2026)

The paper is the dimension paper. The files: `PositionDepth/AnyKinds.lean`, `AnyKindsUpper.lean`, `AnyKindsAction.lean`,
`AnyKindsFree.lean`. The reader did not write them, and did not judge the proofs. The corrections of section D are in
the files now, except those that the reader calls cosmetic or optional.

## Verdicts

1. **Kinds, widths, fixed maps, `sym`: agree.** All eight kinds have the reads, writes and fixed maps of
   Section 2, and `sym` is the paper's `s` for each kind; for attention with `R = 1` it is
   `H (d_h² + d_h²) = 2 H d_h²` (`finrank_commutant_one`).
2. **The three statements say Theorem 4.3 and the sentence for `ε = 0`, with weaker hypotheses than the
   paper's Scope, and they are true.** The statement for `ε = 0` with ReLU, ReLU² and ReGLU blocks says
   more than the paper; it is true as stated with Lean's convention (reason below, and the proof
   compiles with the standard axioms). The reader found no counterexample in the degenerate cases.
3. **`Inside`, `read`, `write` list exactly the symmetries of Appendix B, with the right signs and
   exponents; `Allowed` and `Commutes` are right.** That the maps form an action of the group is not
   stated anywhere; it holds as a right action (`act (a * b) = act b ∘ act a`), and the theorems use
   only the element `1`.
4. **`ae_act_eq_self` and `ae_act_eq_self_rmsNorm_zero` contain Lemma B.1 and say more (only the
   identity fixes `θ`, in a larger group). `Params.act` is the action of Proposition 3.2 with the
   symmetries of Appendix B. `eval_act` is right in the three cases,** which enter through its
   hypothesis `hχ`; the three cases are not stated as corollaries.
5. **Nothing of Theorem 4.3 or of Lemma B.1 is left uncovered.** What remains are differences of form
   (listed in the index).
6. **No sentence is false about the Lean statement; one quotation is cut so that it hides a difference
   of scope, one attributes words to the wrong section, one sentence on `funDim` is imprecise, and a few
   are too strong or unclear.** List in section D.

## A. Details, most serious first

### A1. The header of `AnyKindsUpper.lean` cuts the paper's sentence for `ε = 0` (medium)

Header: `and "For ε = 0 the same bound holds, with G = CO(d_model)"`. The paper's sentence (line 276)
goes on: ", for the blocks of the main result (Appendix D.1)". Appendix D.1 also counts `s` over
attention heads and gated blocks only. `ae_funDim_add_le_ofAnyBlocks_rmsNorm_zero` is for all eight
kinds. So the Lean statement is an extension of the paper, and neither the header nor the docstring
("**Theorem 4.3 under pre-RMSNorm with `ε = 0`:** one more dimension for each hidden state") says so.

It is true. Reason:
* The maps preserve Lean's total function at every `θ` and every input: `rmsRow 0 (c v) = rmsRow 0 v`
  for `c > 0`, also at `v = 0` (both `0`), `rmsNorm_zero_mul_smul_orthogonal`; and the rescalings of
  ReLU, ReLU², ReGLU units keep the block map at every input, kinks included
  (`relu (λ z) = λ relu z` for `λ > 0`).
* For any batch `X`: if `evalBatch X` is differentiable at `θ`, the chain rule puts the velocity of
  every such curve through `θ` in the kernel of the Jacobian; if it is not, Mathlib's `fderiv` is `0`
  and the rank is `0`. So `rank ≤ P − dim(span of the velocities)` on every batch, with no hypothesis
  of differentiability.
* The velocities are independent where `E` and the writes have rank `d`, no rescaled read column is
  zero and `W_{Q,i}`, `W_{V,i}` have rank `d_h` (the argument of Lemma B.1); this needs `d ≥ 1`,
  `d_in ≥ d` and `Wide`, and nothing of the tokens or of `d_out`.

The bound is not sharp with such blocks: a positively homogeneous block makes all of `GL(d)` a symmetry
at the hidden state that it reads (`Dimension/UpperBoundHomogeneousRMSNormZero.lean`;
`ae_funDim_add_lt_skipless_relu_rmsNorm_zero` for networks of ReLU blocks, `d ≥ 2`, `L ≥ 1`). This is
probably why the paper limits its sentence. It should be said.

Degenerate cases checked by hand, all consistent with the three bounds (`C` = the number subtracted):
* no tokens, or `d_out = 0`: `funDim = 0`, and `C ≤ P` because `d_in ≥ d`, every write has at least `d`
  rows, and `sym ≤ d · (number of read columns)` for each kind when `d ≥ 1`;
* `L = 0`, `d = 1`, `ε = 0`: `F = sign(xE) D`, `funDim = d_out` (or `0`), `C = 1 ≤ d_in`;
* `d = 1`, `L = 1`, one ReLU unit, `d_in = d_out = 1`: without normalization `P = 4`, `C = 3`,
  `funDim = 1`; with `ε = 0`, `P = 4`, `C = 3`, `funDim = 1`; with `d_out = 2`, `P = 5`, `funDim = 2`;
* `d = 1`, one attention head of width 1 on two tokens, `d_in = d_out = 1`: without normalization
  `P = 6`, `C = 4`, and the function depends on `(E² q k, E v o D)`; with `ε = 0`, `funDim = 1 ≤ 2`;
* `d = 0` is excluded by `hd`, and it has to be (`P = 0`, `sym > 0`); `H` or `d_h` empty is excluded by
  `Wide` with `d ≥ 1`;
* `ε < 0` in `_rmsNorm`: `rmsRow` is `0` where the square root is `0`, orthogonal matrices still
  commute with it.

### A2. The sentence on `funDim` at a kink is imprecise (medium to low)

Header of `AnyKindsUpper.lean`: "where a ReLU unit sits at its kink the derivative counts as `0`".
What Lean does: `jacobianRank` is the rank of `fderiv` of the outputs on the whole batch; if the batch
map is not differentiable at `θ`, the whole Jacobian is `0`, not only the rows of the input at a kink.
And a unit at its kink does not always break differentiability (ReLU² is differentiable everywhere; the
input `x = 0`). What matters for a reader, and is not said: `funDim` is at least the paper's functional
dimension (Appendix C: the inputs at which no hidden unit sits at its kink; for `ε = 0`: at which no row
of a hidden state vanishes), because the outputs on such a batch are differentiable at `θ`. So the
Lean bound gives the paper's.

### A3. `AnyKindsAction.lean` attributes a quotation to the wrong place (low)

Header: `Paper (dimension paper), Appendix B: the changes of basis at the hidden states and "the
symmetries inside the blocks, which change the read and the write of one block and leave the map of
that block unchanged"`. These words are in Section 4 (line 269, before Theorem 4.3). Appendix B has "The
continuous symmetries inside a block are the following". That the changes of basis preserve the
function is Proposition 3.2, which the header does not name.

### A4. `Inside` is called "the group of the symmetries", and its maps "its action" (low)

* For an attention block with a kernel, `Inside` holds all `K_i ∈ GL(d_h)`; the symmetries are the
  elements with `Allowed`. For `R = 1` the two agree. The header says this in its next sentence, the
  docstring of `AnyBlockSpec.Inside` does not.
* No theorem says `read 1 = id`, `read (g * g') = …` (there is a private `one_write_akf` in
  `AnyKindsFree.lean`). By the definitions: `(g * g').read = g'.read ∘ g.read`,
  `(g * g').write = g'.write ∘ g.write`, and
  `θ.act (G * G') (K * K') (g * g') = (θ.act G K g).act G' K' g'`, since `read` acts on columns and
  `K⁻¹` on the left, `write` on rows and `G` on the right. So it is a right action of the product
  group; with Mathlib's `MulAction` it would be an action of the opposite group. Nothing false is
  claimed, because nothing is claimed. The theorems use only `1` (`G = 1 ∧ g = 1`), whose meaning is
  right for each factor: `1` in `GL`, in `ℝˣ`, in `{c // 0 < c}` (multiplication of reals), `()` in
  `Unit`.

### A5. "only the `K` that commute with `R` preserve the scores" is too strong (low)

Header of `AnyKinds.lean`. Lean proves one direction (`f_mul_write`: `Allowed` and `Commutes` give the
same block). The converse is false in Lean's setting, where the kernel `K(t, s)` and the matrix `R` are
separate data tied only by `Commutes`: with `K = 1` and `R ≠ 1` every `K_i` preserves the scores.

A consequence worth a line: `sym` is computed from `R` alone. A user who gives `K = 1` and some
`R ≠ 1` gets a true bound that is weaker than the paper's. The bound can never count too much: `sym` is
largest for scalar `R`, and then `Commutes` forces `K(t, s)` scalar at the allowed pairs.

### A6. Hypotheses that differ from neighbours (low, not errors)

* The three residual statements ask `Wide`. Their proofs use only `E` of rank `d` and the good reads
  (`d ≥ 1`, `d_h ≤ d`); "at least `d` hidden units" and `H d_h ≥ d` are not needed with identity skips.
* `ae_funDim_add_le_ofPosBlocks_rmsNorm_zero` (`MixedUpper.lean`) asks `2 ≤ d`, the new
  `ae_funDim_add_le_ofAnyBlocks_rmsNorm_zero` asks `1 ≤ d`. The new one is the more general (for
  `d = 1`, `CO(1) = GL(1)`, of dimension `1 = d(d−1)/2 + 1`).

## B. Question by question

### 1. Kinds, widths, fixed maps, `sym`

| Kind | Paper, Section 2 | Lean | Agrees |
|---|---|---|---|
| `tanh`, GELU | read `d × d_hid`, write `d_hid × d`, `σ` on every unit of every token | `r = w = hid`, `Real.tanh`, `gelu z = z Φ(z)` | yes |
| ReLU, ReLU² | the same, `max(z,0)`, `max(z,0)²` | `relu`, `reluSq` | yes |
| SwiGLU, GeGLU, ReGLU | read `[W_g ∣ W_v]`, `σ(z_i) w_i`, `σ` = SiLU, GELU, ReLU | `r = hid ⊕ hid` (`inl` gate, `inr` value), `silu z = z/(1+e^{−z})`, `gelu`, `relu` | yes |
| attention | read `[W_Q ∣ W_K ∣ W_V]`, write `W_O`, `H` heads of width `d_h` | `r = H × (d_h ⊕ (d_h ⊕ d_h))`, `w = H × d_h`; score `(1/√d_h) n_t W_Q K(t,s) W_K^⊤ n_s^⊤ + b`, softmax over the allowed tokens, then `∑_s π_ts n_s W_V` | yes; with `K = 1`, `b = 0` it is the block of Section 2, in general that of (D.1) |

Columns are grouped by head in Lean and by matrix in the paper: a renumbering. `Wide` is the condition
of Lemma B.1 and Theorem D.1 (`d_h ≤ d ≤ H d_h`; hidden units `≥ d`), which contains the Scope
(`H d_h = d`). Table 1: "analytic" = `PosBlockSpec`, "any" = `AnyBlockSpec`.

`sym` against line 482 of the paper ("`s = d_hidden` for ReLU, ReLU², SwiGLU and GeGLU, `s = 2 d_hidden`
for ReGLU, `s = 2 H d_h²` for attention, and `s = 0` for `tanh` and GELU"): `relu`, `reluSq`, `swiglu`,
`geglu` give `card hid`; `reglu` `2 * card hid`; `tanh`, `gelu` `0`; attention
`H * (finrank (commutant R) + d_h²)`, which is `2 H d_h²` for `R = 1` and `H (d_h + d_h²)` for rotary
embeddings (Appendix D.1, `r_R`).

### 2. The upper bounds

Scope against Theorem 4.3 and Section 2: Lean has `d ≥ 1` (paper `d ≥ 2`), `d_in ≥ d`, `Wide`, any
mask, any number of tokens, any `d_out`, `ε` any real number, and `Commutes`, which is true for the
paper's attention. "At generic parameters" is `∀ᵐ θ ∂μ` for every additive Haar measure. `P` is
`finrank` of the parameters; `dim G` is `d²`, `d(d−1)/2`, `d(d−1)/2 + 1` (exact in `ℕ`). The stream is
`0`, the network without skips. So the first two statements contain Theorem 4.3 for every network of
its scope, and the third contains the sentence for `ε = 0` and more (A1).

### 3. The symmetries

Checked entry by entry against lines 475 to 480:
* ReLU: read `λ_i c_i`, write `a_i / λ_i`, `λ_i > 0`. ReLU²: write `a_i / λ_i²`.
* SwiGLU, GeGLU: value `e_i / λ_i`, write `λ_i a_i`, `λ_i ∈ ℝˣ`; the gate is not touched.
* ReGLU: `g = (μ, λ)`, gate `λ_i c_i` (`λ_i > 0`), value `e_i / μ_i` (`μ_i ≠ 0`), write `μ_i a_i / λ_i`.
* attention: `∑_{k'} W_Q[a,k'] K[k',k]` is `W_Q K`; `∑_{k'} W_K[a,k'] K⁻¹[k,k']` is `W_K K^{-⊤}`;
  `W_V K'`; `∑_{k'} K'⁻¹[k,k'] W_O[k',a]` is `K'^{-1} W_O`.
* `tanh`, GELU: `Unit`.

`Allowed`: `K_i R = R K_i` for every head, nothing on `K'_i`, as Appendix D.1 says ("the change of basis
between the queries and the keys of a head has to commute with `𝓡`"). `Commutes`: every matrix that
commutes with `R` commutes with `K(t, s)` at the allowed pairs; true for `K(t,s) = 𝓡^{t−s}`
(`kernelAt_zpow`), and with it `W_Q K · K(t,s) · K⁻¹ W_K^⊤ = W_Q K(t,s) W_K^⊤`.

### 4. Lemma B.1, `Params.act`, `eval_act`

`Params.act θ G K g`: `E G_0`, read `K_{ℓ−1}⁻¹ (g_ℓ · W_read)`, write `(g_ℓ · W_write) G_ℓ`,
`K_L⁻¹ D` (`castSucc` for the state a block reads, `succ` for the one it writes): Proposition 3.2 with
the symmetries of Appendix B, and `K = Q` for its last sentence on `ε = 0`.

`ae_act_eq_self`: for almost every `θ`, any `G_ℓ ∈ GL(d)` and any `g` with `θ.act G G g = θ` are `1`.
The paper's "act locally freely" is "no continuous family of them, other than the identity, fixes
`θ`"; a trivial stabilizer gives it. It is stronger in three ways: all elements, not only those near
the identity; all of `GL(d)` also under pre-RMSNorm; all `K_i`, also those without `Allowed`. No
hypothesis beyond the lemma's (`d ≥ 1` is `Nonempty d`). `ae_act_eq_self_rmsNorm_zero` is the same for
`G_ℓ = c_ℓ Q_ℓ` on the writes and `Q_ℓ⁻¹` on the reads; this case is not in Lemma B.1 but in Appendix
D.1 ("By the argument of Lemma B.1").

`eval_act` in the three cases: (n) `K = G`, `hχ` is `rfl`; (+) `K = G` orthogonal, `hχ` is
`rmsNorm_mul_orthogonal ε`; (0) `G_ℓ = c_ℓ • Q_ℓ`, `K_ℓ = Q_ℓ`, `hχ` is
`rmsNorm_zero_mul_smul_orthogonal`. Each gives the paper's statement. It is stated for the network
without skips only.

One point of form: the independence of the directions, which is what the proof of Theorem 4.3 takes
from Lemma B.1, is not derived from `ae_act_eq_self`; it is proved again inside `AnyKindsUpper.lean`
(private helpers). The older note in `STATEMENTS.md` ("its equivalence with this form is not stated")
still applies.

## C. Nothing left uncovered (question 5)

Theorem 4.3: every network of its scope is an `Arch.ofAnyBlocks id κ` or
`Arch.ofAnyBlocks (rmsNorm ε) κ` with `K = 1`, `b = 0`, `R = 1`, and the hypotheses of the Lean
statements follow from the Scope. Lemma B.1: every network of the lemma is covered by
`ae_act_eq_self`. So both corners are closed, and the sentence of `README.md` and the row of
`STATEMENTS.md` are out of date.

## D. Sentences to correct (question 6)

`AnyKindsUpper.lean`
1. Header, the quotation for `ε = 0` (A1). Proposed: `and, after the theorem, "For ε = 0 the same
   bound holds, with G = CO(d_model), for the blocks of the main result". Here the three bounds are
   for networks of attention, tanh, GELU, SwiGLU, GeGLU, ReLU, ReLU² and ReGLU blocks in any order
   (…). For ε = 0 this is more than the paper states: with ReLU, ReLU² or ReGLU blocks the bound
   holds and is not attained (Dimension/UpperBoundHomogeneousRMSNormZero.lean).`
2. Header, "where a ReLU unit sits at its kink the derivative counts as `0`, as in the statements on
   networks of ReLU blocks only" (A2). Proposed: `The functional dimension is funDim, the largest
   rank over all finite batches. A batch on which the outputs are not differentiable in θ has the
   derivative 0 of Mathlib, so rank 0; for ε = 0 a zero row is normalized to 0. So funDim is at
   least the paper's functional dimension, which takes the inputs at which no hidden unit sits at
   its kink and, for ε = 0, no row of a hidden state vanishes, and the bounds hold for it.`
3. Header: the hypotheses are not named. Add: `Lean asks d_in ≥ d ≥ 1 and the widths of Lemma B.1
   (Wide), nothing of d_out or of the tokens; Commutes is true without a position kernel.`
4. Docstring "**Theorem 4.3 under pre-RMSNorm with `ε = 0`:** one more dimension for each hidden
   state." Proposed: `**The sentence after Theorem 4.3, for ε = 0,** with G = CO(d): one more
   dimension for each hidden state. The paper states it for the analytic kinds; here for all eight.`
5. Docstring "**Theorem 4.3 under pre-RMSNorm,** for any real `ε`." Add: `For ε = 0 this counts
   O(d) only; the next statement counts CO(d).`
6. The three "**With identity skips,**" docstrings: add `(skips paper, Theorem 4.2)`, and, if wanted,
   that `Wide` is more than the proof uses (A6).

`AnyKindsAction.lean`
7. Header, attribution (A3). Proposed: `Paper (dimension paper), Proposition 3.2 (the changes of
   basis preserve the function) and Section 4: "the symmetries inside the blocks, which change the
   read and the write of one block and leave the map of that block unchanged"; Appendix B lists them.`
8. Docstring of `eval_act`: "`K = G` for `χ = id`, and for RMSNorm with orthogonal matrices" leaves
   out the third case. Proposed: `K = G for χ = id (rfl); K = G orthogonal for RMSNorm with any ε
   (rmsNorm_mul_orthogonal); G_ℓ = c_ℓ K_ℓ with c_ℓ > 0 and K_ℓ orthogonal for ε = 0
   (rmsNorm_zero_mul_smul_orthogonal). Stated for the network without skips.`
9. Docstring of `f_mul_write`: add `for an attention block with a position kernel under Commutes,
   for a g with Allowed`.

`AnyKinds.lean`
10. Header, "`AnyBlockSpec.Inside` is this group for one block, with its action on the read … and on
    the write" (A4). Proposed: `AnyBlockSpec.Inside is this group for one block, with the maps
    Inside.read and Inside.write of the read and of the write (they compose as a right action,
    (g * g').read = g'.read ∘ g.read; this is not stated as a theorem, the statements use only 1).`
11. Header, "With a position kernel only the `K` that commute with the matrix `R` of the kernel
    preserve the scores" (A5). Proposed: `With a position kernel, Inside holds every K_i ∈ GL(d_h),
    and those that commute with the matrix R of the kernel preserve the scores (Inside.Allowed,
    under AnyBlockSpec.Commutes); without a kernel R = 1, and this is no condition.`
12. Docstring of `AnyBlockSpec.Commutes`: "The matrices that commute with the matrix `R` of the
    position kernel preserve the scores." reads as a fact, and it is a condition. Proposed: `The
    condition on the position kernel of an attention block: every matrix that commutes with R
    commutes with the kernel K(t, s) at every pair of tokens that the mask allows, so that it
    preserves the scores. No condition on an MLP block; true for an attention block with K = 1.`
13. Docstring of `AnyBlockSpec.Inside`: "for ReGLU the numbers `λ_i ≠ 0` of the values and those
    `λ_i > 0` of the gates" uses `λ` twice, while `read` and `write` use `μ_i` for the values.
    Proposed: `for ReGLU the pairs of the numbers μ_i ≠ 0 of the values and λ_i > 0 of the gates`.
    Add for attention: `the symmetries are the elements with Allowed`.
14. Docstring of `sym`: `r_R` is not explained. Add `(r_R the dimension of the space of the matrices
    that commute with R)`.
15. Docstring of `Params.act`: "Without normalization and under pre-RMSNorm with `ε > 0`, `K = G`".
    Add `(G_ℓ orthogonal under pre-RMSNorm)`. The definition itself takes any `G`, `K` in `GL(d)`.
16. In `Inside.read` the read matrix is named `R`, the name of the kernel matrix in the same file.
    A rename to `W` would avoid the clash (cosmetic).

`AnyKindsFree.lean`
17. Header: the statement for `ε = 0` is not mentioned. Add: `ae_act_eq_self_rmsNorm_zero is the
    case ε = 0 of Appendix D.1 ("By the argument of Lemma B.1"), with G_ℓ = c_ℓ Q_ℓ.`
18. Header, "The permutations and the sign flips, which are finite, are not in this group": unclear,
    since `GL(d)` contains permutation matrices and `ℝˣ` contains `−1`. Proposed: `The permutations
    of hidden units or heads and the sign flips of tanh hidden units, which the paper sets aside as
    finite, are not in this group.`
19. Header, "In Lean more": say what more. Proposed: `In Lean more: at almost every θ only the
    identity fixes θ, among all G_ℓ ∈ GL(d) (also under pre-RMSNorm) and all elements of Inside
    (also the K_i without Allowed).`
