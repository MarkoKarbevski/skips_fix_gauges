# Second reader report: 41 Lean statements against the rotary / ALiBi note (12 December 2026)

Status: FINISHED. All six files read: the four of the task (27 theorems) and the two added while reading
(`AttentionAlibi.lean`, `TransformerAlibi.lean`: the definition `alibiBias` and 14 theorems).

Summary (41 theorems, counted from the six tables below): SAME 21, MORE GENERAL 20, WEAKER 0,
DIFFERENT 0, VACUOUS 0, CANNOT TELL 0. By file: file 1: 2 SAME, 8 MORE GENERAL; file 2: 2 SAME,
8 MORE GENERAL; file 3: 2 MORE GENERAL; file 4: 3 SAME, 2 MORE GENERAL; file 5: 6 SAME; file 6: 8 SAME.
The definition `alibiBias` is the note's (SAME; not counted among the 41). No statement was found false.
One sentence of a header is too broad (finding 1); every quotation agrees with its source.

Read-only: no file under `skips_fix_gauges/` was changed, nothing was built, the statements were read
from fixed copies of the six files. Proofs were not judged.

Abbreviations (those of the first reader's report, plus [RANK] and [LI] here and [LI-G], [2T], [GEN],
[ALI] where they are first used).
- [3T]: tokens `t s₁ s₂` with `s₁ ≠ t`, `s₂ ≠ t`, `sees t t`, `sees t s₁`, `sees t s₂`, `K ℓ t s₁ = R ℓ`,
  `K ℓ t s₂ = R ℓ * R ℓ`, `IsUnit (R ℓ).det`. (`s₁ ≠ s₂` is not assumed; `s₁ = s₂` forces `R ℓ = 1`.)
- [hcomm]: every `Γ` with `Γ R ℓ = R ℓ Γ` commutes with `K ℓ t' s'` whenever `t'` sees `s'`.
- [STD]: tokens `Fin (n + 3)`, positions `Fin.val`, `K ℓ = rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val`,
  `sees 2 2`, `sees 2 1`, `sees 2 0`, `0 < m ℓ`, `2 * m ℓ ≤ d`, any bias `b`.
- [DIM]: `2 ≤ d`, `d ≤ d_in`, `d ≤ d_out`. [HEAD]: `d_h ≤ d` and `0 < d_h` in every block.
- [a.e.]: `∀ᵐ θ ∂μ`, `μ` any measure with `IsAddHaarMeasure` on the whole parameter space (Borel σ-algebra,
  `Dimension/Space.lean`), i.e. outside a Lebesgue null set: "generic" in the sense of Section 2 of the paper.
- [RANK]: `E` of rank `d`; in every head the query and the value matrix of rank `d_h`.
- [LI] (the conclusion, the same in all ten): for every neighbourhood `V` of `1` in `Matrix d d ℝ` and
  every neighbourhood `W` of `1` in `∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ` there is a neighbourhood `U` of `θ`
  in the parameter space such that every `θ' ∈ U` with `eval … 1 θ' x = eval … 1 θ x` for all
  `x : Matrix T dIn ℝ` has the form
  `θ' = (Params.sumOf (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos K b) θ.sumSnd).cob (fun _ => G) (fun _ => G)`
  with `G : GL d ℝ` in `V`, `Kq, Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ` both in `W`, and `Kq ℓ i * R ℓ = R ℓ * Kq ℓ i`.
  [LI-O]: the same with `G` also in `Matrix.orthogonalGroup d ℝ`.

## File 1. `LocalIdentifiabilityTransformerPos.lean` (attention blocks with a kernel, and MLP blocks)

Sentences: note, Theorem 2, "So the network is locally identifiable up to its symmetries (Corollary 4.9)",
for attention blocks with rotary embeddings "in any order with the MLP blocks allowed there"; paper,
Corollary 4.9 ("Every θ′ near θ with the same function is obtained from θ by symmetries inside the blocks
and by one matrix G ∈ 𝒢, all close to the identity. The matrix G is the same at all hidden states") and
Proposition 4.5 (the direction from the equality condition to local identifiability, "Every symmetry that
is needed is then close to the identity").

| # | Theorem | In plain mathematics | Verdict |
|---|---|---|---|
| 1 | `exists_cob_heads_of_eval_eq_residual_attentionPosMlp` | No normalization, `σ` analytic, any `R ℓ`, [hcomm], one `θ` with [RANK] and `fd(θ) + d² + ∑_ℓ H_ℓ (dim C(R ℓ) + d_h²) = P`: then [LI]. | MORE GENERAL (Proposition 4.5 at one parameter; any analytic activation, any kernel, `R` not assumed invertible) |
| 2 | `ae_exists_cob_heads_of_eval_eq_attentionPosMlp_residual` | No normalization, `σ` analytic with derivative `σ'` and `UnitsRigid σ σ' dIn dOut (Σ ℓ, hid ℓ)`, [DIM], [HEAD], [3T], [hcomm]: [a.e.] [LI]. | MORE GENERAL |
| 3 | `ae_exists_cob_heads_of_eval_eq_attentionPos_tanh_residual` | The same for `Real.tanh` blocks. | MORE GENERAL (general kernel) |
| 4 | `ae_exists_cob_heads_of_eval_eq_attentionPos_gelu_residual` | The same for `gelu` blocks (`z Φ(z)`). | MORE GENERAL (general kernel) |
| 5 | `exists_cob_heads_of_eval_eq_residual_attentionPosMlp_rmsNorm` | As 1 under pre-RMSNorm, `0 < ε`, with `d (d − 1) / 2` in the place of `d²`: then [LI-O]. | MORE GENERAL |
| 6 | `ae_exists_cob_heads_of_eval_eq_attentionPosMlp_residual_rmsNorm` | As 2 under pre-RMSNorm, `0 < ε`, `UnitsRigid σ σ' d d (Σ ℓ, hid ℓ)`: [a.e.] [LI-O]. | MORE GENERAL |
| 7 | `ae_exists_cob_heads_of_eval_eq_attentionPos_tanh_residual_rmsNorm` | The same for `Real.tanh`. | MORE GENERAL (general kernel) |
| 8 | `ae_exists_cob_heads_of_eval_eq_attentionPos_gelu_residual_rmsNorm` | The same for `gelu`. | MORE GENERAL (general kernel) |
| 9 | `ae_exists_cob_heads_of_eval_eq_attentionRotaryStandard_gelu_residual` | No normalization, GELU blocks, [DIM], [STD]: [a.e.] [LI] with `Kq ℓ i` commuting with `rotaryPow (standardAngle (m ℓ)) 1`. | SAME |
| 10 | `ae_exists_cob_heads_of_eval_eq_attentionRotaryStandard_gelu_residual_rmsNorm` | The same under pre-RMSNorm, `0 < ε`: [LI-O]. | SAME |

Checks for file 1.

(a) Vacuity. None found. [3T] with [hcomm] holds for rotary embeddings with an orthogonal `R`
(`rotKernel_eq_pow` for `m = 1, 2`, `commute_rotKernel`) and for the kernel `1` (`R ℓ = 1 = 1 * 1`, with
`s₁ = s₂` allowed, so two tokens are enough there). In theorems 1 and 5 the hypothesis on `fd` and [RANK]
hold together at almost every `θ` under [3T] (`ae_funDim_attentionPosMlp_residual` and its `rmsNorm` twin,
whose hypotheses are word for word those of theorems 2 and 6). The neighbourhood `U` contains `θ`; the
conclusion is an equation for `θ'`, not true for every `θ'`. With `V`, `W` the whole spaces the statement
still says that `θ'` is a symmetric image of `θ` with `Kq` in the commutant.

(b) The conclusion is that of Corollary 4.9 in the form of the twins
(`Residual/LocalIdentifiabilityTransformer.lean`: `θ' = (Params.sumOf ((θ.sumFst.headsQK K).headsVO K') θ.sumSnd).cob (fun _ => G) (fun _ => G)`),
with two additions: the attention part goes through `ofPos` / `toPos` (the same matrices), and the clause
`Kq ℓ i * R ℓ = R ℓ * Kq ℓ i`. One `G` at all hidden states: `Params.cob θ (fun _ => G) (fun _ => G)` is
`E ↦ E G`, `read ℓ ↦ G⁻¹ read ℓ`, `write ℓ ↦ write ℓ G`, `D ↦ G⁻¹ D` (`Symmetry/ChangeOfBasis.lean`), the
display of Corollary 4.9, applied to the reads and writes of both parts. `headsQK`: `W_Q ↦ W_Q Kq`,
`W_K ↦ W_K Kq⁻ᵀ`; `headsVO`: `W_V ↦ W_V Kv`, `W_O ↦ Kv⁻¹ W_O` (`Symmetry/AttentionHeads.lean`); the MLP part
`θ.sumSnd` is unchanged (no symmetry inside tanh and GELU blocks, `s = 0`). `E` and `D` of `Params.sumOf`
are those of its first argument, which are `θ.E`, `θ.D`. "Close to the identity" is stated, in the same
`∀ V ∈ 𝓝 1, ∀ W ∈ 𝓝 1, ∃ U ∈ 𝓝 θ` form as the twins (one `W` for both `Kq` and `Kv`, as in the twins;
no loss). Under pre-RMSNorm `G` is orthogonal (`Matrix.orthogonalGroup d ℝ`, the paper's `𝒢` for `ε > 0`).
The group is the right one: by [hcomm] every invertible `Kq` in `C(R ℓ)` preserves the scores of all seen
pairs (the note's layer symmetry, `Γ R^m Γ⁻¹ = R^m`), and by [3T] `R ℓ = K ℓ t s₁` is itself the kernel of a
seen pair, so `C(R ℓ)` is exactly the set of matrices that commute with every kernel of a seen pair
(note, Step 1: `Γ ∈ C(R)`).

(c) [a.e.] as defined above. "Near": `U ∈ 𝓝 θ` in `Params (Arch.attentionPosMlp …) dIn dOut`. Same
function: on all `x : Matrix T dIn ℝ`, with the stream matrices `1` (identity skips).

(d) Hypotheses. Three tokens: [3T] (the note's token 3 that sees tokens 1, 2, 3, with the differences 1 and
2); on the note's two masks it is "at least three tokens", and it allows other masks. `R` invertible
(`IsUnit (R ℓ).det`), more general than orthogonal. [DIM] and [HEAD] are the paper's (Lemma A.27: "heads of
width at most d_model"; `0 < d_h` made explicit, also asked of a block without heads, where a `dh ℓ` can
always be chosen). No `H d_h ≥ d` and no `d_hidden ≥ d`: as Lemma A.27 ("of any width"), more than the
Scope of the paper. Order of the blocks: `Arch.attentionPosMlp` is the sum architecture; block `ℓ` is an
attention block if `hid ℓ` is empty and an MLP block if `H ℓ` is empty, in any order, and it also allows
heads and hidden units in one block. All MLP blocks have the same activation (Lemma A.27: "all MLP blocks
tanh, all GELU"). `0 < ε` in 5 to 8 and 10. Hypotheses that the note does not have: [hcomm] (implied by
rotary embeddings with an orthogonal `R`), `UnitsRigid` (the conclusion of Lemma B.3, proved in the
library for tanh and GELU), and in 1 and 5 the value of `fd` and [RANK] (the hypotheses of Proposition 4.5
at one parameter). No hypothesis of the note is missing; "without biases" holds (no bias vectors), and a
position bias `b` is allowed in addition in all ten.

(e) Degenerate cases. `L = 0`: the statements are for `x ↦ χ(x E) D`; [LI] reads `E' = E G`, `D' = G⁻¹ D`;
not trivial, and true. No heads anywhere: an MLP network, [LI] without `Kq`, `Kv`. No hidden units
anywhere: the twin `Residual/LocalIdentifiabilityAttentionPos.lean`. `d`, `d_in`, `d_out` empty: excluded in
2 to 4 and 6 to 10 by [DIM]; allowed in 1 and 5, where the hypothesis on `fd` then forces a trivial case
(for instance `d` empty: one parameter, `θ' = θ`); nothing false. `T` empty: excluded by the token `t` in
the [a.e.] statements. Two tokens with `R ≠ 1`: [3T] cannot hold (`s₁ = s₂` forces `R = R²`), which is the
note's exclusion. `m ℓ = 0` excluded in 9, 10.

(f) Named instances. 3, 4, 7, 8 are 2 and 6 with `σ = Real.tanh`, `σ = gelu` (`tanh_unitsRigid`,
`gelu_unitsRigid` exist for all index types). 9 and 10 are 4 and 8 with `R ℓ = rotaryPow (standardAngle (m ℓ)) 1`,
`t = 2`, `s₁ = 1`, `s₂ = 0`: `K ℓ 2 1 = R ℓ`, `K ℓ 2 0 = R ℓ * R ℓ` for the orthogonal `R ℓ`, heads of width
`2 m ℓ`, positions `0, 1, 2, …`, token `2` sees `0`, `1`, `2`; as the names and docstrings say.

## File 2. `LocalIdentifiabilityTransformerPosGated.lean` (attention blocks with a kernel, and gated blocks)

Sentences: as file 1; gated blocks are MLP blocks of the paper (Section 2: "Gated blocks are MLP blocks as
well"; Lemma A.27: "all SwiGLU or all GeGLU blocks"); their symmetry inside the block is "the rescaling of
the value of a hidden unit of a gated block" (Section 4.1), positive in the proof of Lemma A.18.

[LI-G]: [LI] with, in addition, for every neighbourhood `Wc` of `1` in `∀ ℓ, hid ℓ → ℝ`, numbers
`c ℓ i` with `c ∈ Wc`, `0 < c ℓ i`, and
`θ' = (Params.sumOf (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos K b) (θ.sumSnd.rescale c)).cob (fun _ => G) (fun _ => G)`.
[LI-GO]: the same with `G` orthogonal.

| # | Theorem | In plain mathematics | Verdict |
|---|---|---|---|
| 1 | `exists_cob_heads_of_eval_eq_residual_attentionPosGated` | No normalization, gate `σ` analytic, any `R ℓ`, [hcomm], one `θ` with [RANK], no value column of a gated unit zero, and `fd(θ) + d² + ∑_ℓ H_ℓ (dim C(R ℓ) + d_h²) + ∑_ℓ |hid ℓ| = P`: then [LI-G]. | MORE GENERAL |
| 2 | `ae_exists_cob_heads_of_eval_eq_attentionPosGated_residual` | No normalization, `σ` analytic with derivative `σ'` and `GatedUnitsRescale σ σ' dIn dOut (Σ ℓ, hid ℓ)`, [DIM], [HEAD], [3T], [hcomm]: [a.e.] [LI-G]. | MORE GENERAL |
| 3 | `ae_exists_cob_heads_of_eval_eq_attentionPos_swiglu_residual` | The same for the gate `silu`. | MORE GENERAL (general kernel) |
| 4 | `ae_exists_cob_heads_of_eval_eq_attentionPos_geglu_residual` | The same for the gate `gelu`. | MORE GENERAL (general kernel) |
| 5 | `exists_cob_heads_of_eval_eq_residual_attentionPosGated_rmsNorm` | As 1 under pre-RMSNorm, `0 < ε`, with `d (d − 1) / 2` in the place of `d²`: [LI-GO]. | MORE GENERAL |
| 6 | `ae_exists_cob_heads_of_eval_eq_attentionPosGated_residual_rmsNorm` | As 2 under pre-RMSNorm, `0 < ε`, `GatedUnitsRescale σ σ' d d (Σ ℓ, hid ℓ)`: [a.e.] [LI-GO]. | MORE GENERAL |
| 7 | `ae_exists_cob_heads_of_eval_eq_attentionPos_swiglu_residual_rmsNorm` | The same for `silu`. | MORE GENERAL (general kernel) |
| 8 | `ae_exists_cob_heads_of_eval_eq_attentionPos_geglu_residual_rmsNorm` | The same for `gelu`. | MORE GENERAL (general kernel) |
| 9 | `ae_exists_cob_heads_of_eval_eq_attentionRotaryStandard_swiglu_residual` | No normalization, SwiGLU blocks, [DIM], [STD]: [a.e.] [LI-G] with `Kq ℓ i` commuting with `rotaryPow (standardAngle (m ℓ)) 1`. | SAME |
| 10 | `ae_exists_cob_heads_of_eval_eq_attentionRotaryStandard_swiglu_residual_rmsNorm` | The same under pre-RMSNorm, `0 < ε`: [LI-GO]. | SAME |

Checks for file 2: everything said for file 1 under (a) to (f) holds, with these additions.
(b) `Params.rescale c` divides the value column of hidden unit `i` of block `ℓ` by `c ℓ i` and multiplies
its write row by `c ℓ i` (`Dimension/RescaleAction.lean`), a symmetry for `c ≠ 0`; the conclusion asks
`0 < c ℓ i` and `c ∈ Wc`, "close to 1". The form is that of the gated twins
(`exists_cob_heads_of_eval_eq_residual_attentionGated` and the following ones in
`Residual/LocalIdentifiabilityTransformer.lean`, with the same clauses `c ∈ Wc ∧ (∀ ℓ i, 0 < c ℓ i)`). The
count has `∑_ℓ |hid ℓ|` more, one per gated unit, as in `ae_funDim_attentionPosGated_residual` and its
`rmsNorm` twin, whose hypotheses are those of theorems 2 and 6. (d) The extra hypothesis of 1 and 5, no
zero value column, is the condition under which the rescalings move `θ` (Lemma A.18: "no column of a
generic read vanishes"); it holds almost everywhere and is not a hypothesis of 2 to 4 and 6 to 10. (e) In
1 and 5 with `d` empty and a gated unit, the hypothesis on the value columns cannot hold; nothing false.
(f) `silu` is `z / (1 + exp(−z))`, the gate of SwiGLU; `gelu` as a gate is GeGLU; `Arch.gated` maps gate
`g` and value `v` to `σ(g) v`, the paper's gated block. 9 and 10 are 3 and 7 with the kernel of [STD].

## File 3. `AttentionPosHeadsBiases.lean` (position bias and bias vectors: the upper bounds, any depth)

Sentences: note, Theorem 3 ("Theorem B.1 for attention blocks … hold as stated, with 2 d_h² layer symmetries
per head"), with Theorem B.1 (i) "with or without biases" ("both values are 2 d_model lower, and
2 d_model + 2 H d_h lower for attention"): for `L = 1` the two statements are the "at most" halves of the
two values. For `L > 1` the count is that of Lemma A.8 of the paper (`d² + (L+1) d + s` with skips,
`(L+1)(d² + d) + s` without), with `s = 2 ∑ H d_h² + 2 ∑ H d_h` for attention blocks with bias vectors; no
sentence of the note or of Theorem B.1 states it at depth.

`ParamsB A dIn dOut = Params A dIn dOut × Biases A dOut`; `P` is its dimension: the weights, `b_E` (`d`),
the read biases `[b_Q | b_K | b_V]` of every block (`3 H d_h`), the write bias `b_O` of every block (`d`),
`b_D` (`d_out`): the paper's "biases on the embedding, the block and the readout, counted in P". The
architecture is `Arch.attentionPos sees id H dh (fun _ _ _ => 1) b`: no kernel, any fixed `b ℓ i t s`.

| # | Theorem | In plain mathematics | Verdict |
|---|---|---|---|
| 1 | `funDimB_add_le_residual_attentionBias` | No normalization, any depth `L`, any fixed position bias, every token sees some token, one `p = (θ, bias vectors)` with [RANK]: `fd 1 p + (d² + (L + 1) d + 2 ∑_ℓ H_ℓ d_h² + 2 ∑_ℓ H_ℓ d_h) ≤ P`. | MORE GENERAL (any depth; one token is enough; at one parameter) |
| 2 | `funDimB_add_le_skipless_attentionBias` | The same without skips, with every write of rank `d` in addition: `fd 0 p + ((L + 1)(d² + d) + 2 ∑_ℓ H_ℓ d_h² + 2 ∑_ℓ H_ℓ d_h) ≤ P`. | MORE GENERAL (as above) |

Checks. Counts for `L = 1`: `d² + 2d + 2 H d_h² + 2 H d_h` and `2d² + 2d + 2 H d_h² + 2 H d_h`, i.e.
`P − d² − s − (2d + 2 H d_h)` and `P − 2d² − s − (2d + 2 H d_h)` with `s = 2 H d_h²`: the paper's values.
The statements are those of the twins `funDimB_add_le_residual_attention`,
`funDimB_add_le_skipless_attention` (`Symmetry/AttentionHeadsBiases.lean`) with `Arch.attention` replaced
by `Arch.attentionPos … (fun _ _ _ => 1) b`; the hypotheses are the same. `hsee` is the condition under
which "the weights of a token sum to one" (the value biases moved into the output bias); it holds for the
two masks of the paper. No vacuity: the hypotheses are rank conditions that hold almost everywhere when
`d ≤ d_in`, `d_h ≤ d` (and `d ≤ H d_h` for the writes). Degenerate cases (`T` empty, `d` empty, `L = 0`, no
heads): the inequalities stay true (checked by counting `P`); for `L = 0` they read `fd + d² + d ≤ P`.

## File 4. `AttentionBiasesPosDim.lean` (one block, position bias and bias vectors: the values)

Sentences: note, Theorem 3, with Theorem B.1 (i) with biases (quoted in the header); note, proof of
Theorem 3 ("equation (16) holds with log κ_i in the place of log k … With biases on the queries and keys,
the key biases still shift all scores of a token equally").

[2T]: every token sees some token (`hsee`), and tokens `t₁ ≠ t₂` with `sees t₂ t₂`, `sees t₂ t₁`.
[GEN]: `OneBlockGenericAttention p.1.ofPos`, the conditions of the proof of B.1 (i) on the weights: `E`, `D`
of rank `d`; `W_Q`, `W_K`, `W_V`, `W_O` of every head of rank `d_h`; the queries of all heads and the write
of rank `d`; some `v` with the `B_i vᵀ` nonzero and pairwise non-collinear and every `v C_i` nonzero.

| # | Theorem | In plain mathematics | Verdict |
|---|---|---|---|
| 1 | `funDimB_attentionBias_oneBlock` | One block, no normalization, any fixed position bias, [2T], one `p` with [GEN] (any bias vectors): `fd 0 p + (2d² + 2d + 2 H d_h² + 2 H d_h) = P`. | MORE GENERAL (at one parameter with the conditions of the proof; any mask with [2T]) |
| 2 | `funDimB_attentionBias_oneBlock_residual` | The same with the skip: `fd 1 p + (d² + 2d + 2 H d_h² + 2 H d_h) = P`. | MORE GENERAL (as above) |
| 3 | `ae_funDimB_attentionBias_oneBlock` | [DIM], `d_h ≤ d`, `d ≤ H d_h`, [2T]: for almost every `p` (Haar measure on weights and bias vectors) the value of 1. | SAME |
| 4 | `ae_funDimB_attentionBias_oneBlock_residual` | The same, the value of 2. | SAME |
| 5 | `ae_funDimB_attentionBias_oneBlock_residual_eq_add` | The same hypotheses: almost everywhere `fd 1 p = fd 0 p + d²`. | SAME |

Checks. (g) Counts: as file 3 for `L = 1`, now as equalities: "both values are 2 d_model lower, and
2 d_model + 2 H d_h lower for attention" than `P − 2 d² − s` and `P − d² − s`, `s = 2 H d_h²`. `P` counts the
bias vectors (file 3). [2T] against "on sequences of at least two tokens": for the causal mask and for no
mask on at least two tokens [2T] holds (`t₂` the second token), and it allows other masks; `hsee` is not
in the note's words but holds for both masks and is needed (twin header: with a token that sees no token
the rank is higher by `H d_h`). [GEN] is not the word "generic" but the explicit conditions of Steps 1 and
2 of the paper's proof, on the weights seen as weights of `Arch.attention` (the position bias and the bias
vectors do not enter them); the paper's list also has "the keys of all heads have rank d", which Lean does
not ask (the proof of part (i) does not use it); [GEN] holds almost everywhere under the hypotheses of 3
(`ae_oneBlockGenericAttention`). Hypotheses of 3 to 5: exactly those of Theorem B.1 (i) (`d ≥ 2`,
`d_in, d_out ≥ d`, `d_h ≤ d`, `H d_h ≥ d`, two tokens). 5 is "the skip raises the functional dimension by
exactly d_model²". The five statements are the twins of `OneBlock/AttentionBiasesDim.lean`
(`funDimB_attention_oneBlock`, …, `ae_funDimB_attention_oneBlock_residual_eq_add`) with `Arch.attention`
replaced by the architecture with the bias and `p.1` by `p.1.ofPos`.
(a) No vacuity: [GEN] and [2T] hold together for almost every `p` under the hypotheses of 3. (e) `H 0` or
`dh 0` empty: excluded in 3 to 5 by `2 ≤ d ≤ H d_h`; in 1 and 2 [GEN] then forces `d` empty, and the
statements read `d_out + 0 = d_out`, true. `T` has two elements by [2T].
I see no reason for the values to change with the position bias: on the inputs of equation (16) head `i`
puts the weight `1 / (1 + κ_i e^{−(u B_i + β_i) vᵀ})` on token `t₂`, with
`κ_i = ∑_{s ≠ t₂ seen} e^{b_i(t₂, s) − b_i(t₂, t₂)} > 0`, as the note says, and the four symmetries with bias
vectors do not involve `b` when the kernel is `1`.

## File 5. `AttentionAlibi.lean` (ALiBi by name, attention blocks alone; `alibiBias` and 6 theorems)

Sentences: note, Section 2, "ALiBi (Press et al., 2022) is the case of a causal mask and
b_i(t, s) = −μ_i (t − s) with a slope μ_i per head, fixed before training"; Theorem 3; through it Theorem
B.1 (i) without bias vectors, Theorem 4.7 and its gain, and their forms under pre-RMSNorm.

The definition. `alibiBias slope ℓ i t s = −(slope ℓ i * ((t : ℝ) − (s : ℝ)))` on tokens `Fin (n + 2)`,
positions `Fin.val`. In `Arch.attentionPos` the number `b ℓ i t' s'` is added to entry `(t', s')` of the
score matrix, row `t'` being the token that attends (the query) and `s'` the token attended to (the key),
after the factor `1/√d_h` (which does not multiply the bias); `attnWeights sees Z t s` is the weight of
token `t` on token `s`. So `t` is the query and `s` the key, as in the note's `b_i(t, s)`, with the same
sign: under the mask `fun t s => s ≤ t` the bias is `0` at `s = t` and `−μ_i (t − s) ≤ 0` for a slope
`μ_i > 0`, which is `m · [−(i−1), …, −1, 0]` of Press et al. as quoted in `Network/AttentionPos.lean`. Only
differences of positions enter, so positions from `0` are the same as from `1`. The slope is any real
number per block and head (`slope : ∀ ℓ, H ℓ → ℝ`), not a parameter. Verdict for the definition: SAME
(the note asks nothing of the sign of `μ_i`; slope `0` is no bias).

[ALI]: tokens `Fin (n + 2)` (at least two), mask `s ≤ t`, kernel `1`, bias `alibiBias slope`, any slopes.

| # | Theorem | In plain mathematics | Verdict |
|---|---|---|---|
| 1 | `ae_funDim_attentionAlibi_oneBlock` | [ALI], one block, no normalization, [DIM], `d_h ≤ d`, `d ≤ H d_h`: [a.e.] `fd 0 + (2d² + 2 H d_h²) = P`. | SAME |
| 2 | `ae_funDim_attentionAlibi_oneBlock_residual` | The same with the skip: `fd 1 + (d² + 2 H d_h²) = P`. | SAME |
| 3 | `ae_funDim_attentionAlibi_residual` | [ALI], `L` blocks, no normalization, [DIM], [HEAD]: [a.e.] `fd 1 + (d² + 2 ∑_ℓ H_ℓ d_h²) = P`. | SAME |
| 4 | `ae_funDim_attentionAlibi_residual_ge_add` | With `d ≤ H_ℓ d_h` in every block in addition: [a.e.] `fd 0 + L d² ≤ fd 1`. | SAME |
| 5 | `ae_funDim_attentionAlibi_residual_rmsNorm` | As 3 under pre-RMSNorm, `0 < ε`: `fd 1 + (d (d − 1) / 2 + 2 ∑_ℓ H_ℓ d_h²) = P`. | SAME |
| 6 | `ae_funDim_attentionAlibi_residual_rmsNorm_ge_add` | As 4 under pre-RMSNorm, `0 < ε`: `fd 0 + L (d (d − 1) / 2) ≤ fd 1`. | SAME |

Checks. (2) Counts: `2 d_h²` per head and nothing else in `s`; `2d²` and `d²` for one block (B.1 (i)),
`d²` and `d (d − 1) / 2` at depth (Theorem 4.7), gains `L d²` and `L d (d − 1) / 2`: Theorem 3 "as
stated". (3) Each theorem is the general statement of the same name with `attentionBias` in place of
`attentionAlibi` (`OneBlock/AttentionRotary.lean`, `Residual/DepthAttentionRotary.lean`,
`Residual/DepthAttentionRotaryRMS.lean`) at `sees = (s ≤ t)`, `b = alibiBias slope`, `t = 1`, `s = 0`; its
hypotheses `s ≠ t`, `sees t t`, `sees t s` are `0 ≠ 1`, `1 ≤ 1`, `0 ≤ 1` in `Fin (n + 2)`, and all its other
hypotheses are kept unchanged ([DIM]; `d_h ≤ d` and `d ≤ H d_h` for one block; [HEAD] at depth; `d ≤ H_ℓ d_h`
for the gains; `0 < ε`). No hypothesis was added or dropped. (4) `n = 0` is two tokens. `L = 0` in 3 to 6:
`fd + d² = P` (resp. `d (d − 1) / 2`) for `x ↦ χ(x E) D`, and the gains read `fd ≤ fd`, trivially true. A
block without heads is allowed in 3 and 5 (it has no parameters) and excluded in 1, 2, 4, 6 by `d ≤ H d_h`;
`d_h = 0` is excluded everywhere. Nothing becomes false. Blocks may have different numbers of heads and
widths, and no `H d_h ≥ d` is asked for the values at depth (as Lemma A.27; more than the Scope).

## File 6. `TransformerAlibi.lean` (ALiBi by name with GELU blocks and with SwiGLU blocks; 8 theorems)

Sentences: as file 5; Theorem 3 for "Lemma A.27 and Theorem 4.7 … as stated", whose blocks are attention
blocks "in any order" with MLP blocks, "all GELU" or "all SwiGLU".

| # | Theorem | In plain mathematics | Verdict |
|---|---|---|---|
| 1 | `ae_funDim_attentionAlibi_gelu_residual` | [ALI], attention blocks in any order with GELU blocks, no normalization, [DIM], [HEAD]: [a.e.] `fd 1 + (d² + 2 ∑_ℓ H_ℓ d_h²) = P`. | SAME |
| 2 | `ae_funDim_attentionAlibi_gelu_residual_ge_add` | With `d ≤ H_ℓ d_h + |hid ℓ|` in every block in addition: [a.e.] `fd 0 + L d² ≤ fd 1`. | SAME |
| 3 | `ae_funDim_attentionAlibi_gelu_residual_rmsNorm` | As 1 under pre-RMSNorm, `0 < ε`: `d (d − 1) / 2` in the place of `d²`. | SAME |
| 4 | `ae_funDim_attentionAlibi_gelu_residual_rmsNorm_ge_add` | As 2 under pre-RMSNorm, `0 < ε`: `fd 0 + L (d (d − 1) / 2) ≤ fd 1`. | SAME |
| 5 | `ae_funDim_attentionAlibi_swiglu_residual` | [ALI], attention blocks in any order with SwiGLU blocks, no normalization, [DIM], [HEAD]: [a.e.] `fd 1 + (d² + 2 ∑_ℓ H_ℓ d_h² + ∑_ℓ |hid ℓ|) = P`. | SAME |
| 6 | `ae_funDim_attentionAlibi_swiglu_residual_ge_add` | With `d ≤ H_ℓ d_h + |hid ℓ|` in addition: [a.e.] `fd 0 + L d² ≤ fd 1`. | SAME |
| 7 | `ae_funDim_attentionAlibi_swiglu_residual_rmsNorm` | As 5 under pre-RMSNorm, `0 < ε`: `d (d − 1) / 2` in the place of `d²`. | SAME |
| 8 | `ae_funDim_attentionAlibi_swiglu_residual_rmsNorm_ge_add` | As 6 under pre-RMSNorm, `0 < ε`: `fd 0 + L (d (d − 1) / 2) ≤ fd 1`. | SAME |

Checks. (2) Counts: GELU blocks add nothing to `s`; SwiGLU blocks add `∑_ℓ |hid ℓ|`, one rescaling per
gated unit; `2 d_h²` per head. (3) They are `ae_funDim_attentionPos_gelu_residual`,
`…_gelu_residual_rmsNorm`, `ae_funDim_attentionPos_swiglu_residual`, `…_swiglu_residual_rmsNorm`,
`ae_funDim_attentionPosMlp_residual_ge_add`, `…_rmsNorm_ge_add`, `ae_funDim_attentionPosGated_residual_ge_add`,
`…_rmsNorm_ge_add` at `K = 1`, `R ℓ = 1`, `t = 1`, `s₁ = s₂ = 0`: [3T] is `0 ≠ 1`, `1 ≤ 1`, `0 ≤ 1`,
`1 = 1`, `1 = 1 * 1`, `det 1` a unit, and [hcomm] is trivial for the kernel `1`; `dim C(1) + d_h² = 2 d_h²`.
The remaining hypotheses ([DIM], [HEAD], the width `d ≤ H d_h + d_hidden` for the gains, `0 < ε`) are
those of the general statements. No hypothesis was added or dropped. (4) As file 5; a block may have no
heads (an MLP or gated block) or no hidden units (an attention block), and `L = 0` gives `fd + d² = P` and
trivial gains. Nothing becomes false.

## Quotations (h)

Every passage in quotation marks in the six headers and in the docstrings of the 41 theorems was compared
with the note (file of 12 December) and with the paper's source. **None differs from the source's
wording.** Checked: the note's title; "So the network is locally identifiable up to its symmetries
(Corollary 4.9)"; "in any order with the MLP blocks allowed there"; Corollary 4.9 with its title (files 1,
2); Theorem 3 of the note (files 3 to 6); "with or without biases" and "with biases on the embedding, the
block and the readout, counted in P, both values are 2 d_model lower, and 2 d_model + 2 H d_h lower for
attention." (file 3); Theorem B.1 (i) in full (file 4); "So equation (16) holds with log κ_i in the place
of log k. These constants are biases of the tanh units, which Lemma B.3 allows […]. With biases on the
queries and keys, the key biases still shift all scores of a token equally." (file 4; the marked omission
is ", as the proof of Lemma A.27 notes for log k. On equal tokens every head still gives x C_i");
"Not covered. Biases together with rotary embeddings" (file 3); "the skip raises the functional dimension
by exactly d_model²" (file 4, docstring); "ALiBi (Press et al., 2022) is the case of a causal mask and
b_i(t, s) = −μ_i (t − s) with a slope μ_i per head, fixed before training." (files 5, 6; it is in Section 2
of the note, as the headers say). Two remarks that are not differences of wording: in files 1 and 2 the
quotation of Corollary 4.9 prints "`G ∈ G`", the matrix and the group with the same letter (source:
`G ∈ 𝒢`; the twin header does the same); the numbers "Theorem 2", "Theorem 3", "Corollary 4.9",
"Theorem B.1", "Lemma A.27", "Theorem 4.7" are those of the note and of the paper's PDF.

## Findings, in order of weight

No statement was found DIFFERENT, VACUOUS, WEAKER or false. The findings are one sentence of a header,
coverage, and remarks on generality.

1. **File 3, header: "With a position kernel other than `1` the shift of the key biases is not a
   symmetry" is too broad.** The shift `b_K ↦ b_K + δ` changes the score of `s` for `t` by
   `(q_t + b_Q) K(t, s) δᵀ / √d_h`, so it is a symmetry exactly when `K(t, s) δᵀ` is the same for all `s`
   that `t` sees. For rotary embeddings with the standard angles this fails for every `δ ≠ 0` as soon as
   a token sees two tokens (`R^m − 1` is invertible for `m ≠ 0`), so the sentence is right for the case it
   is about (the note: "Not covered. Biases together with rotary embeddings"). It is wrong for a kernel
   that does not depend on the key token (for instance `K ℓ t s = c · 1` with `c ≠ 1`, or `K ℓ t s = A_t`),
   where the whole shift is still a symmetry, and for a rotation with an angle `0`, where the shifts in
   that plane are. No statement depends on the sentence.
2. **Files 1 and 2, coverage of the named cases.** Local identifiability with MLP or gated blocks is named
   only for the standard angles with GELU blocks (file 1: 9, 10) and with SwiGLU blocks (file 2: 9, 10).
   Not named: rotary embeddings with a general orthogonal `R` and positions `pos` (the twin
   `ae_exists_cob_heads_of_eval_eq_attentionRotary_residual` exists for attention blocks alone); the
   standard angles with tanh or GeGLU blocks; a position bias alone (`K = 1`), and ALiBi. The bias case is
   the case `K = 1`, `R ℓ = 1`, `s₁ = s₂` of file 1: 2 to 4, 6 to 8 and file 2: 2 to 4, 6 to 8, on two
   tokens, with `Kq` unrestricted. Note that Theorem 3 of the note names Theorem B.1, Lemma A.27 and
   Theorem 4.7 but not Corollary 4.9; local identifiability with a position bias follows from Theorem 4.7
   by Proposition 4.5, so here Lean states a consequence that the note does not write out.
3. **Files 3 and 4, coverage.** Theorem 3 with bias vectors is stated for Theorem B.1 (i) only (one block,
   no normalization: files 4: 3 to 5) and for the bounds at any depth (file 3). This is all that the
   paper claims with bias vectors for attention (B.1 (ii), (iii), (v) are "without biases"; the line "MLP
   blocks with biases" of Lemma A.27 is about MLP blocks). Not named: the two masks of the paper (the
   twin has `…_noMask`, `…_causal`), and ALiBi with bias vectors.
4. **File 3 goes beyond the sentence it cites when `L > 1`.** For `L = 1` the two bounds are the "at most"
   halves of Theorem B.1 (i) with biases; for `L > 1` they are the count of Lemma A.8
   (`d² + (L+1) d + s` against `(L+1)(d² + d) + s`) with a position bias, which neither Theorem 3 nor
   Theorem B.1 states. The twin's header cites Lemma A.8; the header of file 3 cites only Theorem 3 and
   Theorem B.1 (i).
5. **Files 5 and 6, coverage.** For ALiBi by name there is no "the skip raises the functional dimension by
   exactly d²" for one block (it is 2 minus 1 of file 5; the general bias statements have no such named
   statement either), no learned skip (Theorem B.1 (iii)), no tanh or GeGLU blocks, and no local
   identifiability. The slopes are any real numbers, with zero and negative ones (more than ALiBi, not
   more than the note's sentence).
6. **"Generic".** All [a.e.] statements use a Haar measure on the whole parameter space (for files 3 and 4
   on weights and bias vectors together), which is "generic" in the sense of Section 2 of the paper. The
   Appendix B of the paper, where Theorem B.1 stands, defines it as "fails only where some nonzero
   polynomial in the parameters, or some nonzero real-analytic function of them, vanishes"; Lean's form is
   weaker than that sense (file 4: 3 to 5; file 5: 1, 2), as the first reader noted for Theorem 1.
7. **Files 1 and 2, the statements at one parameter (1 and 5 of each).** They assume neither [3T] nor an
   invertible `R`, only [hcomm] and the value of `fd` with `dim C(R ℓ)`. If `C(R ℓ)` is smaller than the
   set of matrices that commute with all kernels of seen pairs, the hypothesis on `fd` cannot hold at a
   `θ` with [RANK] and a head, so the statement says nothing there; under [3T] the two sets are equal.
   Not an error; the same holds for the twin with a kernel alone.
8. **[HEAD] in a block without heads** (files 1, 2, 6): `0 < d_h ≤ d` is asked of every block, also of an
   MLP or gated block (`H ℓ` empty), where `dh ℓ` plays no role. A `dh ℓ` can always be chosen
   (`d ≥ 2`); in the standard-angle statements it is `m ℓ > 0`, `2 m ℓ ≤ d`. Harmless.
9. **[GEN] (file 4)** has no "keys of all heads of rank d", which the paper lists among its generic
   conditions; the proof of part (i) does not use it, so the Lean hypothesis is weaker and the statement
   stronger.
10. **The index** `lean/STATEMENTS.md`, last section, does not list the six files and still says "Not
    stated in Lean: local identifiability (Theorem 2, last sentence) for networks with MLP or gated
    blocks; Theorem 3 with bias vectors on the weights"; its row for local identifiability says "with MLP
    or gated blocks: not stated". To be updated when the files are in.

Answers to the particular questions of the task, in one place.
- Is the kernel hypothesis consistent with the bias-only kernel `K = 1`? Yes: `R ℓ = 1`, `R ℓ * R ℓ = 1`,
  and `s₁ = s₂` is allowed, so two tokens are enough (this is how file 6 instantiates it).
- Could `Kq`, `Kv`, `G` be chosen to make the conclusion true for every `θ'`? No: it is the equation
  `θ' = (symmetric image of θ)`, and the neighbourhood `U` is a neighbourhood of `θ`, never empty.
- Does the formula act on the right weights in the right direction? Yes: `E ↦ E G`, reads `↦ G⁻¹` reads,
  writes `↦` writes `G`, `D ↦ G⁻¹ D` for both parts; `W_Q ↦ W_Q Kq`, `W_K ↦ W_K Kq⁻ᵀ`, `W_V ↦ W_V Kv`,
  `W_O ↦ Kv⁻¹ W_O`; value column `↦ c⁻¹` value column, write row `↦ c` write row. Same as the twins.
- "Close to the identity": stated, in the form of the twins.
- Files 3, 4: the counts, `P`, the masks, [GEN] and "exactly d²" are as the paper's B.1 (i) with biases
  for `L = 1` (see files 3 and 4 above). The header's sentence on the key biases: finding 1.
- Files 5, 6: the bias, the mask, the query and the key, the sign and the positions are the note's; the
  counts are those of Theorem 3; the hypotheses are those of the general statements.

## What I did not read or could not decide

- Nothing was compiled (by the rules), so I did not check that the fixed copies elaborate; I read them as
  written. Proofs were not judged; that the cited twins (`ae_funDim_attentionPosMlp_residual`,
  `ae_funDim_attentionPosGated_residual`, their `rmsNorm` forms, the `attentionBias` statements) are
  proved was taken from the index and from the absence of `sorry` in a search of
  `Residual/DepthTransformerPos*.lean`.
- The working copies of the six files in the checkout were not read; the verdicts are for the fixed
  copies.
- The truth of the statements of files 1 to 4 (still `sorry`) is not established by this reading. For
  each I checked that it is the twin with the changes named above and that the argument of Proposition
  4.5 (files 1, 2), of Lemma A.8 (file 3) and of Step 2 with `κ_i` (file 4) applies; I found no obstacle.
- Press et al. (2022) and Su et al. (2021) were not read; the ALiBi formula was compared with the note
  and with the quotation in the header of `Network/AttentionPos.lean`. Tran et al. and Wang and Wang were
  not read.
- Of the paper I read: Section 2 (Setup, Scope), Section 4.1 and 4.2 with Proposition 4.5, Theorem 4.7,
  Corollary 4.9; Appendix A.6 (Theorem A.17, Lemma A.18, the proofs of Theorem 4.2 and of Proposition
  4.5); Lemma A.8; Lemma A.27 with its proof; the proof of Theorem 4.7; Theorem B.1 with its preamble and
  "Part (i) for attention blocks"; "Extensions of part (i)". Not read: the proofs of parts (ii) to (v) of
  Theorem B.1, Lemma B.3 in the paper (only its Lean forms `UnitsRigid`, `GatedUnitsRescale`), the
  appendices C to F. The PDF was used through its text for the numbers of the statements only.
- In the library I read the definitions named in the task and the statements of the twins; of
  `tanh_unitsRigid`, `gelu_unitsRigid`, `silu_gatedUnitsRescale`, `gelu_gatedUnitsRescale`,
  `ae_oneBlockGenericAttention` only the statements or names.
