# The Lean statements on the explicit reductions compared with the extended abstract (24 December 2026)

The files are `Lossless/{Tight, OneLayerRelu, Explicit, ExplicitCount, ExplicitGated, ExplicitMlp, ExplicitVariants,
ExplicitReach, ExplicitReachZero, ExplicitRotary, Examples}.lean`, `Absorb/LimitsScaled.lean`,
`Symmetry/{OtherReads, LayerNormRotation}.lean`, and in the second pass also `OneHot/SmallVocabulary.lean`,
`Dimension/AdmissibleInputsZero.lean`, `ResidualZero/DefinedInputs.lean` and `EqualRows/MixedKinds.lean`. The paper is the extended
abstract: the main text and Appendices A, B, C.1, C.7 and C.9, in the state before the files were added. The
comparison was made on the drafts. The first pass lists the differences; they were followed before
publication, and the second pass at the end judges the changed statements. After it, the comparison of the
functional dimension over the inputs at which the network is defined was added for the networks of
`Lossless/ExplicitReachZero.lean` too (`ResidualZero/DefinedInputs.lean`), and the headers of `Lossless/Explicit.lean`
and `Lossless/Examples.lean` were corrected.

## Definitions checked first (Lossless/Explicit.lean, Entries.lean, Theorem.lean)

- `Params.Entry` = E ⊕ reads ⊕ writes ⊕ D; read column of `attentionGated` block ℓ is
  `(H ℓ × (dh ⊕ (dh ⊕ dh))) ⊕ (hid ⊕ hid)` = (head, Q | K | V) ⊕ (gate | value). Write row is
  `(H ℓ × dh ℓ) ⊕ hid ℓ`.
- `insideGated`: Q-columns `.inl (_, .inl _)` and V-columns `.inl (_, .inr (.inr _))` at the rows
  `rowHead ℓ k`; value columns of the gated units `.inr (.inr _)` at the row `rowValue`. These are
  the paper's entries ("first d_h rows of W_{Q,i} and of W_{V,i}", "first entry of e_i", e_i a column
  of W_v). The key columns `.inl (_, .inr (.inl _))` and the gate columns `.inr (.inl _)` fall to
  `False`. Right.
- `fixedValueGated`: identity on the rows `rowE`, `rowHead` (Q and V), `rowWrite`, on the columns
  `colD`; `1` on value columns of gated units. Right (zeros and ones on exactly the named entries).
- RMS predicates: `basisSkipless…RMS` fixes (row `rowE i`/`rowWrite ℓ i`, column j) with `i < j`
  (above the diagonal → lower triangular T, as in the proof of part (iii): "MQ = T"), and
  `basisResidual…RMS` fixes (row i, column `colD j`) with `j < i` (below the diagonal → upper
  triangular R = QᵀW_1, as in Prop. 8(ii)). The value there is 0 (i ≠ j). Right.
- `IsLosslessReduction A S μ I c`: `∀ᵐ θ ∂μ, ∃ θ', (∀ e ∈ I, θ'.entry e = c e) ∧ eval θ' = eval θ`.
  This is the paper's definition (a map 𝒜 with F_{𝒜(θ)} = F_θ a.e. and fixed entries), with the
  map replaced by existence. Equivalent.

## File by file

### Lossless/Tight.lean  (App. B, part (iv))

| statement | verdict |
|---|---|
| `IsLosslessReduction.ae_exists_ker_eq_bot` | faithful with a remark |
| `IsLosslessReduction.ae_funDim_fill` | faithful with a remark |

Remark: both are for ANY lossless reduction with `I.card + r = P`, under the hypothesis
`∀ᵐ θ, funDim = r` (not for the named networks). They become the paper's (iv) only together with
the functional-dimension theorems and the counts (see ExplicitCount / Examples below).
"Almost all values of the entries that are not fixed" is `∀ᵐ β` for `volume` on
`{e // e ∉ I} → ℝ`; the batch may depend on β in Lean (`∀ᵐ β, ∃ n X`), as in the paper ("on some
batch"). `ae_funDim_fill` gives the funDim of the full network at the reduced weights = r = number
of free entries; with the first theorem this is the paper's sentence. Analytic blocks only
(ε > 0 or no normalization): the ε = 0 case of (iv) is not here.
Quotation in the header: matches.

### Lossless/OneLayerRelu.lean  (C.7, "ReLU, ReLU² and ReGLU layers")

| statement | verdict |
|---|---|
| `NoFurtherReductionAt` (def) | the three parts of Prop. 7 with a number r; right |
| `noFurtherReductionAt_of_batch` | faithful (the two properties of the paper's sentence as hypotheses) |
| `locallyLipschitz_eval_params_reluMlp`, `…_reglu` | faithful (any L, any stream matrices, id or ε > 0) |
| `noFurtherReductionAt_{relu,reluSq,reglu}_oneBlock_{residual,skipless,residual_rmsNorm}` (9) | faithful with a remark |

Remark: `r` enters by `r + K = P` with K = d² + d_hid (residual), 2d² + d_hid (skipless),
d(d-1)/2 + d_hid (residual, pre-RMSNorm, ε > 0), and 2 d_hid for ReGLU: the values of Thm 9. The
statement itself does not say `funDim = r` a.e. (that is in OneBlock/…); it is the proposition with
this number. The nine cases are exactly "the networks with one such layer whose functional
dimension Thm 9 gives" (no skipless pre-RMSNorm case: Thm 9 gives none). The RMS versions do not
ask d_hid ≥ d (the paper's scope does): more general. Quotation: matches. The paper's next
sentence "This case is not formalized." is now out of date.

### Lossless/Explicit.lean (definitions) — see top; right.
Quotation: differs slightly: the header drops "(Figure 3)" after "without changing the function"
without a bracket, and writes "Part (i):", "Part (ii):", "Part (iii):" where the paper has
"(i) Attention heads.", "(ii) SwiGLU and GeGLU layers.", "(iii) The whole network."

### Lossless/ExplicitCount.lean (counts of (i)–(iii))

| statement | verdict |
|---|---|
| `card_insideGated`, `card_insideMlp` | faithful: Σ_ℓ H_ℓ·2d_h² (+ d_hid for gated) = layer symmetries |
| `card_fixedSkipless{Gated,Mlp}` | faithful: (L+1)d² + layer symmetries |
| `card_fixedResidual{Gated,Mlp}` | faithful: d² + layer symmetries |
| `card_fixedSkipless{Gated,Mlp}RMS` | faithful: (L+1)·d(d-1)/2 + layer symmetries |
| `card_fixedResidual{Gated,Mlp}RMS` | faithful: d(d-1)/2 + layer symmetries |

The counts are `Nat.card` of the same predicates that the lossless theorems filter by, so the sets
are not empty by a wrong match (they have the stated sizes). `χ` is a free argument (the predicates
do not depend on it). Quotations: match.

### Lossless/ExplicitGated.lean, ExplicitMlp.lean (part (iii): lossless)

| statement | verdict |
|---|---|
| `isLosslessReduction_skipless{Gated,Mlp}` (S = 0, χ = id) | faithful with a remark |
| `isLosslessReduction_residual{Gated,Mlp}` (S = 1, χ = id) | faithful with a remark |
| `isLosslessReduction_skipless{Gated,Mlp}_rmsNorm` (S = 0, any ε) | faithful with a remark |
| `isLosslessReduction_residual{Gated,Mlp}_rmsNorm` (S = 1, any ε) | faithful with a remark |

Remarks. (a) Stronger than the paper in the layers: any gate/activation σ, any mask, a block may
hold heads and hidden units side by side. (b) "first rows/columns" are any rows chosen by
injections; ONE choice `rowHead ℓ` serves all heads of block ℓ and both W_Q and W_V, one
`rowValue` all gated units of all blocks (the paper's "first"). (c) The structure `ReductionRows`
always carries all injections, so the residual theorems also assume d ≤ d_in and d ≤ (rows of every
write), which the residual reduction does not use (inside the paper's scope; superfluous there).
(d) For ε = 0 (allowed by `ε : ℝ`) the equality `eval θ' = eval θ` is for Lean's total function with
N_0(0) = 0, not the paper's "defined at the same inputs and agree there"; the ε = 0 statements proper
are in ExplicitVariants. ε < 0 is also allowed (harmless). (e) Not vacuous: `ReductionRows` exists
as soon as d ≠ ∅, d ≤ d_in, d ≤ d_out, d_h ≤ d, d ≤ rows of every write.
Quotation ("The maps of (i) and (ii) and the changes of basis can be applied together, without
changing the function"): matches (stops before "(Figure 3)").

### Lossless/ExplicitVariants.lean (ε = 0: one more entry; rotary: one head)

| statement | verdict |
|---|---|
| `scaleSkipless{Gated,Mlp}`, `scaleResidual{Gated,Mlp}` (defs) | right: entry (rowE i₀, i₀) of E, and (rowWrite ℓ i₀, i₀) of every write without skips; value 1 |
| `isLosslessReductionZero_{skipless,residual}{Gated,Mlp}` | faithful with a remark |
| `card_fixed{Skipless,Residual}{Gated,Mlp}Zero` | faithful: (L+1)(d(d-1)/2 + 1) + LS, and d(d-1)/2 + 1 + LS |
| `planeMatrix` (def), `planeMatrix_mul_rotKernel` | right (kernel R^{pos t}(R^{pos s})ᵀ commutes with plane-wise complex multiplications) |
| `exists_queries_first_row` | faithful (one head; row j₀ of W_Q becomes (1,0,…,1,0), all scores kept) |
| `card_fixed_rotary` | faithful (d_h² + d_h, one head, on a local index type) |

Remark: `IsLosslessReductionZero` asks, for a.e. θ, a θ' that is defined wherever θ is and agrees
there. The paper says "defined at the same inputs and agree there": the Lean notion is one-sided, so
these four theorems assert a little less than the paper's sentence (the header's "compares the
functions with their domains" overstates it).
Quotation 1 DIFFERS: header "With this scale, and with a sign for each column of `Q`, one more
entry…"; paper "With this scale and the sign of $Q$, one more entry…". Quotation 2 (rotary): matches.

### Lossless/ExplicitReach.lean (parts (iii), (iv) for the named networks, ε > 0 or none)

| statement | verdict |
|---|---|
| `ReachesBound` (def) | see remark: third clause weaker than the paper's (iv) |
| `reachesBound_of_card`, `…_of_decidable` | right |
| 16 × `reachesBound_attention_{swiglu,geglu,tanh,gelu}_{skipless,residual}[_rmsNorm]` | faithful with a remark |

Remarks. (a) Clause 3 of `ReachesBound` is `funDim (fill I c β) = #free entries` (the Jacobian in
ALL weights at the reduced weights has rank = number of free entries). The paper's (iv) is that the
Jacobian in the free entries has full column rank; that is `IsLosslessReduction.ae_exists_ker_eq_bot`
(Tight.lean), which follows from clauses 1–2 but is not stated for the named networks.
(b) Hypotheses match Thm 4 / the equality case of Thm 5: residual — some token attends to itself
and to another one; skipless — every token attends to itself, some token attends to another one,
every block is an attention block (H·d_h ≥ d) or an MLP block (d_hid ≥ d). d ≥ 2. Residual
theorems ask `0 < card (dh ℓ)` in every block, also in MLP blocks (harmless).
(c) Checked by a scratch compile that the hypotheses can be met (one head of width 2, d = 2,
residual and skipless, RMSNorm ε = 1); axioms of the main theorems: propext, Classical.choice,
Quot.sound only.
Quotation DIFFERS: "For the networks of Theorems 4 and 5 this is `Params - fd`, the largest number
of entries that a lossless reduction can fix." is not in the paper (the paper: "These are the
numbers that Theorems 4 and 5 subtract from Params."). The quote of (iv) also drops "Consider the
residual networks […] of Theorem 5." without a bracket.

### Lossless/ExplicitReachZero.lean (ε = 0)

| statement | verdict |
|---|---|
| `ReachesBoundZero` (def) | lossless (ε = 0 sense) + `I.card + funDim = P` a.e.; right, see remark |
| 8 × `reachesBoundZero_attention_{swiglu,geglu,tanh,gelu}_{skipless,residual}` | faithful with a remark |

Remark: `funDim` for χ = rmsNorm 0 is the library's (all batches, with N_0(0) = 0), the paper takes
it "over these inputs"; and the one-sided `IsLosslessReductionZero` as above. No clause (iv) for
ε = 0 (the paper claims none). No rotary / score-bias case for ε = 0. Quotation: matches.

### Lossless/ExplicitRotary.lean (rotary: (i), (iii), (iv))

| statement | verdict |
|---|---|
| `insideRotary{Gated,Mlp}`, `fixedValueRotary{Gated,Mlp}`, `basis…Rotary…` (defs) | right: row `rowQuery ℓ` of every W_{Q,i} with values 1 at (c,0), 0 at (c,1); rows `rowHead` of W_V identity; rest as before |
| 8 × `isLosslessReduction_{skipless,residual}Rotary{Gated,Mlp}[_rmsNorm]` | faithful (any σ, mask, bias b on scores, any ε) |
| 4 × `reachesBound_skiplessRotary{Gated,Mlp}[_rmsNorm]` | faithful with remark (a) of ExplicitReach |
| 4 × `reachesBound_residualRotary{Gated,Mlp}[_rmsNorm]` | faithful with a remark: stronger hypotheses than the paper |

Remark: the residual rotary theorems go through the skipless equality plus the exact gain, so they
assume every token attends to itself (`hrefl`), `AttentionOrMlp`, and `0 < m ℓ`. The paper claims
the residual result under "a mask in which one token attends to itself and to the two tokens before
it". The network-level counts with rotary embeddings (d_h² + d_h per head) are private lemmas; in
public they appear only through `I.card + funDim = P`. Quotation: matches.

### Lossless/Examples.lean

| statement | verdict |
|---|---|
| `productExample_fix_first`, `productExample_not_fix_both` | faithful ("Its functional dimension is 1" is not stated) |
| `exists_continuous_surjective_real` | faithful |
| `range_tanh_add_tanh_left`, `range_tanh_add_tanh` | faithful |
| `tanhExample_not_fix_first` | faithful for `a` (the case of `b` is left to symmetry) |
| `finrank_range_fderiv_tanhExample` | faithful (rank ≤ 1 on every batch, = 1 on the batch {1}, at all weights) |
| `span_orthogonalGroup_eq_top`, `eq_zero_of_forall_orthogonal_sum_eq` | faithful |
| `cayley_mem_orthogonalGroup`, `exists_cayley_of_isUnit` | faithful (also uniqueness of S) |

All are stand-alone statements on ℝ, ℝ² or matrices, not instances of `Arch`/`IsLosslessReduction`.
Quotations: match; the Cayley one is a fragment ("such as the Cayley transform … −1 and costs the
solution of a linear system" in the paper) set as a full sentence.

### Absorb/LimitsScaled.lean (C.9, part (ii))

| statement | verdict |
|---|---|
| `hiddenScaled`, `evalScaled` (defs), `evalScaled_one` | right: N(μ_ℓ h_ℓ) at every read and at the readout |
| `exists_lipschitz_rmsNorm`, `norm_rmsNorm_le` | right (constant not the paper's 1/√ε: sup norm, ∃ K) |
| `exists_bound_evalScaled_writeScale` | faithful: ‖F_t − F‖ ≤ C/t on a bounded set, t ≥ 1, ε > 0 |
| `tendstoUniformlyOn_evalScaled_writeScale` | faithful |

Writes t^ℓ W_write^ℓ (index shifted by one), scales μ_ℓ = t^{-ℓ} > 0, same embedding, reads,
readout, same architecture. The scale is an argument, not an entry of `Params`. Quotations: match.
The paper's "part (ii) is not formalized." (end of its proof) is out of date.

### Symmetry/OtherReads.lean

| statement | verdict |
|---|---|
| `tied_iff`, `tied_iff_orthogonal` | faithful (matrix statements) |
| `exists_evalB_eq_of_affine` | faithful with a remark: ONE affine map (a, b) for all normalizations and the readout; BatchNorm has one per layer |
| `relu_commutes_iff` | faithful: positive rescalings and a permutation of the channels |
| `depthwise_undoes_iff` | differs slightly: characterizes diagonal G (rescalings only); the paper's sentence says "rescalings and permutations of the channels" |

Quotation 3 DIFFERS: header "undoes only a rescaling of each channel, which gives `d`"; paper
"undoes only rescalings and permutations of the channels, which gives $d_model$". Quotations 1, 2
match (citation dropped in 2).

### Symmetry/LayerNormRotation.lean

| statement | verdict |
|---|---|
| `layerNorm_rotation_read` | faithful (asks γ_i ≠ 0, implicit in the paper's diag(γ)⁻¹) |
| `Params.rotateLN`, `Biases.rotateLN` (defs), `evalLN_rotation` | faithful: E, writes, their biases times Q; reads, readout and their biases by the paper's formula; skips that commute with Q |
| `lightning_rescaling` | faithful with a remark: "moves the virtual weights" is stated as (λA, V/λ) ≠ (A, V) |
| `vit_counts` | faithful: all seven integers and the four percentages (8.5, 9.8, 17.0, 1.7) agree with the paper; pure arithmetic |

Quotations: match.

## Differences, ordered by weight

No statement is false, vacuous or about the wrong entries. Quantifiers are right everywhere:
"almost all weights" is `∀ᵐ θ ∂μ` with `[μ.IsAddHaarMeasure]` on `Params`; "almost all values of the
entries that are not fixed" is `∀ᵐ β` for `volume` on `{e // e ∉ I} → ℝ`. S = 0 / S = 1 are used
for skipless / residual, ε > 0 where the paper needs it, every ε where the paper's claim holds for
every ε. No `sorry`; axioms checked on 21 theorems (the three standard ones).

1. **(iv) for the named networks is stated in the weaker form.** `ReachesBound`, clause 3, says
   `funDim (fill I c β) = #free entries` (Jacobian in all weights). The paper says the Jacobian of
   the reduced network *in the free entries* has full column rank. The strong form is
   `IsLosslessReduction.ae_exists_ker_eq_bot` (Tight.lean, any reduction that reaches the bound) and
   follows from clauses 1–2, but no theorem states it for the 16 + 8 networks. (ExplicitReach,
   ExplicitRotary.)
2. **Residual networks with rotary embeddings: more hypotheses than the paper.**
   `reachesBound_residualRotary…` (4) ask that every token attends to itself, `AttentionOrMlp`, and
   `0 < m ℓ`; the paper's residual claim needs one token that attends to itself and to the two
   tokens before it.
3. **ε = 0: "the same function" is one-sided.** `IsLosslessReductionZero` asks θ' to be defined
   where θ is and to agree there; the paper: "defined at the same inputs and agree there". The four
   `isLosslessReductionZero_…` and eight `reachesBoundZero_…` therefore assert slightly less than the
   paper's sentence. `funDim` at ε = 0 is over all batches with N_0(0) = 0 (library convention).
   The `…_rmsNorm (ε : ℝ)` lossless theorems at ε = 0 are for Lean's total function.
4. **`depthwise_undoes_iff` characterizes rescalings only (G diagonal);** the paper's sentence says
   "rescalings and permutations of the channels" (this is what `relu_commutes_iff` gives).
5. **`exists_evalB_eq_of_affine`: one affine map for the whole network** (an `Arch` has one χ), where
   BatchNorm has one per normalization. A special case of the paper's sentence.
6. **Rows.** One `rowHead ℓ` for all heads of a block and for both W_Q and W_V; one `rowValue` for
   all gated units. This is the paper's "first rows"; the remark that any invertible d_h rows can be
   taken (per head, by pivoting) is covered only for a common choice.
7. **Hypotheses not used:** `ReductionRows` always carries `rowE`, `rowWrite`, `colD`, `rowValue`, so
   residual theorems also assume d ≤ d_in and d ≤ rows of every write; `0 < card (dh ℓ)` also in
   MLP blocks (residual). All inside the paper's scope.
8. **`NoFurtherReductionAt … r`** (ReLU layers) holds the three parts with the number r = P − K; it
   does not itself say that r is the functional dimension (OneBlock files do).
9. Small: `layerNorm_rotation_read` asks γ_i ≠ 0; `lightning_rescaling` shows (λA, V/λ) ≠ (A, V), not
   a statement on "virtual weights"; `tanhExample_not_fix_first` treats `a` only;
   `productExample_…` do not state "functional dimension 1"; the Lipschitz constant of N_ε is
   `∃ K`, not 1/√ε; rotary network counts are private.

## Claims not covered by a Lean statement (of the parts named in the task)

- **(iii)/(iv) with a fixed bias on the scores without rotary embeddings** (ALiBi): no explicit
  reduction for `Arch.attentionPos` with K = 1 (rotary files allow a bias b, the plain ones do not).
- **ε = 0, explicit reductions with rotary embeddings or score biases:** none.
- **(i), rotary:** "exactly one such matrix" (uniqueness) is not stated; existence is.
- **"What Proposition 7 covers":** "Its functional dimension is 1" (x ↦ xab); "the outputs of a
  network of another architecture are locally Lipschitz in β if its layers are" as a general
  statement (only ReLU/ReLU²/ReGLU MLP networks, and analytic layers through analyticity); "A method
  may also choose the places of the fixed entries anew for every θ […] finitely many choices".
- **"What it leaves out":** "if the write of a layer vanishes, the read of the layer can be
  deleted"; the storage remark (digits). (Jumps and "infinitely sensitive": Lossless/Pieces.lean,
  not in my share.)
- **"Explicit parameters":** fixing `b` (symmetric case); "every matrix is UΣVᵀ […] Σ is a
  combination of diagonal matrices with entries ±1" (used in the proof, not stated); that a
  nonlinear map is needed (a consequence of the span statement, not stated).
- **BatchNorm:** per-layer affine maps; "which the reductions allow, and each change of basis
  removes d² parameters" for the folded network with biases (not in my files).
- **Tied readout:** "Without skips, L of the L+1 changes of basis are left."
- **Convolutional networks:** everything beyond the two commutation statements: the dimensions "d"
  and "d²" as dimensions, the ResNet / ConvNeXt / MobileNetV2 claims, "less than 0.1 percent",
  "2.5 percent", "BatchNorm does not change these counts".
- **ViT-B:** only the arithmetic; that a ViT-B has 25 hidden states, d − 1 = 767, 144 heads of width
  64 are inputs, and the link to the theorems (LayerNorm ⇒ d − 1) is in other files.
- **C.7, ReLU layers:** covered for the nine one-layer networks whose functional dimension Thm 9
  gives (ε > 0 or none). Nothing for part (iv) with these layers (the paper claims none).
- **C.9:** part (ii) covered. "Without the scales […] the construction fails" is not a statement.
- **C.9, constants:** the Lipschitz constant 1/√ε of N_ε and the explicit constant
  ‖D‖ C_L/(√ε t) are not stated (Lean: `∃ K`, `∃ C`).
- **C.1:** for my share (the proof of the proposition on the layers) nothing else is open: parts
  (i)–(iv) are now stated.

Sentences of the paper that the library has overtaken: "The choice of the matrices, the counts and
part (iv) are not formalized." (C.1), "This case is not formalized." (C.7, ReLU layers),
"part (ii) is not formalized." (C.9).

## Quotations in the headers

Differ:
1. `Lossless/ExplicitReach.lean`: "For the networks of Theorems 4 and 5 this is `Params - fd`, the
   largest number of entries that a lossless reduction can fix." — not in the paper (paper: "These
   are the numbers that Theorems 4 and 5 subtract from Params."). In the quote of (iv), "Consider
   the residual networks of Theorem 4, or the skipless networks in the cases of equality of
   Theorem 5." is dropped without a bracket.
2. `Lossless/ExplicitVariants.lean`: "With this scale, and with a sign for each column of `Q`, one
   more entry can be fixed" — paper: "With this scale and the sign of Q, one more entry can be
   fixed".
3. `Symmetry/OtherReads.lean`: "undoes only a rescaling of each channel, which gives `d`" — paper:
   "undoes only rescalings and permutations of the channels, which gives d_model" (and `d²` for
   d_model² in the sentence before).
4. `Lossless/Explicit.lean` (small): "(Figure 3)" after "without changing the function" and the
   rotary sentence between parts (i) and (ii) are dropped without a bracket; "Part (i):" etc. stand
   for the paper's "(i) Attention heads." etc.
5. `Lossless/Examples.lean` (small): the Cayley quotation is a fragment of a sentence ("such as the
   Cayley transform […] −1 and costs the solution of a linear system") set as a whole sentence.

Match: Tight, OneLayerRelu, ExplicitCount, ExplicitGated, ExplicitMlp, ExplicitRotary,
ExplicitReachZero, ExplicitVariants (rotary quotation), Examples (the other four), LimitsScaled,
OtherReads (tied readout, BatchNorm), LayerNormRotation (both).

## Second pass (changed and new statements only; nothing compiled, a library build was running)

The paper files in this folder are unchanged. No `sorry` in the ten files (grep). I did not check
that the new files compile.

| # | File | Statement | Verdict |
|---|---|---|---|
| 1 | Lossless/ExplicitReach.lean | `ReachesBound` (def), `reachesBound_of_card` | faithful. The new third clause is `∀ᵐ β, ∃ n X, ker (fderiv (β' ↦ evalBatch X (fill I c β')) β) = ⊥`: the paper's (iv) word for word ("full column rank on some batch"); the `funDim` clause is kept as a fourth. All 16 + 8 `reachesBound_…` inherit it. Difference 1 is closed. |
| 2 | Lossless/ExplicitVariants.lean | `IsLosslessReductionSameInputs` (def) | faithful: `inputsDefined θ' = inputsDefined θ` and equal outputs there, the paper's "defined at the same inputs and agree there". |
| 2 | | `IsLosslessReductionSameInputs.isLosslessReductionZero` | right (it implies the one-sided notion, for which the bound of part (i) is proved). |
| 2 | | 4 × `isLosslessReductionSameInputs_{skipless,residual}{Gated,Mlp}` | faithful. Same entries, values and ε = 0 as before. |
| 2 | Lossless/ExplicitReachZero.lean | `ReachesBoundZero` (def), 8 × `reachesBoundZero_…` | faithful with a remark: clause 1 is now the two-sided notion; clause 2 still counts with `funDim` (all batches), see 7. |
| 3 | Lossless/ExplicitRotary.lean | 4 × `reachesBound_residualRotary{Gated,Mlp}[_rmsNorm]` | faithful: one token `t` with `sees t t`, `sees t s₁`, `sees t s₂`, `pos t = pos s₁ + 1 = pos s₂ + 2`; no `AttentionOrMlp`, no `∀ t, sees t t`. `0 < m ℓ` is still asked in every block (harmless). Difference 2 is closed. |
| 4 | Symmetry/OtherReads.lean | `depthwise_commutes_iff` | faithful with a remark: G is a permutation times nonzero numbers iff some depthwise kernel (m, m') and some invertible M after it give `(hG)diag(m) + (h'G)diag(m') = (h diag(k) + h' diag(k')) M`. It asks that the quotients k'_i/k_i are pairwise different (a generic kernel; needed, the paper's sentence does not say it). `depthwise_undoes_iff` is now described as the case that keeps the order of the channels. |
| 4 | | `bijective_tied_families` | faithful: the families G_0, …, G_{L+1} of invertible matrices with G_0ᵀ G_{L+1} = I correspond one to one to the free G_0, …, G_L (networks of L + 1 ≥ 1 blocks). A parametrization, not a dimension count; a matrix statement, as `tied_iff`. |
| 4 | | `hiddenAffine`, `evalAffine` (defs), `exists_evalB_eq_evalAffine` | faithful: one affine map (a_ℓ, b_ℓ) per hidden state, also before the readout; folded into `diag(a_ℓ) W_read`, bias `b_ℓ W_read + b_read`, same embedding and writes. Difference 5 is closed. |
| 5 | Lossless/Examples.lean | `finrank_range_fderiv_productExample` | faithful: rank ≤ 1 on every batch and = 1 on the batch {1}, at (a, b) ≠ (0, 0) (at (0,0) the rank is 0; the paper's "Its functional dimension is 1" is at generic weights). |
| 6 | OneHot/SmallVocabulary.lean | `QuadricFree.eq_of_vecMul_eq` | right (helper). |
| 6 | | `ae_eq_of_vecMul_eq_attentionPos{Mlp,Gated}_of_card_le` | faithful to "With exactly d_model words, part (i) still holds": `card d ≤ card V`, χ = id, S = 0 or 1, first block an attention block, every token attends to itself, some token to another; for a.e. θ, at every h_ℓ with ℓ ≥ 1, `hG = hM` on all rows of all sequences of words gives G = M. Stronger than the paper: G need not be invertible, any position kernel and score bias. Part (iii) for d words is in OneHot/LaterStates.lean (`ae_orthogonal_of_rmsRow_zero_…`, with `card d ≤ card V`), not in this file; I saw the hypotheses, I did not review those statements. |
| 7 | Dimension/AdmissibleInputsZero.lean | `isOpen_inputsDefined` | right: for χ = rmsNorm 0 and analytic blocks, the inputs at which the network is defined form an open set, at fixed weights. |
| 7 | | `funDimAdm_eq_funDim_of_batch` | right (general lemma: a batch inside Ω_θ that attains `funDim` gives `funDimAdm = funDim`). |
| 7 | ResidualZero/DefinedInputs.lean | 4 × `ae_funDimAdm_attentionPos{Mlp,Gated}_{residual,skipless}_rmsNorm_zero` | faithful: for a.e. θ, the functional dimension over the inputs at which the network is defined (`funDimAdm … (inputsDefined …)`) equals `funDim`, under the hypotheses of the ε = 0 theorems (residual: one token sees itself and two others as `KernelAt` asks; skipless: every token sees itself, `AttentionOrMlp`). This is the paper's "the functional dimension is taken over these inputs". |
| 7 | EqualRows/MixedKinds.lean | `ae_funDimAdm_ofBlocks_rmsNorm_zero` | faithful: skipless, blocks of mixed kinds, ε = 0: `funDimAdm + (L+1)(d(d−1)/2 + 1) + layer symmetries = P` a.e., with every token attending to itself and one to another. |

Header quotations, second pass: ExplicitReach, ExplicitVariants and OtherReads now match the paper
(my quotation differences 1–3 are closed; OtherReads writes `d²`, `d` for d_model², d_model).
SmallVocabulary, DefinedInputs and AdmissibleInputsZero match. Unchanged small points: Explicit.lean
(dropped "(Figure 3)" and the rotary sentence), Examples.lean (Cayley fragment; the header still
hides "Its functional dimension is 1." behind "[…]" and does not name
`finrank_range_fderiv_productExample`).

What is still open after the second pass:

- **ε = 0, the count in `ReachesBoundZero`.** The eight `reachesBoundZero_…` are on
  `Arch.attentionMlp` / `Arch.attentionGated`; the comparison `funDimAdm = funDim` is stated for
  `Arch.attentionPosMlp` / `Arch.attentionPosGated` (which contain the plain networks as K = 1,
  b = 0, by `f_attentionPos_one_zero`, but as other terms) and for `Arch.ofBlocks`. So no statement
  says, for the very architectures of `ReachesBoundZero`, that the count is with the paper's
  functional dimension. The mathematics is covered; the two statements are not joined.
- Differences 4 (in part: `depthwise_undoes_iff` stays, now labelled), 6, 7, 8, 9 of the first pass
  are as before, and so is the list of claims not covered, minus: tied readout without skips,
  per-layer BatchNorm maps, "Its functional dimension is 1", the full-column-rank form of (iv),
  residual rotary hypotheses, the two-sided ε = 0 notion.
