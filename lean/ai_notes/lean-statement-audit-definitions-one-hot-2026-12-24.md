# The Lean statements on the definitions, one-hot inputs and mixed networks compared with the papers (24 December 2026)

The files are `OneHot/{Remarks, Readout, NormalForms}.lean`, `Dimension/{DefinitionForms, AdmissibleInputs, AdmissibleInputsZero}.lean`,
`Literature/TanhNetworks.lean`, `Residual/GlobalTanh.lean`, `EqualRows/MixedKinds.lean` and `OMinimal/Images.lean`. The papers are the
extended abstract (Appendices F and G, and "Global form for tanh layers" in Appendix B), the dimension paper
(Theorem 5.2, Appendix D, Lemma H.1) and the skips paper (Lemma A.24, Remark A.25). The comparison was made
on the drafts, and its findings were followed before publication: for `ε = 0` the values with the functional
dimension over the inputs at which the network is defined are in `ResidualZero/DefinedInputs.lean` and
`EqualRows/MixedKinds.lean`, the case of exactly `d_model` words is in `OneHot/SmallVocabulary.lean`, and the headers were
corrected.

## OneHot/Remarks.lean (checked)

| statement | verdict |
|---|---|
| `noFurtherReduction_oneHot` | faithful with a remark: conditional on `hr` (fd on one-hot inputs = r a.e.), any analytic `f`, `χ`; `hχ : AnalyticOnNhd χ univ` excludes RMSNorm with ε = 0, which the paper's sentence ("with identity skips ... these networks") includes via Thm G(iii). Only the upper-bound half of "the reductions are optimal" (that the reductions fix P − fd entries is elsewhere). |
| `exists_table_eq_suffix` | faithful ("they only replace the table E by another table, which the first attention layer could read directly"); the count "all their parameters are redundant" is not a statement. |
| `eval_oneHot_eq_evalTable`, `evalTable_mul` | faithful. |
| `ae_exists_evalTable_value_eq_one` | faithful with a remark: stated for `Arch.attention` (all L+1 blocks attention); the paper's networks have only the first layer attention and any layers after. Narrower than the paper. |
| `ae_orthogonal_of_norm_eq` | faithful (ε = 0, n_vocab ≥ d(d+1)/2, a.e. table, G not assumed invertible: slightly stronger). |
| `ae_surjective_normDeriv` | faithful with a remark: linearized form (derivative at G = I is onto, kernel of dimension d² − n_vocab); the manifold statement "solutions near the identity have dimension d² − n_vocab" is only in the docstring. Hypothesis `≤` where the paper has `<` (harmless: at equality both bullets agree). |
| `rmsRow_smul_vecMul_of_dotProduct_eq_one` | faithful (checked the algebra c⁻² = 1 + τ/(dε)). `hτ : 0 ≤ τ` superfluous for the identity. |
| `ae_exists_dotProduct_eq_one` | faithful; `Arch.attention` for all blocks (harmless, only h_1 enters). |
| `ae_exists_not_orthogonal` | faithful ("part (ii) can fail" with exactly d words). |

Paper vs library: the paper's file notes say "The remarks on the optimality and the choice of the reductions and on MLP layers are not formalized" and "The example with d_model words is not formalized"; Remarks.lean now states them. The paper text is out of date there.

## OneHot/Readout.lean (checked; no sorry)

All 24 public theorems (`exists_ae_funDimOneHot[Softmax]_attentionPos{Mlp,Gated}_{residual,skipless}[_rmsNorm[_zero]]_readout`): **faithful**.
- Quantifier order is `∃ V₀, ∀ dOut, d ≤ |dOut| → ∀ V, V₀ ≤ |V| → ∀ μ Haar, ∀ᵐ θ`: one bound for all numbers of outputs, chosen after T and the layers only (it may depend on ε, K, b, the mask: all fixed data of the architecture).
- Values agree with Thm G (one-hot) with paper-L = L+1: (i) d², d(d−1)/2; (ii) d² + (L+1)d², d² + (L+1)d(d−1)/2; (iii) d(d−1)/2+1 with skips (with `NonzeroOn`), and n_vocab + d(d−1)/2 + (L+1)(d(d−1)/2+1) for a.e. θ with `JoinedToEqualWords θ →`. Softmax: `d < |dOut|`, d more.
- Hypotheses = scope of App. A: `2 ≤ d`, first block attention with H·d_h = d, later blocks attention (total width ≥ d, more general than the paper's = d) or MLP with ≥ d hidden units, `∀ t, sees t t`, `KernelAt` (one token attends to two other tokens, possibly the same one: "some token attends to another token" of the scope; for rotary the two tokens before it). Nothing superfluous, nothing missing.
- Not vacuous: `nonempty_joinedToEqualWords_*` and `isOpen_joinedToEqualWords` (Theorem.lean) give positive measure for the set in (iii).

## OneHot/NormalForms.lean (3 statements; `sorry` at my first reading, full proofs at the end of my reading, statements unchanged except that `hd` was dropped from `ae_exists_chart_norm_eq`)

| statement | verdict |
|---|---|
| `exists_column_eq_zero_softmax` | faithful (any column `o`, any network; the form D + u1ᵀ is not in the statement, only: column zero, other matrices unchanged, same probabilities). True as stated. |
| `ae_exists_triangular_value_signed_words` | faithful with a remark: more general than the paper (any `Arch` with χ = rmsNorm 0, any d columns `cols` of the first read, no condition on n_vocab); upper triangular in `cols` (zeros for j < i), first entry of each word ±1, same function on all sequences and same h_1,…,h_L. I checked by hand that it is true for arbitrary `A.f` (E' = diag(s)EQ, read' = QᵀW). The count "as many entries as n_vocab + d(d−1)/2" is implicit. |
| `ae_exists_chart_norm_eq` | faithful (the manifold form of "the solutions near the identity have dimension d² − n_vocab"); `≤` where the paper has `<`. |

## Dimension/DefinitionForms.lean (checked; no sorry)

| statement | verdict |
|---|---|
| `fisherMatrix`, `FisherFinite`, `entryDeriv` | faithful to Def. Fisher information (Lebesgue measure on T → dIn → ℝ, entries (DᵀD)_{e,e'} p). |
| `funDim_eq_iff` ((i)⇔(ii)) | faithful with a remark: extra hypothesis `r ≤ P` (needed for ℕ-subtraction; in the paper r is any integer, and for r > P both sides are false). |
| `rank_fisherMatrix` ((iii)) | faithful; p continuous, ≥ 0, positive on a nonempty open set, integrals finite; ∫p = 1 is not assumed (more general). Stated as rank = fd, which gives (i)⇔(iii). |
| `exists_batch_card_le_funDim` | faithful with a remark: the Lean batch may be empty (n = 0); the paper's Def. Batch has n ≥ 1, so the paper's "batch of at most fd(θ) inputs" is literally false where fd(θ) = 0 (e.g. θ = 0). Paper nit, Lean is right. |
| `funDimMax`, `funDim_le_funDimMax`, `exists_funDim_eq_funDimMax` | faithful (Def. fd_max, "both maxima exist"). |
| `eventually_funDim_ge` (a), `isClosed_funDim_lt`, `measure_funDim_lt_eq_zero` (b), `funDim_eq_funDimMax_iff` (c) | faithful; (b) for every additive Haar μ. |
| `exists_chart_of_funDim_eq_max` (d) | faithful with a remark: the chart is C¹ (`ContDiffOn ℝ 1`), the docstring says "smooth"; the paper says "submanifold" without a class (its proof gives analytic). Content is right: U = φ.source, F_X(U) = g(open set of ℝ^r) with g a C¹ embedding with injective derivative, and {θ' ∈ U : F_θ' = F_θ} = {(φ θ').1 = 0}. |

All for any `Arch` with analytic `f ℓ` and analytic `χ` and any stream matrices S: this is the setting of F.1 (χ = id or N_ε, ε > 0).

## Dimension/AdmissibleInputs.lean (checked; no sorry)

| statement | verdict |
|---|---|
| `SmoothInputs`, `funDimAdm`, `flatAdm`, `fisherMatrixAdm`, `FisherFiniteAdm` | faithful to Defs. 28–32 and the paragraph after Def. 32 (abstract Ω_θ; integral over Ω_θ). `funDimAdm` is defined for every θ (0 if Ω_θ = ∅); the paper defines fd on Θ only. `fd_max` over Θ is not defined in Lean (it is not used in Lemma 33). |
| `admissibleMlp`, `admissibleGated` | faithful: pre-activation = χ(h_{ℓ−1})·(read column of the hidden unit), resp. the gate column; all ℓ, t, i; any skips; attention layers allowed. |
| `smoothInputs_relu`, `_reluSq`, `_reglu` (and the `_admissibleMlp/_Gated[_of_isOpen]`, `smoothInputs_of_isOpen` forms) | faithful to "The set Ω_θ is open, and an input admissible at θ is admissible at every θ' near θ. Near such a pair ... F is real-analytic": joint openness and joint analyticity; for analytic χ (id, N_ε with ε > 0). |
| `funDimAdm_eq_iff` | faithful with the remark `r ≤ P`; no `θ ∈ Θ` needed (stronger). |
| `rank_fisherMatrixAdm` | faithful (p continuous, positive everywhere; ∫p = 1 not assumed). |
| `exists_admissible_batch_card_le_funDimAdm`, `exists_jacobianRank_eq_funDimAdm` | faithful (empty batch allowed, as above). |
| `eventually_funDimAdm_ge` | faithful: `(Ω θ).Nonempty` is θ ∈ Θ; conclusion θ' ∈ Θ and fd(θ') ≥ fd(θ). |
| `analyticAt_relu_of_ne_zero` | fine. |
| `linearModel_at_zero` | faithful to the example of F.1 (derivative zero at every input; every neighbourhood of (0,0) gives all small M). "fd_F(0,0) = 0" is not stated with `funDim` (the model is not an `Arch`), it follows. |

## Literature/TanhNetworks.lean (checked)

`VlacicBolcskeiTanh`: **faithful; it claims no more than their Proposition 2 (class 𝒩_G) together with their Lemma 1.**
- Translation to a GFNN (their Def. 3): V = I ⊔ U, an edge where the entry of `ωIn`/`ω` is nonzero (weights in ℝ∖{0}), acyclic by `lvl`, no self-loop, V_in = In(G) = I exactly (`parent`: no hidden node is parentless; inputs have no incoming edge), I finite and nonempty, input nodes without outgoing edges allowed (as they allow), both networks on the same I and the same D.
- Output nodes: V_out ⊂ V∖V_in is taken as the nodes with a nonzero output scalar, so Def. 5 (ii) holds by construction; Def. 5 (i) is the first half of `Regular`. `output` = λ^(r) + Σ_w λ_w^(r)⟨w⟩ (Def. 4); no direct input→output term, as in their definition. Biases: any reals (0 included, as in theirs; `GlobalTanh` uses 0). Constant terms: `c`, any reals, kept by `IsoUpToSigns` (their λ^(r)' = λ^(r)).
- Irreducible: the second half of `Regular` is the condition of their Lemma 1 (same parents and weights/biases equal up to one sign ⇔ all entries equal up to s, since non-edges are 0). So the Lean hypothesis follows from Prop. 2 **and the "if" direction of Lemma 1** (the header says so).
- `IsoUpToSigns` = their ∼_± (signs on non-input nodes only, π fixes the inputs; E' = π(E) and V_out' = π(V_out) are encoded by the equalities for all pairs).
- No hidden node (U = ∅): if U' = ∅ too the statement is true outright (c = c'); otherwise it is what Prop. 2 says for the depth-0 network, which is in 𝒩_G by their definitions. D = 0: `Regular` forces U = U' = ∅, the statement is true outright; no dependence on their convention for ℕ.
- Numbers in the header (arXiv v2 source, global counters): Definition 3 (GFNNs), 4 (Output maps), 5 (Non-degeneracy), 7 (Identifiability, ∼_± in the text after it), Lemma 1, Proposition 2: **all correct**. Journal data agree with refs.bib (Adv. Math. 376 (2021) 107485). Their own text has a typo in ∼_± ("V_out' = {π(v) : v ∈ V}"); Lean has the intended V_out.

## Residual/GlobalTanh.lean (checked; the file now has full proofs, 873 lines, no sorry)

| statement | verdict |
|---|---|
| `ae_global_tanh_residual` | faithful: ∃ 𝒢 of full measure (∀ᵐ ∂μ, μ Haar), any two θ, θ' ∈ 𝒢 with the same function differ by one G ∈ GL_d at all hidden states and by a permutation and signs per layer. "Two generic parameters" = two points of one full-measure set. Hypotheses weaker than the paper's scope (d ≥ 1, any hidden widths, any L). Conditional on `hVB`. |
| `ae_global_tanh_skipless` | faithful with a remark: one G_ℓ per hidden state (E·G_0, G_ℓ⁻¹·read, write·G_{ℓ+1}, G_L⁻¹·D), needs d_hidden ≥ d (scope of the paper). `hL : 0 < L` is superfluous for the truth of the statement (L = 0 is the factorization of ED) but harmless. |

Not vacuous as long as `VlacicBolcskeiTanh` is true, which it is by their paper (above); 𝒢 has full measure, so it is not a trivial witness.

## OneHot/Remarks.lean, the two additions (added after the first reading)

| statement | verdict |
|---|---|
| `ae_exists_evalTable_columns_eq_one` | faithful: any `Arch` with L+1 blocks, any d columns `q` of the first read, row-wise χ, a.e. θ (Haar): a table N and a first read R whose columns `q` are the identity, same function on all sequences. Covers the paper's networks (first layer attention, any layers after); the earlier remark is settled. |
| `IsLosslessReductionOneHotZero`, `noFurtherReduction_oneHot_zero` | faithful to "Proposition 7 also holds for ε = 0" (App. C.7, "The case ε = 0": same function = defined at the same inputs and agreeing there) on the sequences of words, identity skips (S = 1): the reduced weights θ' must have no zero row on the sequences (`NonzeroOn`), `hr` has the form of the conclusion of Thm 35 (iii) with skips (`NonzeroOn ∧ fd = r` a.e.). In (ii) the set B plays the role of "the β for which the function is defined". Conditional on `hr`, as the ε > 0 form. |

## EqualRows/MixedKinds.lean against Theorem 5.2 of the dimension paper (checked; no sorry)

Read: Sections 2 and 5 of the dimension paper, Appendix D up to the reduction to one step (Theorem D "Any depth, in general").

| item | verdict |
|---|---|
| `BlockSpec` (attention H d_h, tanh, gelu, swiglu, geglu), `.r`, `.w`, `.f` | faithful: the five kinds of Theorem 5.2; the maps are those of `Arch.attention`, `Arch.mlp`, `Arch.gated` (gate column `inl`, value column `inr`; SiLU gate for SwiGLU, GELU gate for GeGLU); attention without position kernel or bias (the blocks of Section 2). |
| `Arch.ofBlocks` | faithful: every block its own kind and widths, one χ, one mask. |
| `Wide` | faithful, weaker than the scope: heads of width ≤ d and total width ≥ d (Theorem D; Section 2 has H·d_h = d), MLP blocks with ≥ d hidden units. |
| `sym` | faithful: 2·H·d_h² per attention block, the number of hidden units for SwiGLU/GeGLU, 0 for tanh/GELU ("Here s is ..."). |
| `ae_funDim_add_le_ofBlocks`, `_rmsNorm`, `_rmsNorm_zero` | faithful to the upper bound (Thm 4.x and App. D.1): fd + (L+1)·dim G + Σ sym ≤ P a.e., dim G = d², d(d−1)/2, d(d−1)/2+1; any mask; `d ≤ d_in`; no `d_out` condition. `_rmsNorm` holds for every real ε (also ε ≤ 0), which is more than the paper says and true. |
| `ae_funDim_ofBlocks`, `_rmsNorm` (ε > 0), `_rmsNorm_zero` | faithful: `∀ᵐ θ ∂μ` (Haar), fd + (L+1)·dim G + Σ sym = P, with `2 ≤ d ≤ d_in, d_out`, `Wide`, every token sees itself, some token t₂ sees another token t₁ (the conditions of Theorem D, which hold for the masks of Theorem 5.2 on ≥ 2 tokens). |

Remarks.
1. ε = 0: the statements are about `funDim` of Lean's total network (N_0(0) = 0). The paper's fd at ε = 0 is over the inputs at which the network is defined. For networks with MLP blocks of one kind the library has the batch forms (`exists_ae_exists_batch_…`, EqualRows/Theorem.lean); for mixed kinds there is none, and no theorem states the value with `funDimAdm … (inputsDefined …)`. The upper bound transfers (admissible batches are batches); the lower bound in the paper's sense is not stated for mixed kinds.
2. Superfluous for networks without attention blocks: `hrefl` and the two tokens t₁ ≠ t₂ are required also when every block is an MLP block, so T = 1 is not covered here for mixed MLP kinds (Theorem 5.2 asks for two tokens only where attention blocks act).
3. Not vacuous (any κ, L ≥ 0; the hypotheses are satisfiable, e.g. no mask on two tokens).

## Dimension/AdmissibleInputsZero.lean against Lemma H.1 (dimension paper) and the paragraph on ε = 0 (App. B of the extended abstract) (checked; no sorry)

| statement | verdict |
|---|---|
| `smoothInputs_inputsDefined` | faithful: for χ = N_0, analytic blocks, any skips, Ω_θ = `inputsDefined` (no zero row in h_0, …, h_L) is jointly open and the output is analytic there. With `Dimension/AdmissibleInputs.lean` this gives Lemma H.1 (i), (ii) first sentence, (iv) "p > 0 everywhere" for the second bullet of "The batches" (ε = 0). |
| `smoothInputs_admissibleMlp_zero`, `_admissibleGated_zero`, `smoothInputs_relu_zero`, `_reluSq_zero`, `_reglu_zero` | faithful: ε = 0 together with ReLU/ReLU²/ReGLU blocks (inputs defined ∩ no kink), with attention blocks allowed. |

Remarks.
1. Lemma H.1 (i) says "a batch of at most P inputs"; Lean gives at most fd(θ) ≤ P (stronger). (ii) second sentence and (iii) (analytic case) are `DefinitionForms.lean` (b), (d); H.1 (iii) assumes "fd constant near θ", which is `fd = fd_max` by (c).
2. `eventually_funDimAdm_ge` needs `(Ω θ).Nonempty`; for ε = 0 the paper's (ii) has no such condition, and without it the inequality is trivial (fd(θ) = 0), so nothing is lost; only "θ' ∈ Θ" needs it.
3. Gap, as above: these files give the *forms* of the functional dimension over the defined inputs; no statement in the library gives its *value* as `funDimAdm A S (inputsDefined A S) θ = …` (the theorems for ε = 0 use `funDim` of the total network, plus batch forms for some networks). The sentence "the functional dimension is taken over these inputs" is therefore matched by a definition, and the theorems of the paper for ε = 0 are matched in this sense only through the batch forms.
4. Header: "The skips paper (Lemma G.1) and the dimension paper (Lemma H.1)": both numbers are right (app:fd is Appendix G there and H here, first numbered statement). The quotation of the extended abstract matches.

## OMinimal/Images.lean against Lemma A.24 and Remark A.25 of the skips paper (checked; no `sorry` in the file as I read it)

| statement | verdict |
|---|---|
| `ae_rank_eq_of_analytic` | faithful to (i), first half: `∀ᵐ θ` for Lebesgue measure on ℝ^p; ρ "the largest rank" is given as a point θ₀ of rank ρ and the bound ρ at every point. Definability is not needed and not assumed. |
| `dim_range_eq_of_analytic` | faithful to (i), second half: for any o-minimal structure `M` on the real field (`OMinimalStructure`: boolean operations, products, projections, diagonals, <, +, ·, and the tameness axiom), H definable = every entry a definable function, `M.dim (range H) = ρ` with the dimension of Definition "Cells and dimension" (largest d-cell, ⊥ for the empty set). |
| `ae_notMem_of_dim_lt` | faithful to (ii): C definable, `M.dim C < ρ`, then `∀ᵐ θ, H θ ∉ C`. |
| `closure_range_sin_sqrt_two` | faithful: closure of the curve = [−1, 1]². |
| `volume_range_sin_sqrt_two` | extra (the curve has measure zero); not a sentence of the remark, consistent with it. |
| `closure_range_tanh_sqrt_two` | faithful: closure = curve ∪ {(1, 1), (−1, −1)}; "tends to (1,1) and (−1,−1) as β → ±∞" is in private lemmas only. |

Not vacuous: `semialgebraicStructure : OMinimalStructure` exists. Numbers: Lemma A.24 and Remark A.25 agree with a count of the numbered statements of Appendix A (one counter per section). Quotations match (ellipsis in brackets in the remark).
Not stated from Remark A.25: "Every map x ↦ a_1x_1 + a_2x_2 with |a_1| ≤ 1 and |a_2| ≤ 1 is a pointwise limit of this family", and "a family of functional dimension 1 has among its limits a family of functional dimension 2" (both follow from the closure statement, neither is a Lean statement).

---

# Summary

## Differences, ordered by weight

No statement differs from the paper in a way that makes it wrong or vacuous. In order of weight:

1. **ε = 0, the functional dimension "over these inputs" has no value statement.** `Dimension/AdmissibleInputs(Zero).lean` define `funDimAdm … (inputsDefined …)` and prove its forms, but every theorem that gives a value for ε = 0 (`MixedKinds`, `EqualRows`, `ResidualZero`, one-hot (iii)) is about `funDim`/`funDimOneHot` of Lean's total network (N_0(0) = 0). Bridges exist as batch forms for networks with MLP blocks of one kind, and as `NonzeroOn`/`JoinedToEqualWords` in the one-hot theorems; for `MixedKinds` (ε = 0) there is none.
2. **`VlacicBolcskeiTanh` rests on their Proposition 2 and the "if" direction of their Lemma 1** (irreducibility for tanh), not on Proposition 2 alone. The header says so; the two theorems of `GlobalTanh.lean` are conditional on this hypothesis.
3. **Prop. 36 (i) with exactly d_model words** ("parts (i) and (iii) still hold"): (iii) is covered for n_vocab ≥ d, (i) only for n_vocab ≥ d + 1 (`ae_eq_of_vecMul_eq_*`).
4. `MixedKinds`: two tokens and the mask conditions are required also for networks without attention blocks (T = 1 not covered there).
5. `ae_surjective_normDeriv` is the linearized form; the manifold form is `ae_exists_chart_norm_eq` (NormalForms). Both have `≤` where the paper has `<`.
6. `exists_chart_of_funDim_eq_max` and `ae_exists_chart_norm_eq`: charts of class C¹; the docstring of the first says "smooth".
7. `funDim_eq_iff`, `funDimAdm_eq_iff`: extra hypothesis `r ≤ P` (ℕ-subtraction).
8. Batches may be empty in Lean (n = 0); the paper's Def. 19 has n ≥ 1, which makes its own "batch of at most fd(θ) inputs" false where fd(θ) = 0. A nit in the paper.
9. `ae_global_tanh_skipless`: `0 < L` superfluous. `rmsRow_smul_vecMul_of_dotProduct_eq_one`: `0 ≤ τ` superfluous. `ae_exists_evalTable_value_eq_one`, `ae_exists_dotProduct_eq_one`, `ae_exists_not_orthogonal`: stated for `Arch.attention` at all blocks (the first is now also there for any architecture, `ae_exists_evalTable_columns_eq_one`).
10. Paper text out of date against the library: the file notes of App. G say "The remarks on the optimality and the choice of the reductions and on MLP layers are not formalized" and "The example with d_model words is not formalized"; `Remarks.lean` and `NormalForms.lean` state them. `STATEMENTS.md` (after the one-hot rows) says the same two remarks "are not stated here" and has no rows for Remarks, NormalForms, Readout, DefinitionForms, AdmissibleInputs(Zero), GlobalTanh, TanhNetworks.

"Almost all" is `∀ᵐ … ∂μ` with `[μ.IsAddHaarMeasure]` in every statement of my share (Lebesgue `volume` on ℝ^p in `OMinimal/Images.lean`; `GlobalTanh`: a set 𝒢 with `∀ᵐ θ ∂μ, θ ∈ 𝒢`).

## Claims of App. F, App. G and "Global form for tanh layers" without a Lean statement

App. G:
- Prop. 36 (i) for exactly d_model words (see 3 above).
- "So under pre-RMSNorm the skips add d(d+1)/2 dimensions more than the L·d(d−1)/2 of Cor. 6" (a difference of two values of Thm 35; no statement of the gain on one-hot inputs).
- "The condition on the path in (iii) holds, for example, when the word vectors are close enough to each other and no hidden state has a zero row when they are equal": the library has the convex-hull form `HullNonzero.joinedToEqualWords`, not this one.
- "A change of basis G at h_0 preserves the function if it keeps the norm of every normalized word vector χ(e)" (ε = 0, without skips): used inside the upper bounds, no public statement of its own.
- "So all their parameters are redundant" (MLP layers before the first attention layer) as a count; the table replacement is `exists_table_eq_suffix`.
- "the reductions of App. B are optimal": the bound is `noFurtherReduction_oneHot[_zero]` (conditional on the value); that the reductions fix P − fd entries on one-hot inputs is not a statement of its own (it is on real inputs, in `Lossless/`).
- The arithmetic "with the 50,257 words of GPT-2 the first case is d_model ≤ 316".

App. F:
- F.1: "F(θ, x) is real-analytic in (θ, x)" jointly: only private (`analyticOnNhd_eval_joint_dfm`); public is analyticity in θ.
- F.1, proof of (d): the fibre is connected and its tangent space at θ' is 𝒦(θ') (not in the statement of the lemma either).
- F.1: I_p(θ) is the Fisher information matrix of the regression model y = F(θ, x) + ξ.
- F.2: Θ and fd_max over Θ as objects; the lemma does not use them.
- F.2/ε = 0: the value of the functional dimension over the admissible/defined inputs (see 1 above).

"Global form for tanh layers": both sentences with a conclusion are stated (`ae_global_tanh_residual`, `ae_global_tanh_skipless`), conditional on the cited proposition. The intermediate claims (g bounded ⇒ same ED and same g; the products have no zero entry and no two columns equal up to sign at generic weights) are private lemmas. Nothing else is open.

Skips paper, Remark A.25: the two sentences on pointwise limits (see the table of `OMinimal/Images.lean`).

## Quotations in the headers that differ from the text

1. `OneHot/Readout.lean`: "… so the rows of `χ(h_L)` on all sequences span `ℝ^{d_model}`"; the paper has ℝ^{1×d_model}.
2. `Dimension/DefinitionForms.lean`: "(b) The set `Z = {θ' : fd(θ') < fd_max}` is closed and has measure zero"; the paper has "(b) The set Z is closed and has measure zero", with Z defined in the first sentence of the lemma.
3. `Dimension/DefinitionForms.lean`: "(d) … let `X` be a batch on which `DF_X(θ)` has rank `fd(θ)`"; the paper has "a batch of n inputs on which" (words dropped without brackets).
4. `Dimension/AdmissibleInputs.lean`: "Let `p` be a continuous probability density that is positive everywhere …"; the paper's sentence is "Let θ ∈ Θ, let r be an integer, and let p be a continuous probability density …" (beginning changed without brackets).
5. Minor, quotations that stop before the end of the sentence: `AdmissibleInputs.lean` "… for some token `t`" (paper: "for some token t ∈ {1, …, T}"); `Residual/GlobalTanh.lean` "… gives one change of basis at each hidden state." (paper continues ": a global form of the equality of Theorem 5 for tanh layers").

All other quotations match, with brackets where words are left out or replaced: `Remarks.lean` (5 items), `NormalForms.lean` (3), `Readout.lean` (statement of the theorem), `DefinitionForms.lean` (forms (i)–(iii), "Moreover …", (a), (c)), `AdmissibleInputs.lean` (the other 5), `AdmissibleInputsZero.lean`, `TanhNetworks.lean` (the paper and Vlačić–Bölcskei Prop. 2), `MixedKinds.lean` (Theorem 5.2 and "Here s is …"), `OMinimal/Images.lean` (Lemma A.24, Remark A.25).
