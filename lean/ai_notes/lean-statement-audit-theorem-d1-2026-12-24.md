# The Lean statements on Theorem D.1, Corollary 5.3 and the lemma "Free variables" compared with the papers (24 December 2026)

"D" is the dimension paper, "E" the extended abstract. The files are `EqualRows/{StepRMS, GoodRMS, TheoremRMS, DataMlpRMS,
DataGatedRMS, GenericUnits}.lean`, `PositionDepth/{DataAttentionRMS, FreeFamiliesMask, FreeFamiliesRMS, FreeVariables, MixedSpec,
MixedUpper, MixedTheorem, MixedOrbit, MixedIdentifiable}.lean`, and for comparison the older files for the cases (n) and (0). The paper
parts are Theorem 5.2, Corollary 5.3, Appendix B and Appendix D of D, and Appendix C.3 of E. The proofs were not
read. The comparison has three rounds. The first was made before the files `Mixed*.lean` and `FreeVariables.lean` were
written; its findings led to them, to the stronger form of `FreeFamily.free`, and to corrections in the headers and
in the index. The second and the third round judge the result. The check files that the text names are Lean files
of the reader that apply the theorems to small networks; they are not in the repository.

## Table

Verdict: how the Lean statement stands to the paper's. "same" allows a more general frame (an index type in place of a number, a block given up to the names of its columns).

### A. Appendix D of the dimension paper

| Lean name | Place in the paper | Verdict | Why |
|---|---|---|---|
| `GoodAt`, with `FlatAt`, `flatLHS`, `NonzeroFrom`, `Rad0` (`EqualRows/Good.lean`) | D Appendix D.2, "Good weights", (G1) to (G3) and the space `F_k(v)` | different in form, a stronger notion | (G1) is asked in all three cases (the paper: only in the case (0)); the number of (G3) is a parameter `r`, not `(L−k+1) dim G + s_{>k}`; (G2) and the identity of `F_k(v)` are those of the paper. |
| `goodAt_last_rmsNorm` (`EqualRows/StepRMS.lean`) | D Lemma D.2 (i), case (+) | stronger | Good at every row `v ≠ 0`, with (G1); number `d(d−1)/2 = dim G`. `2 ≤ d` is asked and not used. |
| `ae_finrank_le_funDim_of_goodAt_rmsNorm` | D Lemma D.2 (ii), case (+) | same | `P ≤ fd + r` at almost every parameter, for any analytic blocks and `d_in ≥ d`; `r` is the number of "good at 0". `2 ≤ d` is asked and not used. |
| `FreeCountRMS` | D Appendix D.3, "The plan of the step" (the count with free variables) | same content; no statement of the paper | "The derivative of the output is a function of the output on a dense open set" gives `ẇ = out Z'`, with `Z'` linear, and the directions with `Z' = 0` in a space of dimension at most `N`. |
| `BlockDataRMS` | D Appendix D.3, the set-up before Lemma D.4 and the plan of the step | same content; no statement of the paper | `v`, `B`, `W`, weights depending on `λ`, a free family, output and derivative as polynomials in `λ`, `1/λ`; outputs in `O` and with an open set of values; one point for (G2); the count for some `λ > 0` (the paper: `λ = 1`). |
| `GoodAt.exists_setBlock_rmsNorm` | D Proposition D.3, case (+), for any block with `BlockDataRMS` | same | Same quantifiers: for all good later weights there are weights of the block and a row. Number `r + N`. `2 ≤ d` and `Nonempty T` are asked and not used. |
| `nonempty_blockDataRMS_attentionPos` (`PositionDepth/DataAttentionRMS.lean`) | D Appendix D.4 and D.6, attention, case (+) | same for the kernels of the paper; more general | A kernel `K(t,s)` for every pair of tokens in the place of `R^{t−s}`, any bias; `d_h ≤ d ≤ H d_h`; every token attends to itself; `N = d(d−1)/2 + H (dim commutant(R) + d_h²)`. |
| `nonempty_blockDataRMS_tanh`, `nonempty_blockDataRMS_gelu` (`EqualRows/DataMlpRMS.lean`) | D Appendix D.5 and D.6, case (+) | same | At least `d ≥ 2` hidden units, any nonempty set of tokens, every `v' ≠ 0`; `N = d(d−1)/2`. |
| `nonempty_blockDataRMS_swiglu`, `nonempty_blockDataRMS_geglu` (`EqualRows/DataGatedRMS.lean`) | the same | same | `N = d(d−1)/2 + d_hidden`. |
| `GoodAt.exists_setBlock_attentionPos_rmsNorm` (`EqualRows/GoodRMS.lean`) | D Proposition D.3, case (+), attention block under the conditions of Theorem D.1 | same; more general in the kernel | The number grows by `d(d−1)/2 + H (r_R + d_h²)`, the paper's. |
| `GoodAt.exists_setBlock_tanh_rmsNorm`, `GoodAt.exists_setBlock_gelu_rmsNorm` | D Proposition D.3, case (+), `tanh` and GELU blocks | same | The number grows by `d(d−1)/2`. |
| `GoodAt.exists_setBlock_swiglu_rmsNorm`, `GoodAt.exists_setBlock_geglu_rmsNorm` | D Proposition D.3, case (+), SwiGLU and GeGLU blocks | same | The number grows by `d(d−1)/2 + d_hidden`. |
| `exists_goodAt_zero_rmsNorm` (`EqualRows/TheoremRMS.lean`) | D, the sentence after Proposition D.3 ("the step, applied for `k = L−1` down to `0`") | same | Some `θ` is good at `0` with `(L+1) d(d−1)/2 + ∑ s_ℓ`; uses the general step and `BlockDataRMS`, not the theorems of `GoodRMS.lean`. |
| `ae_funDim_ofBlocks_rmsNorm_of_goodAt` | D Theorem 5.2, case (+) | stronger in widths and masks; weaker in one corner | Heads `d_h ≤ d ≤ H d_h` and any mask with the two conditions; but two different tokens are asked also when no block is an attention block (finding 1). Same hypotheses and conclusion as `ae_funDim_ofBlocks_rmsNorm`. |
| `goodAt_last` (`EqualRows/Good.lean`) | D Lemma D.2 (i), cases (n) and (0) | stronger | Every row `v ≠ 0`; number `d²`, `d(d−1)/2 + 1`. |
| `ae_finrank_le_funDim_of_goodAt` (`EqualRows/Rank.lean`) | D Lemma D.2 (ii), case (n) | same | As in the case (+). |
| `ae_finrank_le_funDim_of_goodAt_zero`, `exists_ae_exists_batch_of_goodAt_zero` | D Lemma D.2 (ii), case (0) | different in form | One more hypothesis, `KeepsEqualRows` for every block (the paper proves it inside for its blocks); the first is on `funDim` of the total network, the second is the paper's batch near `x_0`. |
| `GoodAt.exists_setBlock`, `BlockData`, `FreeCount`, `exists_goodAt_zero` (`EqualRows/Step.lean`) | D Proposition D.3, cases (n) and (0) | same (statements read for comparison only) | The case (+) files are their twins: same fields, `N_ε` in the place of `chi0 z`, `Rad = {0}`. |

### B. The lemma "Free variables" (E Appendix C.3; D Lemma D.4)

| Lean name | Place in the paper | Verdict | Why |
|---|---|---|---|
| `FreeFamily` (`EqualRows/FreeFamily.lean`) | part (i), as a property of a family `w_λ` | weaker in form | The hypothesis is "for all large `λ`, for all `h¹, …, h^m ∈ B`": one threshold for all hidden states (finding 4). It is what part (ii) and (G2) use. |
| `FreeFamily.exists_finrank_iInf_ker_le` | part (ii) | same, a little stronger | Any `λ₁ > 0` in the place of `1`; at the same `λ` a second expression stays nonzero (used for (G2)). |
| `freeFamily_tanh`, `freeFamily_sigmoid` (`EqualRows/FreeUnits.lean`) | part (i), `tanh` and SwiGLU, cases (n) and (0) | same | `B` any open set without zero rows on which all `n c_j ≥ δ > 0`; `W` any connected open set around the limit; reads with columns independent over `ℚ`. |
| `freeFamily_gauss` | part (i), GELU and GeGLU, cases (n) and (0) | same | The condition on the reads is the paper's for the case (0), asked in both cases (finding 11). |
| `freeFamily_tanh_rmsNorm`, `freeFamily_sigmoid_rmsNorm`, `freeFamily_gauss_rmsNorm` (`PositionDepth/FreeFamiliesRMS.lean`) | part (i), MLP layers, case (+) | same | The families of the case (n) at `N_ε(h)`. |
| `FreeFamily.comp_of_leftInverse` | no statement of the paper | – | A change of the hidden states by an analytic chart keeps a family free. |
| `freeFamily_pairWeights_rmsNorm` | part (i), attention, case (+), masks in which every token attends to itself | same for these masks | One matrix `Γ_i(t,s)` for every pair of tokens and a bias: rotary embeddings and position biases are cases. |
| `RefPairs`, `freeFamily_pairWeights_ref`, `freeFamily_pairWeights_ref_rmsNorm` (`PositionDepth/FreeFamiliesMask.lean`) | part (i), attention, every mask, the three cases | same | Free variables: the weights of the allowed pairs other than one reference pair per token; a token that attends to no token has no free variable. `W` is a ball of radius 2, which is bounded, convex, open and contains all attention weights. The condition on `Γ` is asked at all pairs of different tokens (finding 6). |
| `ae_linearIndependent_columns` (`EqualRows/GenericUnits.lean`) | "a rational relation between the columns `c_j` … for almost all `c_j` there is none" | same | Needs `d ≥ 1`. |
| `ae_no_combination_vecMulVec` | "a rational combination of the matrices `c_j c_j^⊤` that is zero or … a multiple of `I`" | same | Needs `d ≥ 2`; it is false for `d = 1` (checked in Lean). |
| `ae_linearIndependent_kernelProd` (`PositionDepth/GenericWeights.lean`; statement read, not in the list) | "for almost all queries and keys there is none" | same for the kernels of the paper | Hypothesis: `K(t,s) ≠ 0` for all different tokens, `d ≥ 2`, heads of positive width. |

## Answers to the questions

**1. Same objects, quantifiers, hypotheses.** Yes for every statement, with the differences of the table. No conclusion is weaker than the paper's except in the corner of finding 1. Hypotheses that the paper does not have: (G1) in the cases (n) and (+); analyticity of all blocks in the step (only the later ones matter); `K(t',s') ≠ 0` at all different tokens; `KeepsEqualRows` in the end for `ε = 0`. All hold for the networks of the paper. No hypothesis of the paper is missing in Lean. Nothing was found that the paper needs and does not state.

**2. Unsatisfiable hypotheses, vacuous conclusions.** None found.
- a check file (`GoodRMS`) proves, for `d = 2`, the smallest allowed: the `tanh`, GELU, SwiGLU and GeGLU steps for one block with two hidden units on one token; the attention step without rotary embeddings on two tokens, for any mask in which every token sees itself and the second sees the first (stated for a causal mask and for no mask), two heads of width 1, any bias; the attention step with rotary embeddings (standard angle, one head of width 2) on three tokens with a causal mask. In each, "good after the block" comes from `goodAt_last_rmsNorm` with the readout `1`. A network with a SwiGLU block and then a GELU block shows that the conclusion of one step is the hypothesis of the next, and `ae_finrank_le_funDim_of_goodAt_rmsNorm` then gives `P ≤ fd + (L+1)·1 + 2`.
- The conclusions are not true for a trivial reason: `fderiv` of a map that is not differentiable is `0` in Mathlib, which makes (G2) and (G3) harder to satisfy, not easier; and the number of (G3) summed over the blocks equals the upper bound, which `ae_funDim_ofBlocks_rmsNorm_of_goodAt` uses.
- Degenerate cases. `d = 0, 1`: excluded by `2 ≤ d` in every step for a kind of block and in every free family. One token: allowed for the four MLP steps; excluded for attention by `s₁ ≠ t`. No hidden unit, no head, heads of width 0: excluded by the widths with `d ≥ 2`. No block (`L = 0`): the two ends still hold and say `P ≤ fd + d(d−1)/2`. Empty sets of hidden states, of hidden units or of heads in the free families: the property then says nothing false (no free variable).

**3. Attention: `t`, `s₁`, `s₂`, `R`, `K`.**
- (a) Without rotary embeddings `K = 1`, `R = 1`, and `s₁ = s₂` is allowed, since `R = R²`. So two tokens are enough, with a causal mask (`t` the second token) and with no mask. Checked in a check file (`GoodRMS`) (`reader_attention`).
- (b) With rotary embeddings `K(t,s) = R^{pos t − pos s}`; `s₁`, `s₂` are the tokens one and two positions before `t`, and `R` is the rotation by one position. `R ≠ R²`, so `s₁ ≠ s₂`: three tokens. Checked (`reader_rotary`); the number added is `1 + (2 + 4)`, that is `d(d−1)/2 + H(d_h + d_h²)`.
- The paper states the same: "at least two tokens, or three with rotary embeddings" (D, after Theorem D.1), and E does "not prove a count for rotary embeddings on sequences of two tokens". Lean cannot give two tokens with rotary embeddings either.
- Any invertible `R` is allowed, as in the paper; the kernel need not be a rotation.

**4. The number added to `r`.** It is the paper's in every step: `d(d−1)/2` at the readout; `d(d−1)/2` for `tanh` and GELU; `d(d−1)/2 + d_hidden` for SwiGLU and GeGLU; `d(d−1)/2 + H (r_R + d_h²)` for attention, with `r_R` the dimension of the commutant of `R` (`d_h²` for `R = 1`, `d_h` for the standard angles). The sum is `(L+1) dim G + s`. `d(d−1)/2` is a division of natural numbers and is exact.

**5. Docstrings and headers.** See findings 5, 7 and 10.

## Findings, by weight

No statement was found false, vacuous or about another object.

**1. Two tokens are asked of networks without attention blocks.** `EqualRows/TheoremRMS.lean`, `ae_funDim_ofBlocks_rmsNorm_of_goodAt`; the same in `EqualRows/MixedKinds.lean`, `ae_funDim_ofBlocks`, `ae_funDim_ofBlocks_rmsNorm`, `ae_funDim_ofBlocks_rmsNorm_zero`. They take `t₁ ≠ t₂`, `sees t₂ t₁` and `∀ t, sees t t` whatever the blocks are. The paper asks for two tokens of attention blocks only (D Section 2, Scope). So a network of `tanh`, GELU, SwiGLU and GeGLU blocks of at least two kinds on one token is in Theorem 5.2 and in no Lean theorem that this reading found (a search, see "Not checked"). For blocks of one kind the index names theorems in `Depth/` with "at least one token"; they were not read.
Proposal: add the theorem for specifications without attention under `[Nonempty T]`, with no condition on the mask. For `ε > 0` it is proved in a check file (`OneToken`) (`reader_ofBlocks_noHeads`, 30 lines, from `exists_goodAt_zero_rmsNorm`, the four `nonempty_blockDataRMS_…` and `ae_funDim_add_le_ofBlocks_rmsNorm`). The cases (n) and (0) should go the same way with `nonempty_blockData_…` (not tried). Or replace the three hypotheses by one that is asked only if some block is an attention block.

**2. Theorem D.1 has no single Lean statement for rotary embeddings or a position bias together with MLP blocks of two kinds.** `PositionDepth/Theorem.lean` has a kernel and a bias with MLP blocks of one kind; `EqualRows/MixedKinds.lean` and `EqualRows/TheoremRMS.lean` have all kinds mixed with the kernel `1` and no bias (`BlockSpec.attention` has no kernel). Found by a search for network types; not every file was read. For `ε > 0` the step is there for each block (`GoodAt.exists_setBlock_attentionPos_rmsNorm` takes a kernel), so only the type of network and the upper bound are missing.
Proposal: give `BlockSpec.attention` a kernel `K`, a bias `b` and a matrix `R`, with `sym = H (dim commutant(R) + d_h²)`; or say in the index and in the README that this combination is not stated. In the index row "D Theorem 5.2 and D Theorem D.1, MLP blocks of different kinds in one network", the column "What differs" says "nothing" while the Lean column names the restriction: move it.

**3. The index row "D Lemma D.2 (The two ends), D Proposition D.3 (The step) in the three cases … nothing" is too strong as worded.** Nothing differs in what is proved for the networks of the paper, but the statements differ in form. Proposal for the column "What differs":
"(G1) is asked in the three cases, and the number of (G3) is a parameter: the sum `(L+1) dim G + s` is in `exists_goodAt_zero` and `exists_goodAt_zero_rmsNorm`. The readout is good at every row `v ≠ 0`. For `ε = 0` the end (ii) takes `KeepsEqualRows` for every block as a hypothesis. The step is one theorem for any block with `BlockData` or `BlockDataRMS`, and for `ε > 0` also one per kind of block; attention has a kernel `K(t,s)` in the place of `R^{t−s}`, with `K ≠ 0` at different tokens as a hypothesis."
The row "D Lemma D.4 (Free variables) … nothing" has the same kind of difference (finding 4, and the conditions on the reads are hypotheses, with separate statements for almost all reads).

**4. Part (i) of the lemma is formalized with one threshold in `λ` for all hidden states.** `EqualRows/FreeFamily.lean`, `FreeFamily.free`: `∀ᶠ λ, ∀ h, ∑ λ^a ψ_a(…) = 0`. The paper writes "for all `h¹, …, h^m ∈ B` and all large `λ`", which can also be read with a threshold that depends on the hidden states; its proof fixes the hidden states first and gives that stronger form. Lean's form is the weaker one. It is enough: part (ii) and (G2) use "nonzero for arbitrarily large `λ` and some `h`", the negation of Lean's hypothesis.
Proposal: write in both papers "for all large `λ` and all `h¹, …, h^m ∈ B`"; or keep the papers and say in the docstring of `FreeFamily` that the threshold is uniform.

**5. `GoodAt A false` is said to be "as the paper asks in the cases (n) and (+)".** `EqualRows/StepRMS.lean`, header. `GoodAt` has (G1) in every case, and the paper asks it only in the case (0). Proposal: "… with `Rad(h) = {0}`; (G1), which the paper asks only for `ε = 0`, is asked here too, and holds at every `v ≠ 0` at the readout".

**6. The kernel must not vanish at any two different tokens, also at pairs that the mask does not allow.** `EqualRows/GoodRMS.lean`, `GoodAt.exists_setBlock_attentionPos_rmsNorm`, and `PositionDepth/DataAttentionRMS.lean`, `nonempty_blockDataRMS_attentionPos`: `hK0 : ∀ t' s', t' ≠ s' → K t' s' ≠ 0`. It comes from the condition `hΓ` of the free families (`freeFamily_pairWeights_rmsNorm`, `freeFamily_pairWeights_ref`), asked for all `t ≠ s`. The paper has no such hypothesis; its kernels (`1`, powers of an invertible `R`) satisfy it. The block does not depend on `K` at pairs outside the mask, so nothing is lost, but a reader has to see that. Proposal: a sentence in the docstring, or ask `hK0` and `hΓ` only where `sees t' s'` or `sees s' t'`.

**7. "The tokens `s₁`, `s₂` … make the symmetries between queries and keys those that commute with `R`."** `EqualRows/GoodRMS.lean`, docstring of `GoodAt.exists_setBlock_attentionPos_rmsNorm`; also the header ("the dimension of the symmetries inside the block") and the docstring of `nonempty_blockDataRMS_attentionPos`. The statement bounds the number by `dim commutant(R)`. For a kernel as general as the hypotheses allow, a matrix that commutes with `R` need not be a symmetry (it must commute with `K` at all allowed pairs: `KernelAt.comm` in `PositionDepth/Theorem.lean`). Proposal: "… bound the directions between queries and keys by the matrices that commute with `R`; for the kernel `1` and for rotary embeddings these are the symmetries".

**8. `2 ≤ d` is asked and not used by the two ends and by the general step.** `EqualRows/StepRMS.lean`: `goodAt_last_rmsNorm`, `ae_finrank_le_funDim_of_goodAt_rmsNorm`, `GoodAt.exists_setBlock_rmsNorm` (this one also does not use `Nonempty T`); the same for `GoodAt.exists_setBlock` in `EqualRows/Step.lean`. Found by a check of the proof terms (a check file (`UnusedArgs`)). The paper has `d ≥ 2` throughout, so nothing is wrong. Proposal: drop the hypotheses there, or leave them and say in one line that they are kept for uniformity. All other hypotheses of groups A and B are used.

**9. Three sets of statements are used by no other file.** The five theorems of `EqualRows/GoodRMS.lean` (`TheoremRMS.lean` imports the file and calls `GoodAt.exists_setBlock_rmsNorm` with the `nonempty_blockDataRMS_…` directly); `ae_linearIndependent_columns`, `ae_no_combination_vecMulVec` of `EqualRows/GenericUnits.lean`; `freeFamily_pairWeights_ref`, `freeFamily_pairWeights_ref_rmsNorm` of `PositionDepth/FreeFamiliesMask.lean` (the data files use fixed columns and masks in which every token attends to itself). They are correct as stated and fit each other: a check file (`Free`) combines them into "for almost all reads, on every `B` and `W`, the family is free" for `tanh`, the SwiGLU gate, GELU and GeGLU in the cases (n), (0) and (+), and for attention with every mask in the three cases. Proposal: add these combined statements to `EqualRows/GenericUnits.lean` and `PositionDepth/FreeFamiliesMask.lean`, so that the sentence "For almost all reads of the layer the following holds" has one Lean statement per kind of layer.

**10. Numbers and names in headers.**
- `PositionDepth/DataAttentionRMS.lean`, header: "Appendix D.3 'The step for an attention block'". It is Appendix D.4 (D.3 is "Free variables").
- `EqualRows/Good.lean`: the header cites a note of 22 December, and the docstring of `goodAt_last` cites "Lemma D.5 of the dimension paper". It is Lemma D.2 (i) now. The README says that old numbers stand in the headers of `Depth/`; these files are in `EqualRows/`.
- `EqualRows/Step.lean`, `EqualRows/Rank.lean`, `EqualRows/FreeFamily.lean`, `EqualRows/FreeUnits.lean`: the headers cite "the note". `FreeUnits.lean` says "Lemma 'The families are free', part (ii)" for what is part (i) of the lemma "Free variables" (E Appendix C.3, D Lemma D.4); `FreeFamily.lean` says "Lemma 'Dimension' of the note" for part (ii).
Proposal: cite D Lemma D.2, Proposition D.3, Lemma D.4 (i), (ii) and E Appendix C.3 in these headers.

**11. The condition on the reads of GELU and GeGLU layers is the one of the case (0) in all cases.** `EqualRows/FreeUnits.lean`, `freeFamily_gauss`; `PositionDepth/FreeFamiliesRMS.lean`, `freeFamily_gauss_rmsNorm`; `EqualRows/GenericUnits.lean`, `ae_no_combination_vecMulVec`: no rational combination of the `c_j c_j^⊤` is a multiple of `I`. The paper asks this in the case (0) and "is zero" in the cases (n) and (+). The exceptional set of reads is larger and still of measure zero, for `d ≥ 2`. No change needed; a half sentence in the docstring of `freeFamily_gauss` would say it.

## The two sentences of the index

**`STATEMENTS.md`, the row on Lemma D.2 and Proposition D.3: "nothing".** Too strong as worded; see finding 3 for a text. Nothing differs in strength for the networks of the paper.

**`README.md`, "The numbered theorems, propositions, lemmas and corollaries of the three papers are stated and proved here, … with one exception, the first sentence of Lemma A.21 of the skips paper".** As far as this reading goes (D Theorem 5.2, Theorem D.1, Lemma D.2, Proposition D.3, Lemma D.4):
- Lemma D.2, Proposition D.3 and Lemma D.4 are stated and proved, in the three cases; for `ε > 0` since then, with the three standard axioms.
- Theorem 5.2 is stated and proved, except networks without attention blocks that mix kinds of MLP block on one token (finding 1).
- Theorem D.1 is stated and proved in two families of cases, and not for a kernel or a bias together with MLP blocks of two kinds (finding 2).
So the sentence is a little too strong for Theorem D.1 and, in one corner, for Theorem 5.2. Either add the two statements, or add after the exception: "Theorem D.1 of the dimension paper is proved for rotary embeddings and position biases with MLP blocks of one kind, and for all kinds of block mixed without them; networks that mix kinds of MLP block are stated for at least two tokens". The sentence on Lemma A.21 of the skips paper was not checked.

## Not checked

- The proofs, and whether the whole library builds. Only the compiled modules of groups A and B were imported, and the axioms of their theorems printed.
- The upper bounds (`ae_funDim_add_le_ofBlocks_rmsNorm` and others), which the equality theorems use.
- The files of `Depth/` and `DepthMixed/`, and the rows of the index on them.
- The data files of the cases (n) and (0) (`EqualRows/DataMlp.lean`, `EqualRows/DataGated.lean`, `PositionDepth/DataAttention.lean`) beyond their statements; `EqualRows/FreeWeights.lean` and `PositionDepth/FreeWeights.lean`.
- That no file states Theorem D.1 with a kernel and two kinds of MLP block, or Theorem 5.2 for mixed MLP blocks on one token: a search for network types and for `BlockSpec`, not a reading of all files.
- "Not used" in finding 8 means: the hypothesis does not occur in the proof term.

## Second round

Read after the changes, against the library as built: `PositionDepth/MixedSpec.lean`, the statements of `PositionDepth/MixedUpper.lean` and `PositionDepth/MixedTheorem.lean`, `PositionDepth/FreeVariables.lean`, the new `FreeFamily` in `EqualRows/FreeFamily.lean`, the changed headers and docstrings, the four rows of `STATEMENTS.md` and the status paragraph of `README.md`. Proofs were not read. The four scratch files of the first round still compile. New scratch files: a check file (`Mixed`), a check file (`UnusedArgs2`); every theorem named below has the three standard axioms only.

### Table

| Lean name | Place in the paper | Verdict | Why |
|---|---|---|---|
| `PosBlockSpec`, `sym`, `Wide`, `Arch.ofPosBlocks` (`PositionDepth/MixedSpec.lean`) | D Appendix D.1, "Attention blocks" and "MLP blocks"; the number `s` of "The upper bound" | same, more general | The score is `q_t K(t,s) k_s^⊤ / √d_h + b_i(t,s)`, the paper's with `K(t,s) = 𝓡^{t−s}`; every attention block has its own mask, kernel, bias, widths and matrix `R`; `s` counts `dim commutant(R) + d_h²` per head and one per hidden unit of a gated block. |
| `PosBlockSpec.Tokens` | D Theorem D.1, "let every token attend to itself, and let some token attend to another one, or to the two tokens before it if `𝓡 ≠ I`" | same for the kernels of the paper | Asked of attention blocks only. For a general kernel it also asks `K ≠ 0` at different tokens and that the commutant of `R` commutes with `K` at allowed pairs. |
| `kernelAt_zpow` | the kernel `𝓡^{t−s}`, any invertible `𝓡` | same | With positions `pos : T → ℤ`; `t` attends to the tokens one and two positions before it. `kernelAt_one` (`PositionDepth/Bias.lean`) is the case `𝓡 = I`. |
| `ae_funDim_add_le_ofPosBlocks`, `…_rmsNorm`, `…_rmsNorm_zero` (`PositionDepth/MixedUpper.lean`) | D Appendix D.1, the bound (the rank is at most `P − (L+1) dim G − s`) | same | For any masks; hypotheses: wide blocks, `d_in ≥ d`, and `Commutes` (true for the kernels of the paper). |
| `ae_funDim_ofPosBlocks`, `ae_funDim_ofPosBlocks_rmsNorm`, `ae_funDim_ofPosBlocks_rmsNorm_zero`, `ae_funDimAdm_ofPosBlocks_rmsNorm_zero` (`PositionDepth/MixedTheorem.lean`) | D Theorem D.1 in the cases (n), (+), (0); D Theorem 5.2 as a special case | same, more general | Hypotheses: `d_in, d_out ≥ d ≥ 2`, a nonempty set of tokens, every block wide, `Tokens` for every block. No hypothesis is left unused. For `ε = 0` both forms: over all inputs of the total network, and over the inputs at which the network is defined. |
| `ae_freeFamily_tanh`, `…_sigmoid`, `…_gauss`, each also with `_rmsNorm`; `ae_freeFamily_pairWeights`, `ae_freeFamily_pairWeights_rmsNorm` (`PositionDepth/FreeVariables.lean`) | E Appendix C.3 and D Lemma D.4, part (i), "for almost all reads" | same | One statement per kind of layer and case; attention with any mask, any bias and a kernel that does not vanish at different tokens. |
| `FreeFamily` (changed) | part (i) | same; stronger than before | The hypothesis is now "for every choice of `h¹, …, h^m ∈ B`, for all large `λ`", with a bound that may depend on them. This is the stronger reading of the paper's sentence and it implies the form of the first round. Part (ii) is unchanged. The row of the first table on `FreeFamily` and finding 4 are settled. |

### (1) Theorem D.1: the three networks

a check file (`Mixed`) applies the theorems in the three cases, with `d = d_in = d_out = 2`, and computes `s`:
- (a) three tokens, causal mask; one head of width 2 with the kernel `R^{t−s}` (`R` the rotation by the standard angle; conditions by `kernelAt_zpow` at the last token), then GELU with two hidden units, then SwiGLU with three: `fd + 4 dim G + 9 = P`, with `9 = (2 + 4) + 0 + 3`.
- (b) one token; `tanh` then GELU, two hidden units each: `fd + 3 dim G = P`.
- (c) two tokens, causal mask; two heads of width 1, kernel `1`, any bias `b`: `fd + 2 dim G + 4 = P`.
Here `dim G` is 4, 1, 2 in the cases (n), (+), (0), and the statement for `ε = 0` is the one over the inputs at which the network is defined.

**Is anything of Theorem D.1 or Theorem 5.2 still not covered?** No statement, as far as this reading goes. Findings 1 and 2 are settled. Two remarks on the form:
- The number `s` is written with `dim commutant(R)`. To read it as "`2 d_h²` for each head" (Theorem 5.2) one needs `dim commutant(1) = d_h²`, which the library proves only in private copies (in at least five files); with rotary embeddings `finrank_commutant_rotaryPow` and `finrank_commutant_rotaryPow_standard` are public and give `d_h`. Proposal: one public `finrank_commutant_one` next to `commutant` in `Symmetry/AttentionPosHeads.lean`. With literal counts Theorem 5.2 is in `EqualRows/MixedKinds.lean` (two tokens asked) and in `Depth/` (one kind); for mixed MLP blocks on one token `s` has no commutant, so nothing is missing.
- `ae_funDim_ofBlocks…` (`EqualRows/MixedKinds.lean`, `EqualRows/TheoremRMS.lean`) still ask for two tokens of every network. That is no gap now; a line in their docstrings could point to `PositionDepth/MixedTheorem.lean` for one token.
Not read: Corollary 5.3 (local identifiability) and its Lean statements.

### (4) Are the sentences true now?

- `STATEMENTS.md`, row on Theorem D.1 and Theorem 5.2 as one statement: true. What differs is as said there (a kernel `K(t,s)`, not zero at different tokens).
- Row on Lemma D.2 and Proposition D.3: true.
- Row on Lemma D.4: true. Two small differences are not named: the reads of GELU and GeGLU layers satisfy the condition of the case (0) in all cases, and attention has a kernel that is not zero at different tokens. Both are in the docstrings now.
- `README.md`, "with one exception, the first sentence of Lemma A.21": as far as this reading goes (D Theorems 5.2 and D.1, Lemma D.2, Proposition D.3, Lemma D.4) it is true now. The sentence on Lemma A.21 itself was not checked.
- Headers and docstrings named in the first round: corrected, and what they say is supported by the statements (`EqualRows/StepRMS.lean`, `EqualRows/GoodRMS.lean`, `PositionDepth/DataAttentionRMS.lean` header, `EqualRows/Good.lean`, `EqualRows/Step.lean`, `EqualRows/Rank.lean`, `EqualRows/FreeFamily.lean`, `EqualRows/FreeUnits.lean`).

### Small points left

1. `PositionDepth/DataAttentionRMS.lean`, docstring of `nonempty_blockDataRMS_attentionPos`: still "plus the dimension of the symmetries inside the heads". For a general kernel it is a bound; `EqualRows/GoodRMS.lean` now says so. Proposal: the same half sentence.
2. `EqualRows/StepRMS.lean`, header: "the proofs for `ε > 0` do not use it" (of `2 ≤ d`). True for the three theorems of that file; the data of each kind of block uses `2 ≤ d`. Proposal: "the proofs of this file do not use it".
3. `README.md`, "The headers of the files, and most rows of `STATEMENTS.md`, cite Appendix D … by the numbers of an earlier version": the headers of `EqualRows/` and of the new files of `PositionDepth/` cite the current numbers now. Proposal: "The headers of the files of `Depth/` …". (Whether `DepthMixed/` uses old numbers was not checked.)
4. `README.md`, "Beyond the three papers, the library has … the result of three notes of 22 and 23 December 2026": the index says that these results are in the papers now. Proposal: move that clause to the sentence on the three papers.
5. `EqualRows/FreeFamily.lean`: the docstring of `FreeFamily.exists_finrank_iInf_ker_le` still starts "Lemma 'Dimension' of the note". The header of `EqualRows/Good.lean` explains the name; "Lemma D.4 (ii)" there would spare the reader the step.

## Third round

Read against the library as built: D Corollary 5.3, Definition 4.5, Proposition 4.6 with its proof, and Appendix B (the list of the symmetries inside the blocks, Lemma B.1, the proof of Theorem 4.3); `PositionDepth/MixedOrbit.lean` (`PosBlockSpec.InsideNear`, `PosBlockSpec.Orbit`, `PosBlockSpec.InsideNear.f_mul_write`, `ae_nonempty_orbit`) and the two theorems of `PositionDepth/MixedIdentifiable.lean`; `Params.cob`. Proofs not read. Scratch: a check file (`Orbit`); the theorems named here have the three standard axioms only.

| Lean name | Place in the paper | Verdict | Why |
|---|---|---|---|
| `PosBlockSpec.InsideNear` | D Appendix B, the list; Corollary 5.3, "a rescaling of the value …, close to 1", "changes of basis inside the attention heads, close to the identity" | same | Head `i`: `W_Q Γ_i`, `W_K Γ_i^{-⊤}`, `W_V Γ'_i`, `Γ'_i^{-1} W_O`, `Γ_i` commuting with `R`; gated: `e_j ↦ c_j e_j`, `a_j ↦ a_j / c_j`, the gate column fixed, `c_j > 0` (the paper's `λ ≠ 0` near 1, with `c = 1/λ`); `tanh`, GELU: the identity only. Inverses and transposes are the paper's. |
| `PosBlockSpec.InsideNear.f_mul_write` | "leave the map of that block unchanged" | same | Under `Commutes`, which holds for the kernels of the paper and follows from `Tokens`. |
| `PosBlockSpec.Orbit`, `ae_nonempty_orbit` | proof of Proposition 4.6 (the symmetries near the identity form a manifold of dimension `s` through `θ`; Lemma B.1) | no statement of the paper; a tool | A family with `sym` parameters, injective derivative on the read, inside `InsideNear ρ` for small parameters. |
| `ae_exists_cob_of_eval_eq_ofPosBlocks`, `ae_exists_cob_of_eval_eq_ofPosBlocks_rmsNorm` | D Corollary 5.3, cases (n) and (+) | same, more general | At almost every `θ`: for every `ρ > 0` there is a neighbourhood `U` of `θ` such that every `θ' ∈ U` with the same function at all inputs is `(E G_0, G_{ℓ−1}^{-1} R_ℓ, W_ℓ G_ℓ, G_L^{-1} D)` with `(R_ℓ, W_ℓ)` an image of the read and write of `θ` under `InsideNear ρ`, and `‖G_ℓ − 1‖ < ρ` (orthogonal for `ε > 0`). For the networks of Theorem D.1, one token allowed without attention. |

- **Quantifiers.** "For almost all `θ`, for all `ρ`, there is `U`": the set of measure zero does not depend on `ρ`, and "close to the identity" depends on how near `θ'` is, as in Definition 4.5 and the last sentence of Proposition 4.6. The symmetry inside the blocks is applied first and the change of basis after; the two commute (D, proof of Theorem 4.3), so the order is immaterial.
- **`InsideNear` with the identity** holds for every kind of block and every `ρ > 0` (`reader_insideNear_refl`, compiled). **Not wider than the paper:** each case is a map of the list of Appendix B, restricted to `Γ` commuting with `R` and to positive factors. One caveat of form: `InsideNear` asks `Γ` to commute with `R` only; for a kernel other than the paper's this is a symmetry only under `Commutes`, which the corollary has through `Tokens`.
- **Missing from the corollary:** nothing. `ε = 0` is not in the paper's corollary and not in Lean. Nothing bounds `Γ^{-1} − 1`, which follows from `‖Γ − 1‖ < ρ` for small `ρ`.

**Index rows.**
- Corollary 5.3: true.
- Proposition 4.6 "for the same networks … nothing": true in substance, loose in form. No Lean statement is an equivalence for networks that mix kinds; both sides are theorems there, so the equivalence holds, and the last sentence ("close to the identity") is in Corollary 5.3. Proposal for "What differs": "no separate statement: for these networks both sides are proved; the equivalence as an implication each way is stated for blocks of one kind (`Dimension/IdentifiableIff.lean`)".
- Theorem 4.3 for networks that mix ReLU, ReLU² or ReGLU blocks with other kinds: true as worded, and it names a gap: `funDim_add_le_skipless_of_insideBlocks` takes the space of the directions of the symmetries as a hypothesis (statement read; the other file not read), so Theorem 4.3 for, say, a ReLU block followed by a `tanh` block is not a closed Lean statement.

**`README.md`.** The paragraphs on the old numbers and on the notes are true now. "The numbered theorems … are stated and proved here … with one exception": by the index's own row, Theorem 4.3 of the dimension paper for networks that mix ReLU, ReLU² or ReGLU blocks with other kinds is proved only under a hypothesis. Either prove it for any mixture (a `BlockSpec` with the three further kinds and the upper bound of `PositionDepth/MixedUpper.lean`), or add this case after the exception. Whether the paper means Theorem 4.3 for such mixtures: its Section 2 lets every block have its own map `f_ℓ`, so yes.
