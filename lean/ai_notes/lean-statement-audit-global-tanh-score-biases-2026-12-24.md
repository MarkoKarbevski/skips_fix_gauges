# The Lean statements on the global form for tanh layers, free variables for `ε > 0` and score biases compared with the extended abstract (24 December 2026)

The files are `Residual/{GlobalTanh, GlobalTanhSkipless, TanhNetworks}.lean`, `Generic/TanhUnits.lean`,
`PositionDepth/FreeFamiliesRMS.lean`, `ResidualZero/DefinedInputs.lean` and `Lossless/ExplicitBias.lean`. The paper is the extended
abstract, Appendices B and C.3. After the comparison, the free variables were stated for every mask
(`PositionDepth/FreeFamiliesMask.lean`), the conditions on the reads of MLP layers were proved for almost all reads
(`EqualRows/GenericUnits.lean`), and the header of `Residual/TanhNetworks.lean` was completed.

## 1. Residual/GlobalTanhSkipless.lean and Residual/GlobalTanh.lean (no sorry, no axiom)

| statement | verdict |
|---|---|
| `ae_global_tanh_skipless` | faithful. Same conclusion as before (one `G ℓ` per hidden state, permutations and signs per layer), hypotheses `1 ≤ d ≤ d_in, d_out`, `d ≤ |hid ℓ|`; no hypothesis from the literature, no `0 < L`. |
| `ae_global_tanh_residual` | faithful. One `G`, permutations and signs; `1 ≤ d ≤ d_in, d_out`, any hidden widths, any L; no hypothesis from the literature. |

The point that matters: in both proofs 𝒢 is `{θ | Good_… θ.E θ.read θ.write θ.D}`, given before `intro θ hθ θ' hθ'`, and its full measure is the private lemma `ae_good_gts` / `ae_good_gtr` (every additive Haar μ). The only facts used about θ and θ' are their membership in 𝒢 and `heq`. No hypothesis is smuggled in.

Remark (not a difference of the statement): the generic set is smaller than the one the paper's sentence describes. The paper: "these products have no zero entry and no two hidden units of a layer have the same incoming weights up to sign" (then the cited proposition). Lean: the vectors `E W_read` of all hidden units are linearly independent over ℚ (residual; skipless: the columns of `E W_read^ℓ` and of `W_write^k W_read^ℓ`, and a derivative condition at the corners `DerivNe_gts`), plus no zero entry of the products and ranks. Both are sets of full measure, so "two generic parameters" is matched; the Lean theorems do not prove the paper's statement on its own, larger generic set, and the proof is not "the same argument" as the paper's (it does not use Vlačić–Bölcskei). The headers say this. If the paper keeps the citation as the proof, the sentence of App. D on the Lean proofs holds for the conclusion ("Hence two generic parameters …"), not for the intermediate sentence about "two such tanh networks".

## 2. Generic/TanhUnits.lean, Residual/TanhNetworks.lean (not statements of the paper; no sorry)

| statement | verdict |
|---|---|
| `exists_equiv_of_tanh_comp_eq` | true as stated, not vacuous, docstring says what the statement says (it writes the cube of K' as [-1,1]^U too; harmless). |
| `TanhNet.isoUpToSigns_of_linearIndependent` | true as stated, not vacuous, docstring matches. |

Degenerate cases, checked by hand:
- `U = U' = ∅`: both reduce to the equality of the two constants, which the hypothesis gives (in the second, `c' = c` is part of `IsoUpToSigns` and follows).
- `U = ∅`, `U' ≠ ∅`: the conclusion (a bijection) is false, and the hypotheses are contradictory, as they must be: a function with a nonzero first-order term at the corner is not constant along a ray. Correct.
- `I = ∅`: ℚ-independence of vectors in ℝ^∅ forces `U = U' = ∅`.
- `E = 0` / `D = 0`: `fderiv … ≠ 0`, resp. `N.out u ≠ 0` (an inequality of functions `Fin 0 → ℝ`), cannot hold for any unit, so `U = U' = ∅`. In the second theorem `hout` is essential here: without it the statement would be false for D = 0.
- One input, or collinear vectors `a_j = λ_j v` with the λ_j independent over ℚ: the hypothesis is satisfiable (so ℚ-independence does not force `|U| ≤ |I|`), and the statement is true: on a ray `x = t u` the rates `|a_j · u|` are still independent over ℚ, every rate is isolated by its first-order coefficient at the corner (nonzero by `hd`), and `|a_j · u| = |a'_k · u|` for almost all u gives `a'_k = ±a_j`. The free-variable identity on the cube follows from the Taylor coefficients at the corner and analyticity on the (connected) cube.
- In the second theorem the functions in the variables τ are `ψ_u = (τ_u + tanh(·))/(1 + τ_u tanh(·))`, analytic near the closed cube because `|tanh| < 1`; at a corner `ψ_u = s_u` and the only nonzero partial derivative of `ψ_u` is in `τ_u`, equal to `exp(−2 s_u(Σ_v ω_uv s_v + θ_u))`. So `hd` is exactly `N.out u ≠ 0`, and the weights, biases and output scalars are read off the derivatives at all corners. I see no gap.
The hypotheses of the second theorem imply irreducibility and non-degeneracy in the sense of Vlačić–Bölcskei, so it is a special case of what they state (stronger genericity), proved here.

## 3. PositionDepth/FreeFamiliesRMS.lean against the lemma "Free variables" (i), case (+) (no sorry)

Part (i) is the property `FreeFamily B W w_λ` (`EqualRows/FreeFamily.lean`): for all m, finitely many integer powers, ψ_a analytic on (B × W)^m, vanishing at (h_i, w_λ(h_i)) for all h_i ∈ B and all large λ ⇒ every ψ_a = 0 on (B × W)^m; and w_λ(B) ⊆ W for large λ. This is the lemma's (i) (threshold in λ uniform in the h_i).

| statement | verdict |
|---|---|
| `FreeFamily.comp_of_leftInverse` | not a sentence of the paper; true as stated (a free family stays free under an analytic change of the hidden states with an inverse on B, B'). |
| `freeFamily_pairWeights_rmsNorm` | faithful with remarks 1 and 2. Scores `λ n_t Γ_i(t,s) n_sᵀ + b_i(t,s)` at `n = N_ε(h)`: one matrix per pair of tokens (so the kernel ℛ^{t−s} of rotary embeddings is covered) and a bias that is not multiplied by λ, as in the paper. Condition on the reads: for any two different tokens the 2H matrices `Γ_i(t,s)`, `Γ_i(s,t)ᵀ` are independent over ℚ, which is the paper's "rational relation between the 2H matrices M_i(r,s) and M_i(s,r)ᵀ". |
| `freeFamily_tanh_rmsNorm` | faithful with remark 2: `w = tanh(λ z_j)` for every token and unit, columns `c_j` independent over ℚ, `z_j ≥ δ > 0` on B (the paper's χ(v)c_j > 0 and B small), 𝒲 any open connected set containing the limit `y = 1` (more general than a small ball). |
| `freeFamily_sigmoid_rmsNorm` | faithful with remark 2: `y_j = 1/(1 + e^{−λ z_j})`, same conditions. |
| `freeFamily_gauss_rmsNorm` | faithful with remarks 2 and 3: the pair (Φ(λ z_j), φ(λ z_j)), the distribution function and the density, limit (1, 0) ∈ 𝒲. |

Sets: B is any open set of hidden states without a zero row (the paper: a small ball around 𝟏v, v ≠ 0). For attention 𝒲 is the ball of radius 2 in the coordinates "weights off the diagonal, at the pairs that the mask allows"; the weight of a token for itself is 1 minus the others, which is the paper's "numbers that add up to 1 in every row", bounded, convex, open.

Remarks.
1. **Mask.** `freeFamily_pairWeights_rmsNorm` needs `∀ t, sees t t` (every token attends to itself). The lemma of the paper is stated for any mask (its convention is only that one token t attends to itself and to another). So the Lean form of (i) for attention is narrower: masks with a token that does not attend to itself are not covered by it. Same in the forms without normalization and for ε = 0 (`freeFamily_pairWeights`).
2. **"For almost all reads of the layer".** The five theorems are conditional on explicit conditions on the reads. That the condition holds for almost all queries and keys is `ae_linearIndependent_kernelProd` (`PositionDepth/GenericWeights.lean`; kernel nonzero at any two different tokens, d ≥ 2). For the MLP conditions (columns independent over ℚ; the condition of `freeFamily_gauss`) I found no almost-everywhere statement: the library constructs reads that satisfy them (`EqualRows/DataMlp.lean`), which is what the proofs need, but the lemma's "for almost all reads" is not stated for MLP layers.
3. **GELU, GeGLU.** The hypothesis is: no nonzero rational combination of the `c_j c_jᵀ` is a multiple of I (zero included). The paper asks this only in the case (0); in the case (+) it asks only that no such combination is zero. Stronger hypothesis than the paper's in (+), still true for almost all reads when d ≥ 2 (`hd`), so nothing false; the Lean statement is weaker than the lemma there.
4. The five theorems are not used by another file yet (the proofs for ε > 0 go through `HasBlockStep`).

## 4. ResidualZero/DefinedInputs.lean (no sorry)

All eight theorems state, for RMSNorm with ε = 0 and almost all weights (Haar), `funDimAdm A S (inputsDefined A S) θ = funDim A S θ`. The four for the plain networks:

| statement | verdict |
|---|---|
| `ae_funDimAdm_attentionMlp_residual_rmsNorm_zero`, `ae_funDimAdm_attentionGated_residual_rmsNorm_zero` | faithful to "the functional dimension is taken over these inputs" for the residual networks of Thm 4: d ≥ 2, d ≤ d_in, d_out, heads of width ≤ d, one token that attends to itself and to another token (the mask condition of the paper); any hidden widths. |
| `ae_funDimAdm_attentionMlp_skipless_rmsNorm_zero`, `ae_funDimAdm_attentionGated_skipless_rmsNorm_zero` | faithful for the cases of equality of Thm 5: `AttentionOrMlp`, every token attends to itself, some token attends to another one. |

They are the same statements as the four with `attentionPos…` above them in the file, with the kernel 1 and the bias 0; the hypotheses are those of the value theorems that they call. Each is proved from a batch of defined inputs that attains `funDim` (`funDimAdm_eq_funDim_of_batch`, a sound two-line comparison). With the value theorems for `funDim` they give the value over the defined inputs, which closes the first difference of the comparison on definitions and one-hot inputs for these networks (and `ae_funDimAdm_ofBlocks_rmsNorm_zero` in `MixedKinds.lean` for mixed kinds). Remark: the value itself is not restated with `funDimAdm` here (one rewrite away); the one-hot statements for ε = 0 are untouched by this file.

## 5. Lossless/ExplicitBias.lean (at my reading: 2216 lines, full proofs, no sorry)

`posEntryGated`, `posEntryMlp`: **yes, the identity on the entries.** `Arch.attentionPos…` has the same index types of reads and writes as `Arch.attention…`, and each of the four constructors of `Params.Entry` is sent to the same constructor with the same components.

| statements | verdict |
|---|---|
| `reachesBound_{skipless,residual}Bias{Gated,Mlp}` (no normalization, 4) | faithful to (iii) and (iv) with a fixed bias on the scores (kernel 1, any `b`): the fixed entries and values are those of `Lossless/Explicit.lean` (first d_h rows of W_Q and W_V of every head, one value entry per gated unit; rows of E and of the writes without skips, columns of D with skips), `ReachesBound` = lossless ∧ (|I| + fd = P a.e.) ∧ (Jacobian of the reduced network in the free entries with trivial kernel on a batch, for almost all values) ∧ (fd of the reduced network = number of free entries). |
| the same with `_rmsNorm` (ε > 0, 4) | faithful (triangular in place of the identity). |
| `reachesBoundZero_{skipless,residual}Bias{Gated,Mlp}` (ε = 0, 4) | faithful to "The reductions then reach the bound of part (i) for ε = 0 as well": one more entry per change of basis, the entry (i₀, i₀) of E with skips, of E and of every write without skips; lossless in the sense "defined at the same inputs and equal there". Part (iv) is not in `ReachesBoundZero`; the paper does not claim it for ε = 0 and the docstrings do not either. |
| `reachesBoundZero_{skipless,residual}Rotary{Gated,Mlp}` (ε = 0, 4) | faithful: one row of W_Q (to (1, 0, …, 1, 0)) and d_h rows of W_V per head, d_h² + d_h entries; a bias `b` is allowed as well. |

Mask hypotheses: **those of the paper.** Bias, with skips: one token attends to itself and to another token. Bias, without skips: every token attends to itself and some token attends to another one. Rotary, with skips: one token attends to itself and to the tokens one and two positions before it. Rotary, without skips: the same and every token attends to itself.

Remarks.
1. The four residual bias theorems for (n) and (+) have `hdh0 : ∀ ℓ, 0 < card (dh ℓ)` (heads of positive width at every block, also at blocks without heads); the four for ε = 0 and the rotary ones do not. Not in the paper, harmless, inconsistent between the cases.
2. `ReductionRows` asks of every theorem, also with skips: d ≤ d_in, d ≤ d_out, d_h ≤ d, and total width ≥ d of every block. Inside the paper's scope.
3. For ε = 0 the count is with `funDim` of the total network; `ResidualZero/DefinedInputs.lean` (the four `attentionPos…` theorems) gives the same number over the defined inputs for these networks.

## 6. The new header of Residual/TanhNetworks.lean against Vlačić–Bölcskei (arXiv:2006.11727v2 source)

| sentence of the header | verdict |
|---|---|
| "`TanhNet I D U` is a `tanh` network with the inputs `I`, the hidden nodes `U` and `D` outputs on a directed acyclic graph, as in […] (Definitions 3 and 4 there)" | right: Definition 3 is "GFNNs and LFNNs", Definition 4 "Output maps" (global counter of definitions in the arXiv v2 source). |
| "The weight of the edge from a node to `u` is an entry of `ωIn u` or `ω u`, and there is no edge where the entry is `0`; `lvl` shows that the graph is acyclic." | right (their weights are in ℝ∖{0} on the edges). |
| "`IsNodeMap` says that `φ` are the functions of the nodes, and `TanhNet.output` is the function of the network." | right (Definition 4: tanh of the weighted sum of the parents plus the bias; λ^(r) + Σ_w λ_w^(r)⟨w⟩). |
| "`TanhNet.IsoUpToSigns` is their relation ∼_±: a bijection of the nodes that keeps the inputs, and signs s_v, such that the weights of the second network are s_u ω_{uv} s_v, the biases s_v θ_v and the output scalars s_w λ_w." | right (their text after Definition 7; they also keep the constants λ^(r), which `IsoUpToSigns` has as `c' = c`). |
| "Their Proposition 2 says that two networks with the same function are isomorphic up to signs if they are irreducible and non-degenerate, whatever the graph is. It is not used and not proved here." | right as a paraphrase: Proposition 2 is identifiability up to ∼_± of the class of regular (= irreducible and non-degenerate) GFNNs with a given nonempty finite input set and D outputs. It is indeed not used. |

Remarks.
1. The header now cites the journal version only. The numbers (Definitions 3 and 4, Proposition 2) are those of the arXiv v2 source, which is what I could check; the earlier header said "read in the arXiv version 2006.11727v2". Either keep that clause or check the numbering of the journal version.
2. Two conventions of the encoding are no longer said in the header (they were in the removed file): the input nodes are the nodes without parents (field `parent`), and there is no set V_out, the output nodes being the hidden nodes with a nonzero output scalar. Neither changes a statement.

## Differences, ordered by weight

Nothing is wrong, vacuous or carries a hidden hypothesis. In both global tanh theorems 𝒢 is fixed before the pair (θ, θ') and has full measure.

1. Free variables, attention (`freeFamily_pairWeights_rmsNorm`, as `freeFamily_pairWeights`): needs every token to attend to itself; the lemma of the paper is for any mask.
2. Free variables, "for almost all reads": an almost-everywhere statement exists for queries and keys only (`ae_linearIndependent_kernelProd`); for MLP reads the conditions are hypotheses, with reads constructed elsewhere.
3. Global tanh: the Lean generic set (ℚ-independence of the vectors `E W_read`; for the skipless form also of the columns of `W_write^k W_read^ℓ`, and derivative conditions at the corners) is smaller than the set that the paper's sentence describes, and the proof is not the paper's. The conclusion "two generic parameters …" is matched; the paper's intermediate sentence still rests on the citation.
4. `freeFamily_gauss_rmsNorm`: in the case (+) the hypothesis is that of the case (0) (no rational combination of the c_j c_jᵀ is a multiple of I), stronger than the paper needs.
5. `Residual/TanhNetworks.lean`, header: numbers checked in the arXiv version, journal cited.
6. `DefinedInputs.lean`: equality of the two functional dimensions, the value not restated; the one-hot statements for ε = 0 are not touched.
7. `ExplicitBias.lean`: `hdh0` in four of the twelve bias theorems only; (iv) not stated for ε = 0 (not claimed by the paper).
8. Docstring of `exists_equiv_of_tanh_comp_eq` writes one cube for K and K'.
