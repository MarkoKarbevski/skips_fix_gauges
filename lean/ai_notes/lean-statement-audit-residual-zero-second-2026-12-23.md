# Independent verification of `SkipsLean/ResidualZero/` (residual networks under pre-RMSNorm with `ε = 0`, 23 December 2026)

VERDICT: the claim is proved in Lean as stated, without cheating, and the proof in the note and in C.4 is correct; no error found in a theorem or in the mathematics. Left to fix: one wrong phrase in the draft (finding 1) and five imprecise sentences (findings 2-6).

D: the draft of the extended abstract. N: the note "The gain of the skips under pre-RMSNorm with ε = 0, with attention and at any depth". The findings were
followed before publication. The scratch files named below are not part of the library, and the line numbers are those of the drafts.

## Findings (most serious first; none touches a Lean statement)

1. D:520 (Appendix B, "RMSNorm with eps = 0"), wrong object: "a network is defined at the inputs for which no normalized row vanishes".
   A normalized row has norm sqrt(d) and never vanishes; N_0 is undefined at a zero row of a hidden state. Lean: `NonzeroOn` (Defs.lean:93) asks `hidden A 1 θ (X i) j t ≠ 0` for h_0..h_L.
   Replace by: "a network is defined at the inputs at which no row of a hidden state $h_0,\dots,h_L$ vanishes".

2. Tokens that attend to no token. D:316 "Their mask is arbitrary, as long as some token attends to itself and to another token" with D:555 "the softmax of a head at token $t$ runs over the tokens that $t$ attends to": the softmax over no token is not defined. Lean gives such a token the output 0 (`attnWeights`, Network/Attention.lean:43), and the theorems hold with this convention (21 of my 60 random networks use such a mask; all at the predicted rank).
   Add after the sentence of D:555: "A token that attends to no token gets the output $0$ from the head."
   The same gap in the proofs: N:55 "A row of attention weights adds up to $1$, so an attention block returns $v\sum_iC_i$" and D:743 "The heads then return $v\sum_iC_i$ whatever their attention weights are" hold only in the row of a token that attends to some token. Lean uses row t only (Blocks.lean:625, `pairHeadsDot_rowsEq_rz5 … htt`).
   Replace N:55 by: "At the token $t$ of the theorem, which attends to itself, the attention weights of a head add up to $1$, so row $t$ of an attention block is $v\sum_iC_i$"; D:743 by: "At the token $t$ that attends to itself, the heads then return $v\sum_iC_i$ whatever their attention weights are".

3. N:77 (Proposition on heads) "For generic weights and large $\lambda$, the directions … form a space of dimension at most". The proof and Lean (`exists_heads_sphere`, Heads.lean:1142: `∃ Q Km V O …`) give one choice of weights, which is all that Section 5 uses; "large λ" for fixed generic weights is not shown (only: outside a discrete set of λ). The width is also missing; the count step "Ċ_i = 0 gives Ẇ_V = W_V G'" needs rank d_h.
   Replace by: "Let the heads have width $d_{h,i}\le d$. There are weights of the heads and a number $\lambda$ such that the directions … form a space of dimension at most …".

4. N:59 (Proposition on hidden units): M is not quantified ("one fixed matrix M" before it depends on ψ). Lean has `∀ γ α M` (Units.lean:535, 607).
   Replace the opening by: "There are $c_j$, $a_j\ne0$, $e_j\ne0$ with $a_je_j\ne0$, and $\lambda$, such that for every matrix $M$ and every direction $(\gamma,\alpha,\beta)$ the condition … holds only if …".

5. N:26 "Without attention one token is enough. The blocks can have any width." Ambiguous beside "heads have width $d_h\le d$" of the theorem.
   Replace by: "Without attention one token is enough. MLP blocks can have any number of hidden units and attention blocks any number of heads."

6. D:555 "For the standard angles": the angles are not defined in the draft. Lean: `standardAngle m j = 10000^(-2j/(2m))`, d_h = 2m; the count d_h needs only sin ϑ_j ≠ 0 and pairwise different cos ϑ_j (`finrank_commutant_rotaryPow`).
   Replace by: "For the standard angles $10000^{-2j/d_h}$, $j = 0,\dots,d_h/2-1$, of \citet{su2021roformer}".

Small: N reuses τ (write scale in Section 2, attention weight in N:80) and κ (units and heads); D uses ω and ρ. Rename in N.

## What was checked and how

1. Definitions, read down to Mathlib and tested in DefsCheck.lean (compiles): `(1 : Fin L → Matrix d d ℝ) ℓ` is the identity matrix and `0` the zero matrix; `hidden A 1` is h_ℓ = h_{ℓ-1} + f(χ(h_{ℓ-1}) W_read) W_write, `hidden A 0` has no skip, `eval = χ(h_L) D`; `rmsNorm 0` on a row is (sqrt(v·v/d))⁻¹ v, equal to 0 at v = 0, with squared norm d otherwise; `funDim` = sSup over finite batches of `jacobianRank` = finrank of the range of the fderiv of the outputs; attention = softmax over the seen tokens of q K(t,s) kᵀ/√d_h + b, zero row for a token that sees nothing; `Arch.gated σ` = σ(gate)·value with `silu z = z/(1+e^{-z})`, `gelu z = z Φ(z)`; `rotaryPow`, `standardAngle`, `rotKernel` = R^{pos t}(R^{pos s})ᵀ; `KernelAt`, `AttentionOrMlp`, `commutant`, `sphereDirs`, `wideDir`, `NonzeroOn` as documented.
   Measure: `μ` is any additive Haar measure on `Params` with the Borel σ-algebra of its norm (Generic/Params.lean:32), i.e. Lebesgue up to a factor; an instance exists (`Measure.addHaar`, used in Instances.lean).
   Zero rows: `funDim` is over the total function (N_0(0) = 0). The upper bounds are proved for it, and the `exists_batch_ae_*` theorems give one batch without zero rows on which, at almost every θ, no hidden state has a zero row and the rank is the value. So the Lean value is the functional dimension over the inputs at which the network is defined. The same holds without skips through `exists_ae_exists_batch_*_skipless_rmsNorm_zero` (PositionDepth; statements read only).
   Names: the only library name that coincides with a Mathlib one is `Skips.hidden` (Mathlib has a deprecated `_root_.hidden`); `NonzeroOn` uses `Skips.hidden` (ShadowCheck*.lean).
2. No cheating. Axioms59.lean: `#print axioms` for all 59 public declarations (51 + 8 of AtLeast.lean): each `[propext, Classical.choice, Quot.sound]`. HashCheck.lean: the Lake hash of each of the 522 source files equals the one in its build trace. grep on the whole library: no sorry, admit, axiom, native_decide, unsafe, implemented_by, extern, opaque, notation, macro, `open … in`, local instance; all instances are on `Params` and `Biases`, plus `attribute [instance] Arch.fr Arch.fw`.
   Instances.lean (30 theorems of Theorem, Rotary, Bias, Attention, Mlp), InstancesAtLeast.lean (8), InstanceNumber.lean: every hypothesis discharged; all compile. Networks: causal attention with GELU and with SwiGLU on 2 tokens; rotary with SwiGLU and with tanh on 3 tokens; ALiBi bias −2^{-(i+1)}(t−s) with GeGLU and with GELU on 3 tokens; tanh and SwiGLU alone on 1 token; rotary kernel with ALiBi bias for the general statements; the six gain theorems on an attention block followed by an MLP block; the `_ge_add` theorems on a mask where only the last of 3 tokens attends. One number: two tanh blocks of 3 units, d = 2, one token: `funDim = 30` of P = 32 at almost every θ.
3. Chain, read in the sources: Theorem.lean = `exists_sphereDirs_*_le` (Blocks) + `ae_funDim_eq_of_sphereDirs` / `exists_batch_ae_eq_of_sphereDirs` (Rank) + upper bound `ae_funDim_add_le_residual_attentionPos{Mlp,Gated}_rmsNorm_zero` (PositionDepth/UpperBoundZero.lean); Blocks uses `exists_units_sphere`, `exists_gatedUnits_sphere` (Units) and `exists_heads_sphere` (Heads); Rank uses the four facts of Domain and the small-writes lemmas of Residual/SmallWritesRMSZero.lean; the gain = residual value − skipless value (PositionDepth/Theorem.lean, Depth/TanhZero, GeluZero, EqualRows); AtLeast = residual value − skipless upper bound. No public statement is unused. None is stronger than the truth in my tests: with free variables the solution spaces have exactly the dimension that Units and Heads allow.
4. Mathematics. Note and C.3 (eps = 0), C.4 (eps = 0), C.5 (gain) read as a referee: every step rederived (J_0 and its kernel; the coefficients for tanh, GELU, SwiGLU, GeGLU; row t of the heads with the weight moved to one token; the two counts; the removal of codimension-d sets). Correct apart from the findings above.
   check_units_prop.py: free variables, d ∈ {2,3,4}, 1, 3, 7 units: nullity 1 (M = cI) for tanh and GELU, 1 + #units for SwiGLU and GeGLU, in 36 of 36 cases (σ_r ≥ 0.07, σ_{r+1} ≤ 3e-14). With the actual activations at λ = 1 and 3: the same in 66 of 72 cases; the other 6 (d = 2 with 7 units) are not resolved in double precision there and have the same nullity at λ = 10, 30, 100. With a_0e_0 = 0 and d = 2 the nullity is one more, as N says.
   check_heads_prop.py: free and actual attention weights, 122 cases (1 to 3 heads, d_h ≤ d ≤ 4, no kernel, bias, rotary, rotary with bias): nullity = Σ(c_i + d_h²) in all (σ_r ≥ 0.03, σ_{r+1} ≤ 1.4e-14). Outside the hypotheses: rotary with one earlier token and d_h = 4 gives 22 instead of 20, so two earlier tokens are needed.
   check_final_count.py (torch autograd, double precision): 60 of 60 random residual networks (d ∈ {2,3,4}, 1-3 blocks, parallel heads and units, three masks, none / bias / rotary / both) have the predicted rank, smallest σ_r/σ_{r+1} = 4.1e8; 16 of 16 MLP-only networks on one token; gain: 18 of 20 pairs exactly L(d(d−1)/2+1); in the other two (skipless, d = 2) one has a gap of 9e5 at the predicted rank, and the other is not resolved in double precision at that seed and has the predicted rank at 8 of 10 other seeds (never more).
5. Draft, Appendix A, D:520, D:555, C.3 (eps = 0), C.4, C.5: no sentence claims more than Lean. Scope (d_in, d_out ≥ d ≥ 2; H d_h = d; d_hid ≥ d; ≥ 2 tokens with attention; one token that attends to itself and another, with rotary the two before; every token attends to itself for the exact gain) is inside the Lean hypotheses (`hd`, `hdIn`, `hdOut`, `hdh`, `KernelAt`, `AttentionOrMlp`, `hrefl`; `hW` in AtLeast). Lean proves more: MLP blocks of any width and heads with units in parallel for the value.

## Not checked

- The proofs inside the Lean files line by line, and the library outside the folder (upper bounds, small-writes limit, free-variable lemmas, skipless values): kernel-checked through the axiom check, statements read where used.
- The notes of 21 and 22 December and the note on rotary embeddings that N cites; the "147 of 147" of N (my own 76 networks instead).
- D outside the named parts; in D:520 the sentences on ReLU, ReLU², ReGLU and learned skips; lean/STATEMENTS.md and the READMEs.
- Higher precision for the one skipless d = 2 case not resolved in double precision.
