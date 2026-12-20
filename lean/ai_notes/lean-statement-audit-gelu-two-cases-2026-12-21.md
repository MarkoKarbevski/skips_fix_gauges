# Reader audit 1: Lean statements against the note of 21 December 2026 (GELU, two cases)

Read-only comparison by a reader who did not write the statements. Note: "GELU networks: the two cases left open" (21 December 2026; all of it). Lean: the ten files named in the task, in `lean/SkipsLean/`, as they stood on disk at that time (provers were editing files 7 to 9; I re-read the public statements of files 7 and 8 at 15:34 and they had not changed). Nothing was built or run. I did not have the dimension paper, so quotes from it in header comments are checked only against what the note quotes.

## Result

- No public statement is false or vacuous. No statement has a hypothesis that cannot be met.
- 22 public statements and 5 definitions were compared. Differences are of form and coverage; the three that matter are listed next.

**Three points for the coordinator**

1. **Theorem B and Corollary C (ε = 0) are statements about Lean's total network.** `ae_funDim_gelu_residual_rmsNorm_zero` says that `funDim` of the network with the total `rmsNorm 0` has the value almost everywhere. That gives the paper's upper bound (paper fd ≤ Lean fd), but by itself not the paper's lower bound: the batch that attains Lean's `funDim` need not lie in the domain. The library met this before (STATEMENTS.md, rows "D Theorem 5.2 (i)/(ii) at `ε = 0` in the paper's own sense", `exists_batch_ae_jacobianRank_gelu_rmsNorm_zero`). The twin for Theorem B is not stated. Proposed statement: there are `n`, `X` with `∀ i t, X i t ≠ 0` such that `∀ᵐ θ ∂μ, θ ∈ hiddenNonzeroRes gelu hid X (Fin.last L) ∧ jacobianRank (Arch.mlp gelu (rmsNorm 0) hid) 1 X θ + (card d * (card d − 1) / 2 + 1) = finrank Params`. It follows from the one-parameter statement, Lemma 3.3 and the upper bound, exactly as in `Depth/GeluZeroBatch.lean`.
2. **The public rank lemma of Lemma 3.1 may be too weak for the prover of Theorem B.** `eventually_funDim_smallWrites_ge_rmsNorm_zero` concludes `P ≤ funDim (θ_τ) + dim V`. `exists_batch_jacobianRank_gelu_residual_rmsNorm_zero` needs a batch `X` without zero rows, `θ_τ ∈ 𝒪_X`, and the rank on that `X`. A batch that attains `funDim` (`exists_jacobianRank_eq_funDim`) is not known to have these two properties. The proof of the rank lemma builds such a batch (`hXne : ∀ i t, (X i * θ.E) t ≠ 0`), so a batch form of the lemma (∃ `X` with no zero row of `X i * θ.E`, and for small `τ ≠ 0`: `θ_τ ∈ 𝒪_X` and `P ≤ jacobianRank X θ_τ + dim V`) should be exported.
3. **Lemma 3.1 is formalized in two pieces, and only its lower bound.** The converse ("every `η = (E(Y + cI), ψ, −YD)` is flat"), the dimension `d(d−1)/2 + 1 + dim 𝒱` of the flat space, and the equality `fd(θ_τ) = P − d(d−1)/2 − 1` are not stated. The equality follows by adding `funDim_add_le_residual_rmsNorm_zero` (`E` of rank `d`), which exists.

**Checks asked for**

- Generic: every "at generic parameters" statement (Theorem A, Theorem B, both parts of Corollary C) is `∀ᵐ θ ∂μ` with `μ` any measure with `[μ.IsAddHaarMeasure]`; none is an existence statement or a statement on an open set. The measure-zero part of Lemma 3.3 is also for every additive Haar measure.
- Counts: `(L + 1) * Fintype.card d ^ 2` parses as `(L+1)·d²`. `Fintype.card d * (Fintype.card d - 1) / 2 + 1`: `d(d−1)` is even, so the natural-number division is exact, and `d − 1` is exact for `d ≥ 1` (the theorems have `d ≥ 2`). The equalities are written `funDim + count = P`, which is `fd = P − count` without truncated subtraction.
- `hΞ` of Lemma 2.2 can be met: `θ‡` with `lam = 3` and distinct `μ` in `(1/(2d), 1/d)`; this is `exists_rates_thetaDDaggerMlp` (proved), with `Ξ` a small perturbation of the all-ones matrix. `Depth/GeluN.lean` feeds exactly this term to Lemma 2.2.
- `hξ` of Lemma 3.2 can be met for every `d ≥ 2` and every number of hidden units: read columns `c_j = a_j e_1` with distinct `a_j > 0`, `ξ = e_1`, `ξ' = e_2`; then `(ξ c_j)² − (ξ' c_j)² = a_j²`. (The note's example `c_j = ±e_1 + ε_j` also works.)
- Multi-token form: hidden states are `T × d` matrices everywhere, with `[Nonempty T]` where needed. "`h ≠ 0`" is "no zero row", "nonzero input" is "no zero row of `x`". Lemma 2.1 takes all rows of `H` in the cone and `κ` below the rates of all rows. Lemma 2.2 asks (a) over all pairs (row, hidden unit) and (b) between all pairs of rows. For one token each is the note's statement. I found no place where the multi-token form changes the meaning.
- `funDim` at `ε = 0`: the sup over all finite batches of the rank of `fderiv` of the total map (derivative `0` where not differentiable). See point 1.

## File by file

### 1. `Depth/FrozenMlp.lean`

| Lean | Note | Verdict |
|---|---|---|
| `Arch.frozenMlp A` | "the network after `h_k` with all gates frozen, at the active sets of `θ‡` also when the weights move" | FAITHFUL. Fixed map = indicator of `A ℓ` on the pre-activations, `χ = id`; the active sets are data, so they stay when weights move. |
| `Params.toFrozenMlp` | "with the columns and rows of the current weights" | FAITHFUL (same matrices). |
| `frozenFrom θ A k ξ j` | "On the frozen ray from `h_k = tξ` the input of block `ℓ > k` is `t λ^{ℓ−k−1} ξ`" | FAITHFUL, for any `θ`: `ξ` up to index `k`, then one frozen block per step. Lean blocks are 0-based: block `ℓ : Fin L` reads `h_ℓ`, so `frozenFrom θ A k ξ ℓ.castSucc` is what block `ℓ` reads. I checked the off-by-one in both uses (Lemma 2.1: `k ≤ ℓ.castSucc`; Lemma 2.2: from `k.succ`, blocks with `k.succ ≤ ℓ.castSucc`). |
| `frozenFrom_zero`, `frozenFrom_succ`, `frozenFrom_self`, `frozenMlp_block_apply` | definitional | FAITHFUL (unfolding lemmas, proved). |

Extra hypotheses or conclusions: none. Header: the quote "`g°_k(n) = ∑_{j ∈ A} (n c_j) a_j`" is inside quotation marks, but the note has `∑_{j ≤ d_model}`. Small misquote.

### 2. `Depth/FrozenFarMlp.lean`: `exists_far_frozenMlp_gelu_rate` (Lemma 2.1)

(a) "Let `k ≤ L`, `ξ ∈ 𝒞`, let `η` be a direction of the weights of the blocks `k+1, …, L` and of `D`, and let `κ < ρ_k(ξ)/2`. There are numbers `ϱ, t₀ > 0` such that, for `t ≥ t₀`, the maps … extend to holomorphic maps on the rows `u ∈ ℂ^{1×d}` with `|u_i| ≤ ϱ` …, and there, at `h = t(ξ+u)`, `‖𝓑_{>k}(h) − 𝓑°_{>k}(h)‖ ≤ e^{−κt²}`, `‖𝐃_θ𝓑_{>k}(h)η − 𝐃_θ𝓑°_{>k}(h)η‖ ≤ e^{−κt²}`."

(b) DIFFERENT IN FORM: weaker in one respect, stronger in two. Not false, not vacuous.
- Weaker: `U` is real; there is no holomorphic extension and no bound at complex `u`.
- Stronger: a third clause bounds the difference of the derivatives in the hidden state, `≤ e^{−κs²}‖v‖`. The note derives this inside the proof of Lemma 2.2 from the complex bound by Cauchy's estimate. It is what Lemma 2.2 needs, and it holds by the note's argument (Cauchy gives a factor `1/(sϱ)`, absorbed by a slightly larger `κ`).
- Stronger: every `θ` that is `GoodForConesMlp`, not only `θ‡`; the rate is taken along the frozen ray of that `θ`.

(c) Hypotheses not in the note: none beyond the generality (`hθ`, `hH` are the note's "`ξ ∈ 𝒞`" at `θ‡`). `hκ` is `2κ < (n c_j)²` for every block `ℓ ≥ k`, row `t`, unit `j`: this is `κ < ρ_k(ξ)/2`, empty for `k = L` (`ρ_L = +∞`). `s₀` is not asked positive (harmless). `η` is a direction of all weights; the entries before block `k+1` do not enter. Order of quantifiers: `ϱ, s₀` after `θ, k, H, η, κ`, then `∀ s ≥ s₀, ∀ U`: as in the note. The norm is the entrywise sup norm, which is the note's `|u_i| ≤ ϱ`.

(d) Header: accurate. It says the statement is for real `u` and for every good `θ`.

### 3. `Depth/StepGeluN.lean`: `claim_castSucc_gelu_of_rates` (Lemma 2.2)

(a) "At `θ‡`, for `k < L`, Claim `(D_{k+1})` implies Claim `(D_k)`."

(b) STRONGER (more general); the note's lemma is the instance `θ‡`, given by `goodForConesMlp_thetaDDaggerMlp` and `exists_rates_thetaDDaggerMlp`. For every good `θ` and one matrix `Ξ` with rows in `C_k` that has (a) and (b), `(D_{k+1}) ⇒ (D_k)`.

(c) The hypothesis `hΞ` is the note's "the set `𝒪` is not empty", with one `Ξ` in the place of an open set (both conditions are open and the cone is open, so this is the same). (a) is `Function.Injective` on `T × hid k` of `(Ξ_t c_j)²`; (b) compares every row `t` with the frozen ray from every row `t'`. For one token these are the note's (a) and (b) word for word; (b) is empty for the last block. No independence over `ℚ` is asked. `Claim` is the library's `(D_k)` in the case (n): `SuffixFlat` quantifies over all `T × d` matrices `h`, which for token-wise blocks is (16) for all rows.

(d) Header: says the last part takes "a shorter route than the note's Step 3 of Lemma D.12 … the converse of the claim is not needed". Consistent with the file (no use of a converse lemma; (R3) and analytic continuation at lines 1127 and 1153). It names "the identity (22)" of the dimension paper, which the note does not quote; not checked.

### 4. `Depth/ThetaDoubleDagger.lean`

| Lean | Note | Verdict |
|---|---|---|
| `thetaDDaggerMlp ιE ιD c μ lam` | the display defining `θ‡` | FAITHFUL. `E = [I; 0]`, `D = [I 0]` through embeddings; read column of unit `c ℓ k` is `lam e_k`, of another unit `j` is `−lam μ_j 𝟙`; write rows `e_k` and `𝟙ᵀ`. `lam` and `μ` are parameters; the note's `λ = 3` and the interval are hypotheses of the theorems. |
| `goodForConesMlp_thetaDDaggerMlp` | "For `n ∈ 𝒞`, `n c_j = λ n_j > 0` for `j ≤ d` and `n c_j < 0` for `j > d`. So the active hidden units are `1, …, d`" and "(R1): `E`, `D` and every `V^ℓ` contain the identity matrix" | FAITHFUL, STRONGER in scope: every `lam > 0` and every `μ > 0`. |
| `frozenMlp_thetaDDaggerMlp` | "`g°_ℓ(n) = λ n`" | FAITHFUL (every `lam`, every `μ`). |
| `exists_rates_thetaDDaggerMlp` | "The set `𝒪` is open. It is not empty: at `ξ = 𝟏ᵀ` … (b) holds near `𝟏ᵀ`, and (a) fails there only on finitely many quadrics" | FAITHFUL in the multi-token form: for `lam = 3`, `μ` in `(1/(2d), 1/d)` and injective off the image of `c ℓ`, a matrix `Ξ` with rows in the orthant, (a) over rows and units, (b) between rows. Its conclusion is literally the hypothesis `hΞ` of Lemma 2.2. Existence of one point, not openness (not needed). |
| `exists_mu_thetaDDaggerMlp` | "choose `q_ℓ − d` distinct numbers … in the open interval `(1/(2d), 1/d)`" | FAITHFUL. |

Hypotheses not in the note: `[Nonempty d]` (the note has `d ≥ 2`). Header: accurate.

### 5. `Depth/GeluN.lean`

**`exists_regular_claim_gelu`.** (a) "`θ‡` is regular. … By Lemma D.5, `(D_L)` holds at `θ‡`, and by Lemma 2.2, applied for `k = L−1, …, 0`, so does `(D_0)`." (b) DIFFERENT IN FORM BUT EQUIVALENT for its use: an existence statement (`∃ θ, Regular ∧ Claim 0`), `θ‡` is not named in the statement (precedent: `(D_0)` at `θ†`). (c) Asks `d ≥ 1` where the note has `d ≥ 2`; `L` may be `0`. (d) Nothing.

**`ae_funDim_gelu_skipless` (Theorem A).** (a) "Let `d_in, d_out ≥ d_model ≥ 2`, and consider skipless networks without normalization and without biases whose `L ≥ 1` blocks are GELU blocks, each with at least `d_model` hidden units. At generic parameters the functional dimension is `P − (L+1) d_model²`." (b) FAITHFUL. (c) `[Nonempty T]` (at least one token). `L = 0` is allowed (the note: `L ≥ 1`); the statement is true there (`fd = P − d²` for `x ↦ xED`). Stream matrices `0` = skipless, `χ = id`. No extra conclusion. (d) Header: the quoted text of Conjecture 1 is not in the note (the note only says "This is Conjecture 1 of the dimension paper (page 9)"); I could not check it. The rest is accurate.

### 6. `OneBlock/GeluSphereParallel.lean`

**`blockDirRow σ σ' W V ψW ψV n`.** Note: "`𝐃_θ g(n) ψ = σ(nW) ψ_V + (σ'(nW) ⊙ nψ_W) V`". FAITHFUL. `σ'` is a separate argument; the theorem uses `geluDeriv = Φ(z) + zφ(z)`, which is the derivative of `gelu` (`hasDerivAt_gelu`).

**`eq_zero_of_blockDirRow_gelu_parallel` (Lemma 3.2).** (a) "Let `d_model ≥ 2`, `W ∈ ℝ^{d×Q}` with the columns `c_j`, and `V ∈ ℝ^{Q×d}` with the rows `a_j ≠ 0`. Suppose that there are orthonormal rows `ξ₀, ξ'₀` such that the numbers `(ξ₀c_j)² − (ξ'₀c_j)²`, `j = 1, …, Q`, are positive and pairwise distinct. Then `𝒱(W, V) = {0}`." (b) FAITHFUL. `𝒱 = {0}` is written out: if for every `n` with `n ⬝ n = d` there is `m` with `blockDirRow … n = m • n`, then `ψW = 0 ∧ ψV = 0`. (c) None. `hd` is the note's `d ≥ 2`. Any finite index type `q` (also empty). `hξ` can be met: see above. (d) Header: accurate (rate `(d/8)((ξc_j)² − (ξ'c_j)²)` is the note's `e^{−dρ_jt²/8}`).

### 7. `Residual/SmallWritesRMSZero.lean` (Lemma 3.1)

(a) "Let `d_model ≥ 2`, `d_in, d_out ≥ d_model`, let `E` and `D` have rank `d_model`, and let the blocks have any weights `W^ℓ, V^ℓ`. … If `𝒱(W, V) = {0}`, then for all small `τ ≠ 0` the residual network has functional dimension `P − d_model(d_model − 1)/2 − 1` at `θ_τ`."

**`exists_co_of_smallWritesLimitNorm_rmsNorm_zero` (Steps 1 and 2).** Note: "`Y` is antisymmetric. Hence `k(x) = hY + μ(x)h`", "`η_E = E(Y + cI)`", "`𝐃_θ g(n) ψ ∈ ℝ n` for every `n ∈ 𝕊`", and `η_D = −YD` from Step 1. (b) FAITHFUL to the forward direction of Steps 1 and 2; WEAKER than the proof's full statement because the converse and the dimension count are not stated (point 3). I checked that it is true as stated: for any fixed maps `f_ℓ`, differentiable or not, the wide-block term depends on `x` only through `N_0(xE)`, which is unchanged on rays, so the note's ray argument applies row by row; rows of `x` can be chosen freely since the hypothesis is for all `x` with no zero row of `xE`. (c) Hypotheses: `χ = rmsNorm 0`, `d ≥ 2`, `E` and `D` of rank `d`, `[Nonempty T]`: all in the note. Arbitrary architecture (the note: MLP blocks; its remark says only the form `h ↦ h + g(N_0(h))` is used). The last clause is stated at `n = N_0(xE)` for every admissible `x`, row by row; since `E` has rank `d` this is "for every `n ∈ 𝕊`".

**`eventually_funDim_smallWrites_ge_rmsNorm_zero` ("The rank").** Note: "Some finite batch `X` has `ker J_0` equal to the space of flat directions. … for small `τ ≠ 0`, `rank J_τ = rank J_τS_τ ≥ rank J_0`." (b) FAITHFUL to the lower bound, in the form "flat directions inside a subspace `V` ⇒ `P ≤ funDim(θ_τ) + dim V`" (as `eventually_funDim_smallWrites_ge_norm` for `ε > 0`). "For all small `τ ≠ 0`" is `∀ᶠ τ in 𝓝[≠] 0`. WEAKER than the note in that the batch and `θ_τ ∈ 𝒪_X` are not in the conclusion (point 2) and `funDim` is the total one. (c) `hf`: real-analytic blocks (true for GELU). No rank hypothesis here.

(d) Header: accurate; it says the two parts are stated separately and that `funDim` is that of the total network. It does not say that the converse and the upper bound of the lemma are left out.

### 8. `Residual/DomainZeroResidual.lean` (Lemma 3.3)

(a) "Let `X` be a finite batch of nonzero inputs and `𝒪_X` the set of parameters at which no hidden state `h_0, …, h_L` of the residual network vanishes on `X`. Then `𝒪_X` is open and connected, its complement has measure zero, and the outputs on `X` are real-analytic on `𝒪_X`."

| Lean | Verdict |
|---|---|
| `hiddenNonzeroRes σ hid X k` | FAITHFUL: no row of `h_0, …, h_k` vanishes at any input of the batch; `𝒪_X` is `k = Fin.last L`; stream matrices `1`. |
| `isOpen_hiddenNonzeroRes` | FAITHFUL, STRONGER in scope: every `𝒪^k`, any real-analytic `σ`, any batch, no `d ≥ 2`. True (each `h_k` is continuous on the open set `𝒪^{k−1}`). |
| `measure_compl_hiddenNonzeroRes` | FAITHFUL: `d ≥ 2`, inputs without a zero row, every additive Haar measure, every `𝒪^k`, any real-analytic `σ`, any widths. |
| `isConnected_hiddenNonzeroRes` | FAITHFUL: `𝒪_X` connected (and so nonempty), `d ≥ 2`, inputs without a zero row. |
| `analyticOnNhd_evalBatch_hiddenNonzeroRes` | FAITHFUL: `evalBatch` is analytic at every point of `𝒪_X`; no hypothesis on `X` or `d`. |

(c) No hypothesis beyond the note's (`d ≥ 2` is the note's standing assumption; "nonzero input" is "no zero row"). General real-analytic `σ` in the place of GELU: the note's proof uses nothing else, as the header says. (d) The docstring of `isConnected_hiddenNonzeroRes` reads "`𝒪_X` is open and connected"; the statement is connectedness only (openness is the first theorem). Header otherwise accurate.

### 9. `Residual/DepthGeluRMSZero.lean` (Theorem B)

**`exists_batch_jacobianRank_gelu_residual_rmsNorm_zero`.** (a) "by Lemma 3.1 the Jacobian at `θ_τ`, for a small `τ ≠ 0`, has the rank `P − d_model(d_model − 1)/2 − 1` on a finite batch `X` of nonzero inputs, with `θ_τ ∈ 𝒪_X`." (b) WEAKER in form: the conclusion is `P ≤ jacobianRank X θ + (d(d−1)/2 + 1)`, the lower bound only; and `θ` is some parameter (existence), not named as `θ_τ`. Enough for Theorem B. (c) `[Nonempty T]`; any widths, also `L = 0`. (d) The docstring says "has the rank `P − (d(d−1)/2 + 1)`"; the statement says "at least". Equality would need `E` of rank `d`, which the statement does not record.

**`ae_funDim_gelu_residual_rmsNorm_zero` (Theorem B).** (a) "Let `d_in, d_out ≥ d_model ≥ 2`, and consider residual pre-RMSNorm networks with `ε = 0` and without biases whose `L ≥ 1` blocks are GELU blocks of any widths. At generic parameters the functional dimension is `P − d_model(d_model − 1)/2 − 1`." (b) FAITHFUL for Lean's total network: `∀ᵐ θ ∂μ`, every additive Haar measure, any widths (no `hhid`), stream matrices `1`, `χ = rmsNorm 0`, count exact. In the paper's own sense it gives the upper bound only (point 1); the twin with a batch in the domain is not stated. (c) `[Nonempty T]`; `L = 0` allowed (true there: `x ↦ N_0(xE)D`). (d) Header: accurate, and it says that `funDim` is that of the total network. The sentence in brackets about reads `a_j e_1` is outside the quotation marks and is correct.

### 10. `Residual/ExactGainGelu.lean` (Corollary C)

(a) "Let every block be a GELU block with at least `d_model` hidden units, `d_in, d_out ≥ d_model ≥ 2`, and no biases. At generic parameters the skips raise the functional dimension by exactly `L d_model²` without normalization, and by exactly `L(d_model(d_model−1)/2 + 1)` under pre-RMSNorm with `ε = 0`."

**`ae_funDim_gelu_residual_eq_add`.** FAITHFUL: at almost every `θ` (every Haar measure), `funDim` with stream `1` = `funDim` with stream `0` + `L * d²`, the same weights in both networks (as `Residual/ExactGain.lean`). Hypotheses are the note's, plus `[Nonempty T]`.

**`ae_funDim_gelu_residual_rmsNorm_zero_eq_add`.** FAITHFUL for Lean's total networks (both sides); count `L * (d(d−1)/2 + 1)` exact. Same remark as point 1 for the paper's own sense.

(c) The third sentence of the corollary ("For `L = 1` the second value is the lower bound … now attained") is the case `L = 1` of the second theorem; not a separate statement. (d) Header: accurate.

## Summary table

| # | Statement | Verdict | One line |
|---|---|---|---|
| 1 | `Arch.frozenMlp`, `Params.toFrozenMlp` | FAITHFUL | frozen network at fixed active sets, same weights |
| 1 | `frozenFrom` | FAITHFUL | the frozen ray for any `θ`; indices checked |
| 1 | `frozenFrom_zero`, `_succ`, `_self`, `frozenMlp_block_apply` | FAITHFUL | unfolding lemmas; header misquotes `∑_{j ≤ d}` as `∑_{j ∈ A}` |
| 2 | `exists_far_frozenMlp_gelu_rate` (Lemma 2.1) | DIFFERENT IN FORM | real `u` only (weaker); adds the bound for the derivative in `h` and holds for every good `θ` (stronger) |
| 3 | `claim_castSucc_gelu_of_rates` (Lemma 2.2) | STRONGER | any good `θ` with one `Ξ` having (a), (b); `θ‡` satisfies `hΞ` |
| 4 | `thetaDDaggerMlp` | FAITHFUL | `θ‡` with `lam`, `μ` as parameters |
| 4 | `goodForConesMlp_thetaDDaggerMlp` | FAITHFUL (wider scope) | every `lam > 0`, `μ > 0` |
| 4 | `frozenMlp_thetaDDaggerMlp` | FAITHFUL | `g°(n) = lam n` |
| 4 | `exists_rates_thetaDDaggerMlp` | FAITHFUL | "`𝒪` is not empty" at `lam = 3`, multi-token; equals `hΞ` |
| 4 | `exists_mu_thetaDDaggerMlp` | FAITHFUL | distinct `μ` in `(1/(2d), 1/d)` |
| 5 | `exists_regular_claim_gelu` | EQUIVALENT IN FORM | existence of a regular `θ` with `(D_0)`; `d ≥ 1` |
| 5 | `ae_funDim_gelu_skipless` (Theorem A) | FAITHFUL | `∀ᵐ`, every Haar measure, `(L+1)·d²`; also `L = 0` |
| 6 | `blockDirRow` | FAITHFUL | `σ(nW)ψ_V + (σ'(nW) ⊙ nψ_W)V` |
| 6 | `eq_zero_of_blockDirRow_gelu_parallel` (Lemma 3.2) | FAITHFUL | `hξ` met by `c_j = a_j e_1`, `ξ = e_1`, `ξ' = e_2` |
| 7 | `exists_co_of_smallWritesLimitNorm_rmsNorm_zero` | FAITHFUL to Steps 1–2, forward direction | converse and dimension count not stated; any architecture |
| 7 | `eventually_funDim_smallWrites_ge_rmsNorm_zero` | WEAKER | lower bound on the total `funDim`; no batch, no `θ_τ ∈ 𝒪_X` in the conclusion |
| 8 | `hiddenNonzeroRes` | FAITHFUL | `𝒪^k`, `𝒪_X = 𝒪^L` |
| 8 | `isOpen_hiddenNonzeroRes` | FAITHFUL (wider scope) | every `𝒪^k`, any analytic `σ` |
| 8 | `measure_compl_hiddenNonzeroRes` | FAITHFUL | every Haar measure, `d ≥ 2`, no zero row |
| 8 | `isConnected_hiddenNonzeroRes` | FAITHFUL | docstring also says "open" |
| 8 | `analyticOnNhd_evalBatch_hiddenNonzeroRes` | FAITHFUL | analytic on `𝒪_X` |
| 9 | `exists_batch_jacobianRank_gelu_residual_rmsNorm_zero` | WEAKER in form | rank "at least" (docstring: "has the rank"); existence, `θ ∈ 𝒪_X` |
| 9 | `ae_funDim_gelu_residual_rmsNorm_zero` (Theorem B) | FAITHFUL for the total network | paper's own sense needs the batch twin (not stated) |
| 10 | `ae_funDim_gelu_residual_eq_add` (Cor. C, no norm) | FAITHFUL | same weights, `L·d²` |
| 10 | `ae_funDim_gelu_residual_rmsNorm_zero_eq_add` (Cor. C, ε = 0) | FAITHFUL for the total network | `L·(d(d−1)/2 + 1)`, exact |

Not done: no build, no axiom check; the proofs were not read except where named above; quotes from the dimension paper that the note does not repeat were not checked.
