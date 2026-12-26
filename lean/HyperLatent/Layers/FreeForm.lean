import HyperLatent.Layers.Spec
import HyperLatent.General.Free

/-!
# A layer with free numbers

Paper, Appendix B.2. The attention weights of a layer and the numbers `ϰ`, `ϰ'` of its hidden units
are the *numbers* of the layer. When some matrices of the layer are multiplied by a scale `λ` ("We
scale a group by a number `λ > 0`"), the "output of the layer and all its derivatives are then
polynomials in `λ` and `1/λ` whose coefficients are analytic in `u` and in the numbers of the
group", and the numbers are free in the sense of Lemma 6 (`FreeOn`,
`HyperLatent/General/Free.lean`). "We write `𝓛(v; w)` for the output of a layer at free numbers `w`,
and `D𝓛(v; w)[p]` for its derivative at `v` along `p`, which is a polynomial in `w`."

`FreeForm s q t e₀ sym` is all that the proofs of Theorems 2, 4 and 5 use of a layer `s` at good
weights `q`, for the token `t` of the scope:

* the numbers `y`, one point of a space `Y t'` for every token `t'`; the output `o (v, y)`; the
  derivative in the weights `P₀ + λ P₁` and in the input `V₀ + λ V₁`, at the scale `λ`;
* the numbers are free near the states whose rows are positive multiples of the row `e₀`;
* `finrank_flat_le`: if a direction of the weights moves the output, at free numbers, by something
  that does not depend on the numbers, it lies in a space of dimension `sym` (the steps "Hidden
  units", "Heads" and "One MLA layer" of the proof of Theorem 2);
* `sees`: Lemma 10 (What a layer sees) at the weights `q`;
* `reaches`: Lemma 11 (What a layer reaches) at the weights `q`;
* `radial`: the step "All `ξ_k` vanish" of the proof of Lemma 12.

The words "almost all `v`" in Lemma 10 and "almost every fixed row `v_t`" in Lemma 11 mean here:
where the analytic function `g`, which is not zero everywhere, does not vanish. The paper has the
two lemmas for almost all weights of the layer. The theorems need them only at the weights that
their proofs choose, and of the matrix `B` of Lemma 10 only that it is not zero; so `B` is a field
here. In the constructions it is the matrix of the paper: the columns `g_j` of all hidden units,
`[W_V,1 | … | W_V,H]`, or `W_DKV`. `HyperLatent/Layers/Sees.lean` proves both lemmas as the paper
states them.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d]

/-- The direction `(1 - ‖v_t‖²/d) v_t` at every token: under pre-RMSNorm the input `v = N(u)` of a
layer moves along multiples of it when the rows of `u` are multiplied by numbers. -/
noncomputable def radialDir (v : Matrix T d ℝ) : Matrix T d ℝ :=
  Matrix.of fun t => (1 - (v t ⬝ᵥ v t) / (Fintype.card d : ℝ)) • v t

/-- **A layer `s` with free numbers at the weights `q`** (see the header of this file). -/
structure FreeForm (s : LayerSpec T d) (q : s.Wt) (t : T) (e₀ : d → ℝ) (sym : ℕ) where
  /-- The space of the numbers of a token. -/
  Y : T → Type
  [normedY : ∀ t', NormedAddCommGroup (Y t')]
  [spaceY : ∀ t', NormedSpace ℝ (Y t')]
  /-- The weights at the scale `λ`. -/
  scale : ℝ → s.Wt →ₗ[ℝ] s.Wt
  /-- The numbers of the layer at the scale `λ`. -/
  num : ℝ → Matrix T d ℝ → ∀ t', Y t'
  /-- The output at free numbers. -/
  o : Matrix T d ℝ × (∀ t', Y t') → Matrix T d ℝ
  /-- The derivative in the weights at free numbers is `P₀ + λ P₁`. -/
  P₀ : Matrix T d ℝ × (∀ t', Y t') → s.Wt →ₗ[ℝ] Matrix T d ℝ
  P₁ : Matrix T d ℝ × (∀ t', Y t') → s.Wt →ₗ[ℝ] Matrix T d ℝ
  /-- The derivative in the input at free numbers is `V₀ + λ V₁`. -/
  V₀ : Matrix T d ℝ × (∀ t', Y t') → Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ
  V₁ : Matrix T d ℝ × (∀ t', Y t') → Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ
  /-- The columns of the matrix `B` of Lemma 10. -/
  rB : Type
  [fintypeB : Fintype rB]
  /-- The matrix `B` of Lemma 10: the layer sees a direction `p` at the token `t` through `p B`. -/
  B : Matrix d rB ℝ
  /-- The analytic function whose zeros are the exceptional inputs of Lemmas 10 and 11. -/
  g : Matrix T d ℝ → ℝ
  scale_injective : ∀ lam, 0 < lam → Function.Injective (scale lam)
  /-- At the scale `λ` the output is `o` at the numbers of the layer. -/
  out_eq : ∀ lam, 0 < lam → ∀ v, s.out (scale lam q) v = o (v, num lam v)
  fderiv_weights : ∀ lam, 0 < lam → ∀ v η,
    fderiv ℝ (fun q' => s.out q' v) (scale lam q) (scale lam η)
      = P₀ (v, num lam v) η + lam • P₁ (v, num lam v) η
  fderiv_input : ∀ lam, 0 < lam → ∀ v p,
    fderiv ℝ (s.out (scale lam q)) v p = V₀ (v, num lam v) p + lam • V₁ (v, num lam v) p
  analytic_num : ∀ lam, 0 < lam → AnalyticOnNhd ℝ (num lam) Set.univ
  analytic_o : AnalyticOnNhd ℝ o Set.univ
  analytic_P₀ : ∀ η, AnalyticOnNhd ℝ (fun x => P₀ x η) Set.univ
  analytic_P₁ : ∀ η, AnalyticOnNhd ℝ (fun x => P₁ x η) Set.univ
  analytic_V₀ : ∀ p, AnalyticOnNhd ℝ (fun x => V₀ x p) Set.univ
  analytic_V₁ : ∀ p, AnalyticOnNhd ℝ (fun x => V₁ x p) Set.univ
  /-- **Lemma 6 for the layer:** the numbers are free near the states whose rows are positive
  multiples of `e₀`. -/
  free : ∀ c : T → ℝ, (∀ t', 0 < c t') →
    ∃ N ∈ 𝓝 (Matrix.of fun t' => c t' • e₀ : Matrix T d ℝ), FreeOn N num
  /-- The output of a token depends on the numbers of this token only. -/
  local_o : ∀ v y t' (z : Y t') t'', t'' ≠ t' → o (v, Function.update y t' z) t'' = o (v, y) t''
  /-- **Nothing but the symmetries of the layer** moves the output by something that does not depend
  on the numbers. -/
  finrank_flat_le : ∀ V : Submodule ℝ s.Wt,
    (∀ η ∈ V, ∀ v y y', (P₀ (v, y) + P₁ (v, y)) η = (P₀ (v, y') + P₁ (v, y')) η) →
      Module.finrank ℝ V ≤ sym
  B_ne_zero : B ≠ 0
  analytic_g : AnalyticOnNhd ℝ g Set.univ
  g_ne_zero : ∃ v, g v ≠ 0
  /-- **Lemma 10 (What a layer sees),** at the weights `q`. -/
  sees : ∀ v, g v ≠ 0 → ∀ p : Matrix T d ℝ, (∀ t', t' ≠ t → p t' = 0) →
    (∀ y y', (V₀ (v, y) + V₁ (v, y)) p t = (V₀ (v, y') + V₁ (v, y')) p t) → p t ᵥ* B = 0
  /-- **Lemma 11 (What a layer reaches),** at the weights `q`: at a fixed row `v_t`, the differences
  of the outputs at free numbers that differ at the token `t` only span `ℝ^d`. -/
  reaches : ∀ v, g v ≠ 0 → Submodule.span ℝ {r : d → ℝ | ∃ v' : Matrix T d ℝ, v' t = v t ∧
    ∃ (y : ∀ t', Y t') (z : Y t), r = o (v', Function.update y t z) t - o (v', y) t} = ⊤
  /-- **The step "All `ξ_k` vanish" of the proof of Lemma 12.** -/
  radial : ∀ (η : s.Wt) (ξ : ℝ),
    (∀ v y y', (P₀ (v, y) + P₁ (v, y)) η + ξ • (V₀ (v, y) + V₁ (v, y)) (radialDir v)
      = (P₀ (v, y') + P₁ (v, y')) η + ξ • (V₀ (v, y') + V₁ (v, y')) (radialDir v)) → ξ = 0

attribute [instance] FreeForm.normedY FreeForm.spaceY FreeForm.fintypeB

end HyperLatent
