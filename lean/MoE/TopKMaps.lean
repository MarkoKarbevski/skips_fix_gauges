import MoE.Maps
import MoE.TopK

/-!
# The maps of a mixture of experts with top-`k` routing

The maps of `MoE/Maps.lean` and a change of basis of the hidden states also keep the function of a
layer with top-`k` routing, at every input without ties: they only add a common number to the
logits of a token, so the same experts are selected.

* `TopK.sel_eq`: the selection depends only on which logits are larger.
* `topkMoE_maps`: **a layer with top-`k` routing** with the input `v G` and the weights
  `G⁻¹ (R + u 1ᵀ)`, `G⁻¹ C`, `G⁻¹ V diag(g)`, `diag(g)⁻¹ W G'` has the output `𝓛(v) G'`.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {X : Type} [Fintype X] {k : ℕ}

/-- **The selection depends only on which logits are larger:** if the logits `z'` of the experts
that `z` selects are larger than those of all others, then `z'` selects the same experts. -/
theorem TopK.sel_eq (r : TopK X k) {z z' : X → ℝ}
    (h : ∀ x ∈ r.sel z, ∀ y ∉ r.sel z, z' y < z' x) : r.sel z' = r.sel z := by
  classical
  have h1 : r.sel z ⊆ r.sel z' := by
    intro x hx
    by_contra hx'
    have h2 : ¬ r.sel z' ⊆ r.sel z := fun h3 => by
      have h4 := Finset.eq_of_subset_of_card_le h3 (by rw [r.card_sel, r.card_sel])
      exact hx' (h4 ▸ hx)
    obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 h2
    exact absurd (h x hx y hy') (not_lt.2 (r.largest z' y hy x hx'))
  exact (Finset.eq_of_subset_of_card_le h1 (by rw [r.card_sel, r.card_sel])).symm

/-- **The maps of the layer with top-`k` routing** (see the header), at an input without ties. The
new input has no ties either. -/
theorem topkMoE_maps {T J d : Type} [Fintype T] [Fintype J] [Fintype d] [DecidableEq d] (ρ : Rule)
    (r : TopK X k) (ex : J → X) (R : Matrix d X ℝ) (C V : Matrix d J ℝ) (W : Matrix J d ℝ)
    {v : Matrix T d ℝ} (hv : (topkMoE T d .silu (ρ.gating X) r ex).calm (R, (C, V)) v)
    {G : Matrix d d ℝ} (hG : IsUnit G.det) (G' : Matrix d d ℝ) {u : d → ℝ}
    (hu : ρ = .sigmoidSelected → u = 0) {g : J → ℝ} (hg : ∀ j, g j ≠ 0) :
    (topkMoE T d .silu (ρ.gating X) r ex).calm
        (G⁻¹ * (Matrix.of fun i x => R i x + u i),
          (G⁻¹ * C, G⁻¹ * Matrix.of fun i j => g j * V i j)) (v * G) ∧
      (topkMoE T d .silu (ρ.gating X) r ex).out
          ((G⁻¹ * (Matrix.of fun i x => R i x + u i),
            (G⁻¹ * C, G⁻¹ * Matrix.of fun i j => g j * V i j)),
              (Matrix.of fun j l => W j l / g j) * G') (v * G)
        = (topkMoE T d .silu (ρ.gating X) r ex).out ((R, (C, V)), W) v * G' := by
  -- the change of basis cancels
  have h1 : ∀ {n : Type} (M : Matrix d n ℝ), v * G * (G⁻¹ * M) = v * M := fun M => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, Matrix.mul_nonsing_inv G hG, Matrix.one_mul]
  -- the logits get a common shift
  have h2 : ∀ t, (v * Matrix.of fun i x => R i x + u i) t = fun x => (v * R) t x + v t ⬝ᵥ u := by
    intro t
    funext x
    show ∑ i, v t i * (R i x + u i) = ∑ i, v t i * R i x + ∑ i, v t i * u i
    simp only [mul_add, Finset.sum_add_distrib]
  have h3 : ∀ t, r.sel ((v * Matrix.of fun i x => R i x + u i) t) = r.sel ((v * R) t) := by
    intro t
    rw [h2]
    exact r.sel_eq fun x hx y hy => by
      have := hv t x hx y hy
      show (v * R) t y + _ < (v * R) t x + _
      exact add_lt_add_left this _
  refine ⟨fun t => ?_, ?_⟩
  · show r.NoTie ((v * G * (G⁻¹ * Matrix.of fun i x => R i x + u i)) t)
    rw [h1]
    intro x hx y hy
    rw [h3] at hx hy
    have := hv t x hx y hy
    rw [h2]
    show (v * R) t y + _ < (v * R) t x + _
    exact add_lt_add_left this _
  · have h4 : ∀ (F F' : Matrix T J ℝ), (∀ t j, F t j = g j * F' t j) →
        F * ((Matrix.of fun j l => W j l / g j) * G') = F' * W * G' := by
      intro F F' hF
      rw [← Matrix.mul_assoc]
      refine congrArg (· * G') (Matrix.ext fun t l => Finset.sum_congr rfl fun j _ => ?_)
      show F t j * (W j l / g j) = F' t j * W j l
      have := hg j
      rw [hF]
      field_simp
    refine h4 _ _ fun t j => ?_
    show (ρ.gating X).p (r.sel ((v * G * (G⁻¹ * Matrix.of fun i x => R i x + u i)) t))
        ((v * G * (G⁻¹ * Matrix.of fun i x => R i x + u i)) t) (ex j)
          * (Skips.silu ((v * G * (G⁻¹ * C)) t j)
            * (v * G * (G⁻¹ * Matrix.of fun i j => g j * V i j)) t j)
      = g j * ((ρ.gating X).p (r.sel ((v * R) t)) ((v * R) t) (ex j)
          * (Skips.silu ((v * C) t j) * (v * V) t j))
    rw [h1, h1, h1, h3, h2, ρ.gate_shift _ _ fun h => by rw [hu h]; exact dotProduct_zero _]
    have h5 : (v * Matrix.of fun i j => g j * V i j) t j = g j * (v * V) t j := by
      show ∑ i, v t i * (g j * V i j) = g j * ∑ i, v t i * V i j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [h5]
    ring

end MoE
