import NanoRecord.Model.Kernel
import NanoRecord.Model.Differentiable

/-!
# Proposition 1, third sentence

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Proposition 1: "So the
functional dimension of the record model is at most `Par − 𝒩` at almost all weights at which
these values have `‖v‖² > 10⁻⁸` on the inputs." Its proof is Step 10 of Appendix B.1.

The parameters are read in a linear chart `e : E ≃ₗ[ℝ] Params` from a normed space `E` of finite
dimension, and "almost all" is for an additive Haar measure on `E`, as in `Model/GenericAE.lean`.
The inputs are finitely many sequences `z_k`, each with its constants `c k`. The Jacobian of
`θ ↦ (F_θ(z_k))_k` at `θ = e x` is the Fréchet derivative at `x` of
`y ↦ (forward (c k) (e y) (z k))_k`, and its rank is the dimension of the range of this
derivative. The space of `Params` has ten entries that `forward` does not read
(`forward_unread`, `Model/Kernel.lean`), so `Par = finrank ℝ E − 10`, and the bound
`rank ≤ Par − 𝒩` is written `rank + 𝒩 + 10 ≤ finrank ℝ E`.

* `ae_rank_jacobian_le`: for `ε > 0`, a differentiable activation of the small nets, and gates
  that read leading channels in first groups: for almost all `θ`, if every value of the layers 1
  and 3 has `‖v‖² > 10⁻⁸` at `θ` on the sequences, then `θ ↦ (F_θ(z_k))_k` is differentiable at
  `θ` and the rank of its Jacobian is at most `Par − 𝒩`.
* `ae_rank_jacobian_le_record`: the same at the sizes of the record, where `𝒩 = 204,027`.

The `θ` at which the values are above the threshold on the sequences form an open set of
positive measure (`isOpen_valuesAbove`, `Model/Differentiable.lean`; `measure_valuesAbove_pos`,
`Model/Nonempty.lean`), so these statements are about more than a set of measure zero.
-/

namespace NanoRecord

open Matrix MeasureTheory

variable {P pl hid V NB F cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype NB] [Fintype F] [Fintype cs] [Fintype cg]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Proposition 1, third sentence.** Let `ε > 0`, let the activation of the small nets be
differentiable, and let the gates read leading channels in first groups. For almost all `θ`: if
every value of the layers 1 and 3 has `‖v‖² > 10⁻⁸` at `θ` on the sequences `z_k`, then
`θ ↦ (F_θ(z_k))_k` is differentiable at `θ`, and the rank of its Jacobian is at most
`Par − 𝒩`. -/
theorem ae_rank_jacobian_le [Nonempty P] [Nonempty pl] [Nonempty V] [Nonempty F]
    [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] {n : ι → ℕ} (c : ∀ k, Consts (n k) P pl V NB cs cg)
    (hε : ∀ k, 0 < (c k).ε) (hact : ∀ k, Differentiable ℝ (c k).act)
    (hlead : ∀ k j, ((c k).leadG j).2.1 = 0) (z : ∀ k, Fin (n k) → V) :
    ∀ᵐ x ∂μ, (∀ k, ValuesAbove1 (c k) (e x) (z k)) → (∀ k, ValuesAbove3 (c k) (e x) (z k)) →
      DifferentiableAt ℝ (fun (y : E) (k : ι) => forward (c k) (e y) (z k)) x ∧
      Module.finrank ℝ (LinearMap.range
          (fderiv ℝ (fun (y : E) (k : ι) => forward (c k) (e y) (z k)) x).toLinearMap)
        + symCount (Fintype.card P) (Fintype.card pl) (Fintype.card hid) (Fintype.card F) + 10
        ≤ Module.finrank ℝ E := by
  filter_upwards [ae_finrank_range_fderiv_add_le e μ c hlead z] with x hx hv1 hv3
  have hd := differentiableAt_forward_batch e c hε hact z x hv1 hv3
  exact ⟨hd, hx hv1 hv3 hd⟩

/-- **Proposition 1, third sentence, at the sizes of the record:** three pairs of heads, 32
planes of the rotation, 2816 hidden units and 64 hidden features of the small nets, where
`𝒩 = 204,027`. -/
theorem ae_rank_jacobian_le_record {V NB cs cg : Type*} [Fintype V] [Fintype NB] [Fintype cs]
    [Fintype cg] [Nonempty V] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] Params (Fin 3) (Fin 32) (Fin 2816) V NB (Fin 64) cs cg)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (c : ∀ k, Consts (n k) (Fin 3) (Fin 32) V NB cs cg)
    (hε : ∀ k, 0 < (c k).ε) (hact : ∀ k, Differentiable ℝ (c k).act)
    (hlead : ∀ k j, ((c k).leadG j).2.1 = 0) (z : ∀ k, Fin (n k) → V) :
    ∀ᵐ x ∂μ, (∀ k, ValuesAbove1 (c k) (e x) (z k)) → (∀ k, ValuesAbove3 (c k) (e x) (z k)) →
      DifferentiableAt ℝ (fun (y : E) (k : ι) => forward (c k) (e y) (z k)) x ∧
      Module.finrank ℝ (LinearMap.range
          (fderiv ℝ (fun (y : E) (k : ι) => forward (c k) (e y) (z k)) x).toLinearMap)
        + 204027 + 10 ≤ Module.finrank ℝ E := by
  have h := ae_rank_jacobian_le e μ c hε hact hlead z
  simp only [Fintype.card_fin, symCount_record] at h
  exact h

end NanoRecord
