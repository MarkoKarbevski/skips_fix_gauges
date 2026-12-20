import SkipsLean.Depth.StepGeluN
import SkipsLean.Depth.ThetaDoubleDagger
import SkipsLean.Dimension.GenericRank

/-!
# Skipless GELU networks without normalization: the bound is attained at any depth

Note of 21 December 2026 ("GELU networks: the two cases left open"), Theorem A: "Let
`d_in, d_out ≥ d_model ≥ 2`, and consider skipless networks without normalization and without
biases whose `L ≥ 1` blocks are GELU blocks, each with at least `d_model` hidden units. At generic
parameters the functional dimension is `P − (L+1) d_model²`." This is Conjecture 1 of the
dimension paper ("Without normalization, networks of GELU blocks, each with at least `d_model`
hidden units, satisfy the equality condition").

The proof (Section 2.4 of the note): "`θ‡` is regular. […] By Lemma D.5, `(D_L)` holds at `θ‡`,
and by Lemma 2.2, applied for `k = L−1, …, 0`, so does `(D_0)`. By Proposition D.4 the Jacobian at
`θ‡` has the rank `P − (L+1) d_model²` on a finite batch `X`. The outputs on `X` are real-analytic
in `θ ∈ ℝ^P`, so a minor of this size vanishes only on a set of measure zero, and the rank on `X`
is at least `P − (L+1) d_model²` at almost every `θ`. It is at most this value on every batch where
`E` and every `V^ℓ` have rank `d_model` (the bound (13))."

Stated here: `(D_0)` at a regular parameter (`θ‡`), and the theorem for every additive Haar
measure, with at least one token. As in `Depth/Tanh.lean`, Lean's `funDim` is the functional
dimension of the paper.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)]

/-- **Section 2.4 of the note, first part:** for `d_in, d_out ≥ d ≥ 1` and at least `d` hidden
units in every block, there is a regular parameter of a network of GELU blocks without
normalization (`θ‡`) at which Claim `(D_0)` holds. -/
theorem exists_regular_claim_gelu [Nonempty T] (hd : 1 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hhid : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) :
    ∃ θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut,
      Regular (Arch.mlp gelu id hid) θ ∧ Claim (Arch.mlp gelu id hid) θ 0 := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- embeddings `d ↪ d_in`, `d ↪ d_out`, `d ↪ hid ℓ`, and admissible numbers `μ`
  obtain ⟨ιE⟩ := Function.Embedding.nonempty_of_card_le hdIn
  obtain ⟨ιD⟩ := Function.Embedding.nonempty_of_card_le hdOut
  have c : ∀ ℓ, d ↪ hid ℓ := fun ℓ =>
    Classical.choice (Function.Embedding.nonempty_of_card_le (hhid ℓ))
  obtain ⟨μ, hμ, hμi⟩ := exists_mu_thetaDDaggerMlp c
  have hcard : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  have hμpos : ∀ ℓ, ∀ j ∉ Set.range (c ℓ), 0 < μ ℓ j := fun ℓ j hj =>
    lt_trans (div_pos one_pos (by positivity)) (hμ ℓ j hj).1
  -- `θ‡ = θ†` with the reads multiplied by `3`: good for the positive orthants, so regular
  have hgood := goodForConesMlp_thetaDDaggerMlp (T := T) (σ := gelu) (χ := id) ιE ιD c hμpos
    (by norm_num : (0 : ℝ) < 3)
  refine ⟨_, regular_of_goodForConesMlp_gelu hgood, ?_⟩
  -- `(D_L)` by Lemma D.5, then `(D_{k+1}) ⇒ (D_k)` by Lemma 2.2 of the note
  have hall : ∀ k : Fin (L + 1), Claim (Arch.mlp gelu id hid)
      (thetaDDaggerMlp (T := T) (σ := gelu) (χ := id) ιE ιD c μ 3) k := by
    intro k
    induction k using Fin.reverseInduction with
    | last => exact claim_last _ _ rfl
    | cast k ih =>
      exact claim_castSucc_gelu_of_rates hgood k
        (exists_rates_thetaDDaggerMlp ιE ιD c hμ hμi k) ih
  exact hall 0

/-- **Theorem A of the note of 21 December 2026 (Conjecture 1 of the dimension paper):** a
network of `L` GELU blocks without skip connections, without normalization and without biases,
with `d_in, d_out ≥ d ≥ 2` and at least `d` hidden units in every block, has the functional
dimension `P − (L + 1) d²` at generic parameters. -/
theorem ae_funDim_gelu_skipless [Nonempty T]
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hhid : ∀ ℓ, Fintype.card d ≤ Fintype.card (hid ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.mlp gelu id hid) 0 θ + (L + 1) * Fintype.card d ^ 2
      = Module.finrank ℝ (Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut) := by
  obtain ⟨θ₀, hθ, h0⟩ := exists_regular_claim_gelu (T := T) (d := d) (dIn := dIn)
    (dOut := dOut) (hid := hid) (by omega) hdIn hdOut hhid
  have hf : ∀ ℓ, AnalyticOnNhd ℝ ((Arch.mlp (T := T) (d := d) gelu id hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ
  -- step 1: the value at `θ₀` (Proposition D.4)
  have h1 := funDim_of_claim _ θ₀ rfl hf hθ h0
  -- step 2: generic parameters have at least this functional dimension
  have h2 := ae_funDim_ge (Arch.mlp (T := T) (d := d) gelu id hid) 0 hf analyticOnNhd_id μ θ₀
  -- step 3: and at most the value (Theorem 4.3)
  have hfd : ∀ ℓ, Differentiable ℝ ((Arch.mlp (T := T) (d := d) gelu id hid).f ℓ) :=
    fun ℓ => differentiableOn_univ.1 (hf ℓ).differentiableOn
  have h3 := ae_funDim_add_le_skipless (A := Arch.mlp (T := T) (d := d) gelu id hid)
    μ rfl hfd hdIn hhid
  filter_upwards [h2, h3] with θ h2 h3
  omega

end Skips
