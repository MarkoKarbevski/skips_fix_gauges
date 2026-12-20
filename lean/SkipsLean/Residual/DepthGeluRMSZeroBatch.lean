import SkipsLean.Residual.DepthGeluRMSZero

/-!
# Residual GELU networks under pre-RMSNorm with `ε = 0`: the batch in the domain

Note of 21 December 2026 ("GELU networks: the two cases left open"), Section 3.1: "A minor of this
size is real-analytic on the connected set `𝒪_X` and not zero at `θ_τ`, so with Lemma 3.3 the rank
on `X` is at least this value at almost every parameter. Where `E` has rank `d_model` it is at most
this value on every batch."

For `ε = 0` the network of the note is defined at an input when no row of a hidden state vanishes,
and its functional dimension is the largest rank over the finite batches of such inputs. Lean's
`funDim` is that of the total network (`rmsRow 0 0 = 0`); `Residual/DepthGeluRMSZero.lean` gives
its value at almost every parameter. Stated here, as `Depth/GeluZeroBatch.lean` states it for the
skipless network: one finite batch `X` of inputs without a zero row such that, at almost every
parameter `θ`, `θ ∈ 𝒪_X` (no row of a hidden state of an input of `X` vanishes) and the rank on `X`
is `P − (d(d−1)/2 + 1)`. With the upper bound this is Theorem B in the note's own sense. (The
statement was proposed by the reader of the first comparison of these files.)
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut] {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)]

/-- **Theorem B of the note, with a batch in the domain:** for `d_in, d_out ≥ d ≥ 2`, GELU blocks
of any widths and at least one token, there is a finite batch `X` of inputs without a zero row such
that at almost every parameter `θ` of the residual network under pre-RMSNorm with `ε = 0` no row of
a hidden state of an input of `X` vanishes and the rank of the Jacobian on `X` is
`P − (d(d−1)/2 + 1)`. -/
theorem exists_batch_ae_jacobianRank_gelu_residual_rmsNorm_zero [Nonempty T]
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧
      ∀ᵐ θ ∂μ, θ ∈ hiddenNonzeroRes gelu hid X (Fin.last L) ∧
        jacobianRank (Arch.mlp gelu (rmsNorm 0) hid) 1 X θ
            + (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          = Module.finrank ℝ
              (Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the parameter `θ_τ` and the batch `X` of Section 3.1
  obtain ⟨n, X, θ₀, hX, hθ₀, hrank⟩ :=
    exists_batch_jacobianRank_gelu_residual_rmsNorm_zero (T := T) (hid := hid) hd hdIn hdOut
  -- Lemma 3.3: the complement of `𝒪_X` is null, and `𝒪_X` is open and connected
  have hnull := measure_compl_hiddenNonzeroRes analyticOnNhd_gelu hd X hX μ (Fin.last L)
  -- the rank on `X` is at least the rank at `θ_τ` at almost every parameter
  have hge := ae_jacobianRank_ge_of_isPreconnected (Arch.mlp gelu (rmsNorm 0) hid) 1 μ X
    (isOpen_hiddenNonzeroRes analyticOnNhd_gelu X (Fin.last L))
    (isConnected_hiddenNonzeroRes analyticOnNhd_gelu hd X hX).isPreconnected
    hnull (analyticOnNhd_evalBatch_hiddenNonzeroRes analyticOnNhd_gelu X) hθ₀
  -- the upper bound with the group `CO(d)`
  have hle := ae_funDim_add_le_residual_rmsNorm_zero μ
    (A := Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) rfl hdIn
  have hin : ∀ᵐ θ ∂μ, θ ∈ hiddenNonzeroRes gelu hid X (Fin.last L) :=
    compl_mem_ae_iff.2 hnull |> fun h => by simpa using h
  refine ⟨n, X, hX, ?_⟩
  filter_upwards [hge, hle, hin] with θ h1 h2 h3
  have h4 := jacobianRank_le_funDim (S := 1) θ X
  exact ⟨h3, by omega⟩

end Skips
