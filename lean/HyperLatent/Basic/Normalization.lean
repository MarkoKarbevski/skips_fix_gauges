import SkipsLean.Dimension.UpperBoundRMSNorm

/-!
# The normalizations of the paper

Paper "Which Parameters of Hyper-Connections and Latent Attention Are Redundant?" (folder
`paper docs/in_progress/mhc_mla_abstract`), Sections 2 and 3: the hidden states are read through a
map `χ`, "the identity in a network without normalization" and `N`, "which divides every row by its
root mean square", under pre-RMSNorm. The latents of latent attention pass a map `ν`, "the identity
or RMSNorm". Both are a `Normalization`.

* `Normalization.map`: the map on matrices whose rows are the tokens.
* `Normalization.Passes`: the changes of basis `G` with `ν(h G) = ν(h) G`: the invertible matrices
  without normalization, the orthogonal ones for RMSNorm.
* `Normalization.lie`: their tangent space at `I`, the space `𝔤` of Appendix B.3: all matrices, or
  the antisymmetric ones; `Normalization.dim`: its dimension `m²` or `m (m - 1) / 2`.
* `HiddenNorm L`: the normalizations of the hidden states of a network with `L` layers. Appendix A:
  "We write `N` for all RMSNorms […]; each may have its own `ε > 0`." So under pre-RMSNorm every
  layer has its own constant, and the readout too.
-/

namespace HyperLatent

open Matrix

/-- **A normalization of rows:** none, or RMSNorm with the constant `ε`. -/
inductive Normalization
  | none
  | rms (ε : ℝ)

namespace Normalization

variable {T m : Type*} [Fintype m]

/-- The normalization of a matrix whose rows are the tokens. -/
noncomputable def map : Normalization → Matrix T m ℝ → Matrix T m ℝ
  | none, h => h
  | rms ε, h => Skips.rmsNorm ε h

/-- The constant of RMSNorm is positive. -/
def Pos : Normalization → Prop
  | none => True
  | rms ε => 0 < ε

/-- The changes of basis that pass the normalization: invertible matrices without normalization,
orthogonal ones for RMSNorm. -/
def Passes [DecidableEq m] : Normalization → Matrix m m ℝ → Prop
  | none, G => IsUnit G.det
  | rms _, G => G ∈ Matrix.orthogonalGroup m ℝ

/-- The tangent space at `I` of the changes of basis that pass: all matrices without
normalization, the antisymmetric ones for RMSNorm. -/
def lie (m : Type*) [Fintype m] : Normalization → Submodule ℝ (Matrix m m ℝ)
  | none => ⊤
  | rms _ => Skips.antisymmetric m

/-- The dimension of the changes of basis of `ℝ^m` that pass: `m²` without normalization and
`m (m - 1) / 2` for RMSNorm. -/
def dim : Normalization → ℕ → ℕ
  | none, m => m ^ 2
  | rms _, m => m * (m - 1) / 2

/-- A change of basis that passes is invertible. -/
theorem Passes.isUnit_det [DecidableEq m] {ν : Normalization} {G : Matrix m m ℝ}
    (hG : ν.Passes G) : IsUnit G.det := by
  cases ν with
  | none => exact hG
  | rms ε =>
    have h : G * Gᵀ = 1 := (mem_orthogonalGroup_iff m ℝ).1 hG
    have h1 : G.det * Gᵀ.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
    exact IsUnit.of_mul_eq_one _ h1

/-- **`ν(h G) = ν(h) G`** for the changes of basis that pass. -/
theorem map_mul [DecidableEq m] {ν : Normalization} {G : Matrix m m ℝ} (hG : ν.Passes G)
    (h : Matrix T m ℝ) : ν.map (h * G) = ν.map h * G := by
  cases ν with
  | none => rfl
  | rms ε => exact Skips.rmsNorm_mul_orthogonal ε hG h

/-- The dimension of the tangent space. -/
theorem finrank_lie (m : Type*) [Fintype m] (ν : Normalization) :
    Module.finrank ℝ (ν.lie m) = ν.dim (Fintype.card m) := by
  classical
  cases ν with
  | none =>
    show Module.finrank ℝ (⊤ : Submodule ℝ (Matrix m m ℝ)) = Fintype.card m ^ 2
    rw [finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, pow_two]
  | rms ε => exact Skips.finrank_antisymmetric

end Normalization

/-- **The normalizations of the hidden states of a network with `L` layers:** none, or an RMSNorm
for every layer and for the readout, each with its own constant. The constant `ε ℓ` belongs to the
hidden state `ℓ`, so `ε ℓ.castSucc` is that of the layer `ℓ : Fin L`, which reads the hidden state
`ℓ`, and `ε (Fin.last L)` that of the readout. -/
inductive HiddenNorm (L : ℕ)
  | none
  | rms (ε : Fin (L + 1) → ℝ)

namespace HiddenNorm

variable {L : ℕ} {T m : Type*} [Fintype m]

/-- The normalization of the hidden state `ℓ`; it is written `χ ℓ`. -/
def get : HiddenNorm L → Fin (L + 1) → Normalization
  | none, _ => .none
  | rms ε, ℓ => .rms (ε ℓ)

instance : CoeFun (HiddenNorm L) fun _ => Fin (L + 1) → Normalization := ⟨get⟩

/-- The normalizations of the hidden states as maps of matrices whose rows are the tokens. -/
noncomputable def map (χ : HiddenNorm L) (ℓ : Fin (L + 1)) : Matrix T m ℝ → Matrix T m ℝ :=
  (χ ℓ).map

theorem map_eq (χ : HiddenNorm L) (ℓ : Fin (L + 1)) :
    (χ.map ℓ : Matrix T m ℝ → Matrix T m ℝ) = (χ ℓ).map := rfl

/-- All constants are positive. -/
def Pos (χ : HiddenNorm L) : Prop := ∀ ℓ, (χ ℓ).Pos

/-- The tangent space `𝔤` at `I` of the changes of basis that pass all normalizations: all matrices
without normalization, the antisymmetric ones under pre-RMSNorm. -/
def lie (m : Type*) [Fintype m] : HiddenNorm L → Submodule ℝ (Matrix m m ℝ)
  | none => ⊤
  | rms _ => Skips.antisymmetric m

/-- The dimension of `𝔤`: `m²` without normalization and `m (m - 1) / 2` under pre-RMSNorm. -/
def dim : HiddenNorm L → ℕ → ℕ
  | none, m => m ^ 2
  | rms _, m => m * (m - 1) / 2

/-- The space `𝔤` is that of each of the normalizations. -/
theorem lie_get (m : Type*) [Fintype m] (χ : HiddenNorm L) (ℓ : Fin (L + 1)) :
    (χ ℓ).lie m = χ.lie m := by
  cases χ <;> rfl

/-- The dimension of `𝔤` is that of each of the normalizations. -/
theorem dim_get (χ : HiddenNorm L) (ℓ : Fin (L + 1)) (m : ℕ) : (χ ℓ).dim m = χ.dim m := by
  cases χ <;> rfl

/-- The network has no normalization if one of the hidden states has none. -/
theorem get_eq_none_iff (χ : HiddenNorm L) (ℓ : Fin (L + 1)) : χ ℓ = .none ↔ χ = .none := by
  cases χ with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | rms ε =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change Normalization.rms (ε ℓ) = .none at h
      cases h
    · cases h

/-- The dimension of the tangent space. -/
theorem finrank_lie (m : Type*) [Fintype m] (χ : HiddenNorm L) :
    Module.finrank ℝ (χ.lie m) = χ.dim (Fintype.card m) := by
  rw [← lie_get m χ 0, Normalization.finrank_lie, dim_get]

end HiddenNorm

end HyperLatent
