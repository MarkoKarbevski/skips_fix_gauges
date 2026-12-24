import SkipsLean.ResidualZero.Theorem

/-!
# One-hot inputs: the definitions

Paper (extended abstract): the appendix on language models. A network that reads words has an
embedding table `E` with one row for each word of a vocabulary `V`. Its input is a context
`c : T → V`, one word per token, that is the one-hot matrix `oneHot c`, and `h_0 = oneHot c * E`
has the rows `E (c t)`.

* `oneHot c`: the one-hot input of a context.
* `funDimOneHot A S θ`: the functional dimension on one-hot inputs, the rank of the Jacobian of the
  outputs on all contexts.
* `Arch.tail A`: the network after the first block. Its function of the hidden state `h_1` is
  `suffix A.tail S θ 0`, which does not read the embedding of `θ`.
* `TailGood A S θ r`: at the weights `θ` the network `A`, as a function of a real input `h`, has at
  most `r` dimensions of directions `(Z, η)` that do not change it to first order, where `h` moves
  by `h Z` and the weights by `η`; and its derivative in `h` is injective at some `h`.
* `HullNonzero A θ`: in the network without skips no hidden state has a zero row when the tokens of
  `h_0` are any points of the convex hull of the rows of the table.
* `blockProj e i`: the projection of `ℝ^d` to the coordinates of head `i`, for `d ≃ H × d_h`.
* `headsChange`: the change of the output of an attention block at a token `t` with the row `n` that
  gives the weight `ω_i` in head `i` to a token with the row `n'` and `1 - ω_i` to itself, minus its
  change for `ω = 0`, when `n` moves along `x`, `n'` along `x'`, the products `C_i = P_i` along
  `Cd_i`, and the score matrices along `Γd_i` and `Γd0_i`.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

/-- The one-hot input of the context `c`: token `t` reads the word `c t`. -/
def oneHot {T V : Type*} [DecidableEq V] (c : T → V) : Matrix T V ℝ :=
  Matrix.of fun t v => if v = c t then 1 else 0

section FunDim

variable {T d dOut V : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d] [Fintype dOut]
  [Fintype V] [DecidableEq V]

/-- The outputs on all contexts. -/
def evalContexts (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (θ : Params A V dOut) :
    (T → V) → Matrix T dOut ℝ :=
  fun c => eval A S θ (oneHot c)

/-- **The functional dimension on one-hot inputs:** the rank of the Jacobian of the outputs on all
contexts. -/
noncomputable def funDimOneHot (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (θ : Params A V dOut) :
    ℕ :=
  Module.finrank ℝ (LinearMap.range (fderiv ℝ (evalContexts A S) θ).toLinearMap)

/-- All contexts, as a batch of inputs. -/
noncomputable def contextBatch (T V : Type*) [Fintype T] [DecidableEq T] [Fintype V]
    [DecidableEq V] : Fin (Fintype.card (T → V)) → Matrix T V ℝ :=
  fun i => oneHot ((Fintype.equivFin (T → V)).symm i)

/-- The functional dimension on one-hot inputs is the rank of the Jacobian on the batch of all
contexts. -/
theorem funDimOneHot_eq_jacobianRank (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (θ : Params A V dOut) : funDimOneHot A S θ = jacobianRank A S (contextBatch T V) θ := by
  -- the reindexing `(T → V) ≃ Fin n` of the target
  let e := Fintype.equivFin (T → V)
  let R : ((T → V) → Matrix T dOut ℝ) ≃L[ℝ] (Fin (Fintype.card (T → V)) → Matrix T dOut ℝ) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e.symm i))
      (ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (e c))
      (fun g => funext fun c => congrArg g (e.symm_apply_apply c))
      (fun g => funext fun i => congrArg g (e.apply_symm_apply i))
  -- the outputs on the batch are the reindexed outputs on all contexts
  have h : fderiv ℝ (evalBatch A S (contextBatch T V)) θ
      = (R : _ →L[ℝ] _).comp (fderiv ℝ (evalContexts A S) θ) :=
    R.comp_fderiv (f := evalContexts A S) (x := θ)
  have h' : (fderiv ℝ (evalBatch A S (contextBatch T V)) θ).toLinearMap
      = R.toLinearEquiv.toLinearMap ∘ₗ (fderiv ℝ (evalContexts A S) θ).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap h
  -- so its range is the image of the range under an equivalence
  unfold funDimOneHot jacobianRank
  rw [h', LinearMap.range_comp]
  exact (LinearEquiv.finrank_map_eq R.toLinearEquiv _).symm

end FunDim

/-! ### The network after the first block -/

section Tail

variable {T d dIn dOut : Type*} {L : ℕ}

/-- **The network after the first block,** as an architecture with one block less. -/
def Arch.tail (A : Arch T d (L + 1)) : Arch T d L where
  r := fun ℓ => A.r ℓ.succ
  w := fun ℓ => A.w ℓ.succ
  fr := fun ℓ => A.fr ℓ.succ
  fw := fun ℓ => A.fw ℓ.succ
  f := fun ℓ => A.f ℓ.succ
  χ := A.χ

variable [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

/-- The directions `(Z, η)` that do not change the function `h ↦ suffix A S θ 0 h` to first order
at any `h`, when `h` moves by `h Z` and the weights by `η`. The function does not read the
embedding, so its direction is set to `0`. -/
def tailFlat (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (θ : Params A dIn dOut) :
    Submodule ℝ (Matrix d d ℝ × Params A dIn dOut) where
  carrier := {p | p.2.E = 0 ∧ ∀ h : Matrix T d ℝ,
    fderiv ℝ (fun h' : Matrix T d ℝ => suffix A S θ 0 h') h (h * p.1)
      + fderiv ℝ (fun θ' : Params A dIn dOut => suffix A S θ' 0 h) θ p.2 = 0}
  zero_mem' := by
    refine ⟨rfl, fun h => ?_⟩
    simp
  add_mem' := by
    rintro p q ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨?_, fun h => ?_⟩
    · show p.2.E + q.2.E = 0
      rw [h1, h1', add_zero]
    · have e := congrArg₂ (· + ·) (h2 h) (h2' h)
      simp only [add_zero] at e
      rw [← e]
      simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, map_add]
      abel
  smul_mem' := by
    rintro c p ⟨h1, h2⟩
    refine ⟨?_, fun h => ?_⟩
    · show c • p.2.E = 0
      rw [h1, smul_zero]
    · have e := congrArg (c • ·) (h2 h)
      simp only [smul_zero] at e
      rw [← e]
      simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, map_smul, smul_add]

/-- **Weights that are good for a real input,** without normalization or for `ε > 0`, with the
number `r`. -/
structure TailGood (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (θ : Params A dIn dOut) (r : ℕ) :
    Prop where
  finrank_le : Module.finrank ℝ (tailFlat A S θ) ≤ r
  injective : ∃ h : Matrix T d ℝ,
    Function.Injective (fderiv ℝ (fun h' : Matrix T d ℝ => suffix A S θ 0 h') h)

/-- In the network without skips no hidden state has a zero row, whenever every token of `h_0` is a
point of the convex hull of the rows of the table. -/
def HullNonzero {V : Type*} (A : Arch T d L) (θ : Params A V dOut) : Prop :=
  ∀ h : Matrix T d ℝ, (∀ t, h t ∈ convexHull ℝ (Set.range θ.E)) → NonzeroFrom A θ 0 h

end Tail

/-! ### The first block, with free attention weights -/

section Heads

variable {d H dh : Type*} [Fintype d] [DecidableEq d]

/-- The projection of `ℝ^d` to the coordinates of head `i`. -/
def blockProj [DecidableEq H] (e : d ≃ H × dh) (i : H) : Matrix d d ℝ :=
  Matrix.diagonal fun k => if (e k).1 = i then 1 else 0

/-- The derivative of the score of the pair `(n, n')` minus that of the pair `(n, n)`: the matrices
`Γ` and `Γ0` belong to the two pairs of tokens and move along `Γd` and `Γd0`, and `n`, `n'` move
along `x`, `x'`. -/
def scoreChange (Γ Γd Γ0 Γd0 : Matrix d d ℝ) (n n' x x' : d → ℝ) : ℝ :=
  (x ᵥ* Γ) ⬝ᵥ n' + (n ᵥ* Γ) ⬝ᵥ x' + (n ᵥ* Γd) ⬝ᵥ n'
    - ((x ᵥ* Γ0) ⬝ᵥ n + (n ᵥ* Γ0) ⬝ᵥ x + (n ᵥ* Γd0) ⬝ᵥ n)

/-- The change of the output of the heads at a token that gives the weight `ω i` to another token,
minus the change for `ω = 0`. -/
def headsChange [Fintype H] (P Cd Γ Γd Γ0 Γd0 : H → Matrix d d ℝ) (ω : H → ℝ)
    (n n' x x' : d → ℝ) : d → ℝ :=
  ∑ i, (ω i • ((x' - x) ᵥ* P i + (n' - n) ᵥ* Cd i)
    + (ω i * (1 - ω i) * scoreChange (Γ i) (Γd i) (Γ0 i) (Γd0 i) n n' x x') • ((n' - n) ᵥ* P i))

end Heads

/-- The inverse of `rmsRow ε` on the open ball of radius `√d`. -/
noncomputable def rmsInv {d : Type*} [Fintype d] (ε : ℝ) (n : d → ℝ) : d → ℝ :=
  Real.sqrt (ε / (1 - (n ⬝ᵥ n) / (Fintype.card d : ℝ))) • n

end Skips
