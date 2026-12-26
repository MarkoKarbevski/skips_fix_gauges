import Diffusion.General.FunDim
import SkipsLean.Dimension.UpperBoundRMSNorm

/-!
# Networks that are run at many timesteps

Paper, Section 2: "In a diffusion transformer, a small network, the *timestep pathway*, computes
from the timestep `t` a *scale* `s_ℓ(t)` and a *gate* `g_ℓ(t)` for every layer, two rows of `d`
numbers, and a scale `s_{L+1}(t)` for the readout. [...] The network is

  `h_0 = x E`,  `h_ℓ = h_{ℓ-1} + 𝓛_ℓ(N(h_{ℓ-1}) ⊙ s_ℓ(t)) ⊙ g_ℓ(t)`,  `y = (N(h_L) ⊙ s_{L+1}(t)) D`,
  (2)

again without the term `h_{ℓ-1}` in the skipless case. The scales and gates of one timestep are its
*modulation*, and `K` is the number of its entries. Layers may share them."

The layers are the blocks of an architecture `A` of `SkipsLean`, and the matrices `M` on the stream
are `1` for a residual network and `0` for a skipless one.

* `modEval`: the network (2) at given scales and gates, `h ⊙ s = h * diagonal s`.
* `Sharing`: which layer uses which scale and gate; a layer without one has the constant `1`.
* `ModParams`, `modFam`: "let the modulation at `S` timesteps be free parameters": the parameters
  are the weights and the modulations at the timesteps, and an input is a pair of a timestep and a
  matrix.
* `fold`, `modEval_eq`: "At a single timestep, (2) is a network (1): the scale folds into the matrix
  that reads, and the gate into the matrix that writes."
-/

namespace Diffusion

open Matrix Skips
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

/-- **The hidden states of the network (2)** at the scales `s_ℓ` and gates `g_ℓ` of one timestep. -/
def modHidden (A : Arch T d L) (M : Fin L → Matrix d d ℝ) (s : Fin (L + 1) → d → ℝ)
    (g : Fin L → d → ℝ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ) :
    Fin (L + 1) → Matrix T d ℝ :=
  Fin.induction (motive := fun _ => Matrix T d ℝ) (x * θ.E) (fun ℓ h =>
    h * M ℓ + A.f ℓ (A.χ h * diagonal (s ℓ.castSucc) * θ.read ℓ) * θ.write ℓ * diagonal (g ℓ))

/-- **The network (2)** at the scales `s_ℓ` and gates `g_ℓ` of one timestep; the scale of the
readout is the last one. -/
def modEval (A : Arch T d L) (M : Fin L → Matrix d d ℝ) (s : Fin (L + 1) → d → ℝ)
    (g : Fin L → d → ℝ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  A.χ (modHidden A M s g θ x (Fin.last L)) * diagonal (s (Fin.last L)) * θ.D

omit [Fintype T] [Fintype dOut] in
@[simp] theorem modHidden_zero (A : Arch T d L) (M : Fin L → Matrix d d ℝ)
    (s : Fin (L + 1) → d → ℝ) (g : Fin L → d → ℝ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ) :
    modHidden A M s g θ x 0 = x * θ.E := by
  simp [modHidden]

omit [Fintype T] [Fintype dOut] in
@[simp] theorem modHidden_succ (A : Arch T d L) (M : Fin L → Matrix d d ℝ)
    (s : Fin (L + 1) → d → ℝ) (g : Fin L → d → ℝ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (ℓ : Fin L) :
    modHidden A M s g θ x ℓ.succ = modHidden A M s g θ x ℓ.castSucc * M ℓ
      + A.f ℓ (A.χ (modHidden A M s g θ x ℓ.castSucc) * diagonal (s ℓ.castSucc) * θ.read ℓ)
        * θ.write ℓ * diagonal (g ℓ) := by
  simp [modHidden]

/-- **The scales and gates folded into the weights:** `W_read ↦ diag(s) W_read`,
`W_write ↦ W_write diag(g)`, `D ↦ diag(s) D`. -/
def fold {A : Arch T d L} (s : Fin (L + 1) → d → ℝ) (g : Fin L → d → ℝ) (θ : Params A dIn dOut) :
    Params A dIn dOut where
  E := θ.E
  read ℓ := diagonal (s ℓ.castSucc) * θ.read ℓ
  write ℓ := θ.write ℓ * diagonal (g ℓ)
  D := diagonal (s (Fin.last L)) * θ.D

omit [Fintype T] [Fintype dOut] in
/-- **"At a single timestep, (2) is a network (1)",** with the folded weights. -/
theorem modEval_eq (A : Arch T d L) (M : Fin L → Matrix d d ℝ) (s : Fin (L + 1) → d → ℝ)
    (g : Fin L → d → ℝ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ) :
    modEval A M s g θ x = eval A M (fold s g θ) x := by
  -- the hidden states are the same
  have hh : ∀ ℓ, modHidden A M s g θ x ℓ = hidden A M (fold s g θ) x ℓ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rw [modHidden_zero, hidden_zero]; rfl
    | succ ℓ ih =>
      rw [modHidden_succ, hidden_succ, ih]
      simp only [fold, Matrix.mul_assoc]
  rw [modEval, eval, hh]
  simp only [fold, Matrix.mul_assoc]

/-! ### Modulations as parameters -/

/-- **Which layer uses which scale and gate.** The scales of a timestep are numbered by `I` and its
gates by `G`. Layer `ℓ` reads through the scale `scale ℓ`, the readout through `scale (last L)`, and
layer `ℓ` writes through the gate `gate ℓ`. "Layers may share them", so the same number may occur
twice. "A layer without a scale or a gate is one with `s_ℓ = 1` or `g_ℓ = 1` fixed": the number is
then `none`. Every scale and every gate is used. -/
structure Sharing (L : ℕ) (I G : Type*) where
  scale : Fin (L + 1) → Option I
  gate : Fin L → Option G
  scale_used : ∀ i, ∃ ℓ, scale ℓ = some i
  gate_used : ∀ i, ∃ ℓ, gate ℓ = some i

/-- **The modulation of one timestep:** its scales and its gates. It has `K = d (|I| + |G|)`
entries. -/
abbrev Modulation (I G d : Type*) : Type _ := (I → d → ℝ) × (G → d → ℝ)

namespace Sharing

variable {I G : Type*}

/-- The scale of every layer, and of the readout, at the modulation `m`. -/
def scales (c : Sharing L I G) (m : Modulation I G d) : Fin (L + 1) → d → ℝ :=
  fun ℓ => (c.scale ℓ).elim 1 m.1

/-- The gate of every layer at the modulation `m`. -/
def gates (c : Sharing L I G) (m : Modulation I G d) : Fin L → d → ℝ :=
  fun ℓ => (c.gate ℓ).elim 1 m.2

end Sharing

/-- **The parameters of a network at `S` timesteps** with free modulations: the weights, and the
modulation at every timestep. -/
abbrev ModParams (A : Arch T d L) (I G : Type*) (S : ℕ) (dIn dOut : Type*) : Type _ :=
  Params A dIn dOut × (Fin S → Modulation I G d)

/-- **The network (2) as a family of functions** of its parameters. An input is a pair of a timestep
and a matrix `x`. -/
def modFam (A : Arch T d L) (M : Fin L → Matrix d d ℝ) {I G : Type*} (c : Sharing L I G) {S : ℕ}
    (p : ModParams A I G S dIn dOut) (z : Fin S × Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  modEval A M (c.scales (p.2 z.1)) (c.gates (p.2 z.1)) p.1 z.2

/-- The folded weights at the timestep `j`. -/
def foldAt {A : Arch T d L} {I G : Type*} (c : Sharing L I G) {S : ℕ} (j : Fin S)
    (p : ModParams A I G S dIn dOut) : Params A dIn dOut :=
  fold (c.scales (p.2 j)) (c.gates (p.2 j)) p.1

omit [Fintype T] [Fintype dOut] in
theorem modFam_eq (A : Arch T d L) (M : Fin L → Matrix d d ℝ) {I G : Type*} (c : Sharing L I G)
    {S : ℕ} (p : ModParams A I G S dIn dOut) (z : Fin S × Matrix T dIn ℝ) :
    modFam A M c p z = eval A M (foldAt c z.1 p) z.2 :=
  modEval_eq A M _ _ _ _

end Diffusion
