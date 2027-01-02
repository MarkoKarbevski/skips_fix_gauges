import LinearHybrid.Words.Network
import MoE.Routed
import SkipsLean.OneHot.Exact

/-!
# Layers with one read matrix

The theorem on one-hot inputs for a first layer of softmax attention (`SkipsLean/OneHot`) is for
networks of the form `h_ℓ = h_{ℓ-1} M_ℓ + f_ℓ(χ(h_{ℓ-1}) W_read^ℓ) W_write^ℓ` (`Skips.Arch`). This
file passes between these networks and those of this library.

* `ReadForm s`: the layer `s` is `v ↦ g(v W_read) W_write`, where the matrix `W_read` holds all
  inner weights.
* `arch`: the network of such layers as a `Skips.Arch`; `toParams`: its weights.
* `eval_toParams`: both forms have the same outputs; `funDimOneHot_toParams`: the same functional
  dimension on one-hot inputs.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut]
  {L : ℕ}

/-- **A layer with one read matrix** (see the header). -/
structure ReadForm (s : LayerSpec T d) where
  r : Type
  [fin : Fintype r]
  e : s.In ≃ₗ[ℝ] Matrix d r ℝ
  g : Matrix T r ℝ → Matrix T s.w ℝ
  f_eq : ∀ R v, s.f R v = g (v * e R)
  analytic : AnalyticOnNhd ℝ g Set.univ

attribute [instance] ReadForm.fin

/-- **The same normalization before every layer and the readout.** -/
def constNorm (L : ℕ) : Normalization → HiddenNorm L
  | .none => .none
  | .rms ε => .rms fun _ => ε

theorem constNorm_get (ν : Normalization) (ℓ : Fin (L + 1)) : (constNorm L ν).get ℓ = ν := by
  cases ν <;> rfl

omit [Fintype T] [DecidableEq d] in
theorem constNorm_map (ν : Normalization) (ℓ : Fin (L + 1)) :
    ((constNorm L ν).map ℓ : Matrix T d ℝ → Matrix T d ℝ) = ν.map := by
  cases ν <;> rfl

theorem constNorm_pos {ν : Normalization} (hν : ν.Pos) : (constNorm L ν).Pos := fun ℓ => by
  rw [constNorm_get]
  exact hν

theorem constNorm_dim (ν : Normalization) (n : ℕ) : (constNorm L ν).dim n = ν.dim n := by
  cases ν <;> rfl

/-- **The network as a `Skips.Arch`.** -/
@[reducible] noncomputable def arch (κ : Fin L → LayerSpec T d) (φ : ∀ ℓ, ReadForm (κ ℓ))
    (ν : Normalization) : Skips.Arch T d L where
  r ℓ := (φ ℓ).r
  w ℓ := (κ ℓ).w
  fr ℓ := (φ ℓ).fin
  f ℓ := (φ ℓ).g
  χ := ν.map

/-- The stream matrices: the identity with skips, and zero without. -/
def stream (d : Type) [DecidableEq d] (L : ℕ) : Bool → Fin L → Matrix d d ℝ
  | true => 1
  | false => 0

/-- **The weights of the network in the two forms.** -/
noncomputable def toParams (κ : Fin L → LayerSpec T d) (φ : ∀ ℓ, ReadForm (κ ℓ))
    (ν : Normalization) (dIn dOut : Type) [Fintype dIn] [Fintype dOut] :
    NetParams d dIn dOut (LayerWts κ) ≃ₗ[ℝ] Skips.Params (arch κ φ ν) dIn dOut where
  toFun θ := ⟨θ.1, fun ℓ => (φ ℓ).e (θ.2.1 ℓ).1, fun ℓ => (θ.2.1 ℓ).2, θ.2.2⟩
  map_add' _ _ := Skips.Params.ext' rfl (fun ℓ => map_add (φ ℓ).e _ _) (fun _ => rfl) rfl
  map_smul' _ _ := Skips.Params.ext' rfl (fun ℓ => map_smul (φ ℓ).e _ _) (fun _ => rfl) rfl
  invFun q := (q.E, fun ℓ => ((φ ℓ).e.symm (q.read ℓ), q.write ℓ), q.D)
  left_inv _ := Prod.ext rfl (Prod.ext (funext fun ℓ =>
    Prod.ext ((φ ℓ).e.symm_apply_apply _) rfl) rfl)
  right_inv _ := Skips.Params.ext' rfl (fun ℓ => (φ ℓ).e.apply_symm_apply _) (fun _ => rfl) rfl

section Same

variable {κ : Fin L → LayerSpec T d} {φ : ∀ ℓ, ReadForm (κ ℓ)} {ν : Normalization}

/-- The hidden states are the same. -/
theorem hidden_toParams (b : Bool) (θ : NetParams d dIn dOut (LayerWts κ)) (x : Matrix T dIn ℝ)
    (ℓ : Fin (L + 1)) :
    Skips.hidden (arch κ φ ν) (stream d L b) (toParams κ φ ν dIn dOut θ) x ℓ
      = netHidden b (lyr κ θ.2.1) (constNorm L ν).map (x * θ.1) ℓ := by
  induction ℓ using Fin.induction with
  | zero =>
    rw [Skips.hidden_zero, netHidden_zero]
    rfl
  | succ ℓ ih =>
    rw [Skips.hidden_succ, netHidden_succ, ih, constNorm_map]
    have h1 : (φ ℓ).g (ν.map (netHidden b (lyr κ θ.2.1) (constNorm L ν).map (x * θ.1) ℓ.castSucc)
        * (φ ℓ).e (θ.2.1 ℓ).1) * (θ.2.1 ℓ).2 = lyr κ θ.2.1 ℓ (ν.map
          (netHidden b (lyr κ θ.2.1) (constNorm L ν).map (x * θ.1) ℓ.castSucc)) := by
      rw [← (φ ℓ).f_eq]
      rfl
    refine (congrArg₂ (· + ·) rfl h1).trans ?_
    cases b with
    | true => exact congrArg (· + _) (Matrix.mul_one _)
    | false => exact (congrArg (· + _) (Matrix.mul_zero _)).trans (zero_add _)

/-- **The outputs are the same.** -/
theorem eval_toParams (b : Bool) (θ : NetParams d dIn dOut (LayerWts κ)) (x : Matrix T dIn ℝ) :
    Skips.eval (arch κ φ ν) (stream d L b) (toParams κ φ ν dIn dOut θ) x
      = netFam b κ (constNorm L ν) θ x := by
  show ν.map (Skips.hidden _ _ _ x (Fin.last L)) * θ.2.2 = _
  rw [hidden_toParams]
  show _ = (constNorm L ν).map (Fin.last L) _ * θ.2.2
  rw [constNorm_map]

/-- **The functional dimension on one-hot inputs is the same.** -/
theorem funDimOneHot_toParams [DecidableEq T] {V : Type} [Fintype V] [DecidableEq V] (b : Bool)
    (θ : NetParams d V dOut (LayerWts κ)) :
    Skips.funDimOneHot (arch κ φ ν) (stream d L b) (toParams κ φ ν V dOut θ)
      = funDimWords (netFam b κ (constNorm L ν)) θ := by
  let G := Skips.evalContexts (dOut := dOut) (V := V) (arch κ φ ν) (stream d L b)
  let Φ := (toParams κ φ ν V dOut).toContinuousLinearEquiv
  have h1 : onWords (netFam (dOut := dOut) b κ (constNorm L ν)) = G ∘ Φ :=
    funext fun θ => funext fun c => (eval_toParams b θ (Skips.oneHot c)).symm
  have h2 : fderiv ℝ (G ∘ Φ) θ = (fderiv ℝ G (Φ θ)).comp (Φ : _ →L[ℝ] _) :=
    Φ.comp_right_fderiv
  have h3 : LinearMap.range (fderiv ℝ (G ∘ Φ) θ).toLinearMap
      = LinearMap.range (fderiv ℝ G (Φ θ)).toLinearMap := by
    rw [h2]
    exact LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (toParams κ φ ν V dOut).surjective)
  show Module.finrank ℝ (LinearMap.range (fderiv ℝ G (Φ θ)).toLinearMap)
    = Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (onWords (netFam b κ (constNorm L ν))) θ).toLinearMap)
  rw [h1, h3]

end Same

end MoE
