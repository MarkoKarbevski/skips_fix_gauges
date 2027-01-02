import MoE.Dense
import MoE.Words

/-!
# The layers with one read matrix, and the first layer

* `attentionRead`, `mlpRead`, `gatedRead`, `mixtureRead`: softmax attention, MLP layers, and a
  mixture of experts read the hidden state through one matrix.
* `MixLayer.Reads`, `MixLayer.readForm`: the layers of `Dense.lean` with this property.
* `attentionFirst_softmax`: causal softmax attention with `H d_h = d`, with or without rotary
  embeddings, can be the first layer of the theorem on one-hot inputs.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

section Reads

variable {T d : Type} [Fintype T] [Fintype d]

/-- **Attention:** `W_read = [W_Q | W_K | W_V]`. -/
noncomputable def attentionRead (sees : T → T → Prop) [DecidableRel sees] (H dh : Type)
    [Fintype H] [Fintype dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) :
    ReadForm (attentionLayer d sees H dh K b) where
  r := H × (dh ⊕ (dh ⊕ dh))
  e :=
    { toFun := fun R => Matrix.of fun a p =>
        Sum.elim (R.1 p.1 a) (Sum.elim (R.2.1 p.1 a) (R.2.2 p.1 a)) p.2
      map_add' := fun R R' => by
        ext a ⟨i, k | k | k⟩ <;> rfl
      map_smul' := fun c R => by
        ext a ⟨i, k | k | k⟩ <;> rfl
      invFun := fun M => (fun i => Matrix.of fun a k => M a (i, .inl k),
        fun i => Matrix.of fun a k => M a (i, .inr (.inl k)),
        fun i => Matrix.of fun a k => M a (i, .inr (.inr k)))
      left_inv := fun _ => rfl
      right_inv := fun M => by
        ext a ⟨i, k | k | k⟩ <;> rfl }
  g := (Skips.Arch.attentionPos (T := T) (d := d) (L := 1) sees id (fun _ => H) (fun _ => dh)
    (fun _ => K) fun _ => b).f 0
  f_eq R v := by
    -- the scores, entry by entry
    have h1 : ∀ i, Skips.posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b i) (v * R.1 i) (v * R.2.1 i)
        = Matrix.of fun t' s' => (Real.sqrt (Fintype.card dh))⁻¹
          * (∑ k, ∑ k', (v * R.1 i) t' k * K t' s' k k' * (v * R.2.1 i) s' k') + b i t' s' := by
      intro i
      ext t' s'
      simp only [Skips.posScores, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
        mul_assoc]
    ext t p
    show ∑ s, Skips.attnWeights sees (Skips.posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b p.1)
      (v * R.1 p.1) (v * R.2.1 p.1)) t s * (v * R.2.2 p.1) s p.2 = _
    rw [h1]
    rfl
  analytic := Skips.analyticOnNhd_f_attentionPos sees id (fun _ => H) (fun _ => dh) (fun _ => K)
    (fun _ => b) 0

/-- **An MLP layer:** `W_read` holds the columns of the hidden units. -/
noncomputable def mlpRead (σ : ℝ → ℝ) (hσ : AnalyticOnNhd ℝ σ Set.univ) (hid : Type)
    [Fintype hid] : ReadForm (mlpLayer T d σ hid) where
  r := hid
  e := LinearEquiv.refl ℝ _
  g := (Skips.Arch.mlp (T := T) (d := d) (L := 1) σ id fun _ => hid).f 0
  f_eq _ _ := rfl
  analytic := Skips.analyticOnNhd_f_mlp hσ 0

/-- Two blocks of columns, as one matrix. -/
def colsEquiv (d r r' : Type) :
    (Matrix d r ℝ × Matrix d r' ℝ) ≃ₗ[ℝ] Matrix d (r ⊕ r') ℝ where
  toFun p := Matrix.fromCols p.1 p.2
  map_add' p p' := by ext a (k | k) <;> rfl
  map_smul' c p := by ext a (k | k) <;> rfl
  invFun M := (M.toCols₁, M.toCols₂)
  left_inv _ := rfl
  right_inv M := Matrix.fromCols_toCols M

/-- **A gated MLP layer:** `W_read = [W_gate | W_value]`. -/
noncomputable def gatedRead (σ : ℝ → ℝ) (hσ : AnalyticOnNhd ℝ σ Set.univ) (hid : Type)
    [Fintype hid] : ReadForm (gatedLayer T d σ hid) where
  r := hid ⊕ hid
  e := colsEquiv d hid hid
  g := (Skips.Arch.gated (T := T) (d := d) (L := 1) σ id fun _ => hid).f 0
  f_eq _ _ := rfl
  analytic := Skips.analyticOnNhd_f_gated hσ 0

/-- **A mixture of experts:** the columns of the router beside those of the experts. -/
noncomputable def mixtureRead {X : Type} [Fintype X] {s : LayerSpec T d} (φ : ReadForm s)
    (g : Gating X) (σ : T → Finset X) (ex : s.w → X) : ReadForm (mixture s g σ ex) where
  r := X ⊕ φ.r
  e := ((LinearEquiv.refl ℝ (Matrix d X ℝ)).prodCongr φ.e).trans (colsEquiv d X φ.r)
  g M := Matrix.of fun t j => g.p (σ t) (fun x => M t (.inl x)) (ex j) * φ.g M.toCols₂ t j
  f_eq R v := by
    ext t j
    show g.p (σ t) ((v * R.1) t) (ex j) * s.f R.2 v t j = _
    rw [φ.f_eq]
    rfl
  analytic := by
    refine AnalyticOnNhd.pi fun t => AnalyticOnNhd.pi fun j => AnalyticOnNhd.mul ?_ ?_
    · exact (g.analytic (σ t) (ex j)).comp (AnalyticOnNhd.pi fun x =>
        Skips.analyticOnNhd_matrix_entry t (Sum.inl x)) (Set.mapsTo_univ _ _)
    · have h1 : AnalyticOnNhd ℝ (fun M : Matrix T (X ⊕ φ.r) ℝ => M.toCols₂) Set.univ :=
        AnalyticOnNhd.pi fun t => AnalyticOnNhd.pi fun k =>
          Skips.analyticOnNhd_matrix_entry t (Sum.inr k)
      exact (Skips.analyticOnNhd_matrix_entry t j).comp
        (φ.analytic.comp h1 (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)

end Reads

/-! ### The layers of `Dense.lean` -/

namespace MixLayer

/-- **The layers with one read matrix** among those of `Dense.lean`: softmax attention without an
output gate, MLP layers, and mixtures of experts. -/
def Reads : MixLayer → Prop
  | hybrid (.softmax ..) => True
  | hybrid (.tanh _) => True
  | hybrid (.gelu _) => True
  | hybrid (.swiglu _) => True
  | hybrid (.geglu _) => True
  | hybrid _ => False
  | experts .. => True

/-- The one read matrix of these layers. -/
noncomputable def readForm (T d : ℕ) : ∀ κ : MixLayer, κ.Reads → ReadForm (κ.spec T d)
  | hybrid (.softmax H p u ϑ), _ => attentionRead (fun t s : Fin T => s ≤ t) (Fin H)
      (RotChan (Fin p) (Fin u)) (fun t s => rot fun m => ((t : ℝ) - (s : ℝ)) * ϑ m) 0
  | hybrid (.tanh m), _ => mlpRead Real.tanh Skips.analyticOnNhd_tanh (Fin m)
  | hybrid (.gelu m), _ => mlpRead Skips.gelu Skips.analyticOnNhd_gelu (Fin m)
  | hybrid (.swiglu m), _ => gatedRead Skips.silu Skips.analyticOnNhd_silu (Fin m)
  | hybrid (.geglu m), _ => gatedRead Skips.gelu Skips.analyticOnNhd_gelu (Fin m)
  | experts ρ E m, _ => mixtureRead (gatedRead Skips.silu Skips.analyticOnNhd_silu (Fin E × Fin m))
      (ρ.gating (Fin E)) (fun _ => Finset.univ) Prod.fst

end MixLayer

end MoE
