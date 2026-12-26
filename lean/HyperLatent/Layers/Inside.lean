import HyperLatent.Main
import HyperLatent.Networks.ChangeOfBasis
import HyperLatent.Latent.DirectSymmetries
import SkipsLean.Dimension.ExpOrbit

/-!
# The symmetries inside a layer as maps of its weights

Paper, Section 2, (F3), Proposition 1 and Appendix B.3: the change of basis (2) of the network, "the
maps of Proposition 1 and the symmetries inside the other layers preserve the function". Inside an
attention head these are `W_Q,i ↦ W_Q,i P_i`, `W_K,i ↦ W_K,i P_i^{-⊤}` with an invertible matrix
`P_i` that commutes with `𝓡`, and `W_V,i ↦ W_V,i P'_i`, `W_O,i ↦ P'_i⁻¹ W_O,i` with an invertible
`P'_i`; for a hidden unit of a gated layer the rescaling `(e_j, ω_j) ↦ (c_j e_j, c_j⁻¹ ω_j)`; and
`tanh` and GELU layers have none.

* `LayerKind.Inside q q'`: the weights `q'` are the image of `q` under a symmetry inside the layer.
* `LayerKind.Inside.out_eq`: then the layer is the same map.
* `LayerKind.generically_exists_chart`: at almost all weights the symmetries near the identity form
  a family with as many independent parameters as the paper counts *layer symmetries*.
* `LayerKind.rescale`: the weights with the reads multiplied by `a` and the write by `b`, for the
  rescalings of Appendix C.4.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [Fintype d] [DecidableEq d]

namespace LayerKind

/-- **`q'` is the image of the weights `q` under a symmetry inside the layer:** changes of basis
inside the heads, rescalings of the gated hidden units, or the maps (i) to (v) of Proposition 1. -/
def Inside : (κ : LayerKind T) → (κ.spec d).Wt → (κ.spec d).Wt → Prop
  | attention _sees H dh _K _b Rot => fun q q' => ∃ P P' : H → Matrix dh dh ℝ,
      (∀ i, IsUnit (P i).det ∧ P i * Rot = Rot * P i ∧ IsUnit (P' i).det)
        ∧ q' = ((fun i => q.1.1 i * P i, fun i => q.1.2.1 i * ((P i)⁻¹)ᵀ,
            fun i => q.1.2.2 i * P' i),
          (Matrix.of fun p a => ((P' p.1)⁻¹ * headWrite q.2 p.1) p.2 a : Matrix (H × dh) d ℝ))
  | tanh _hid => fun q q' => q' = q
  | gelu _hid => fun q q' => q' = q
  | swiglu hid => fun q q' => ∃ c : hid → ℝ, (∀ j, c j ≠ 0) ∧
      q' = ((q.1.1, (Matrix.of fun a j => q.1.2 a j * c j : Matrix d hid ℝ)),
        (Matrix.of fun j a => (c j)⁻¹ * q.2 j a : Matrix hid d ℝ))
  | geglu hid => fun q q' => ∃ c : hid → ℝ, (∀ j, c j ≠ 0) ∧
      q' = ((q.1.1, (Matrix.of fun a j => q.1.2 a j * c j : Matrix d hid ℝ)),
        (Matrix.of fun j a => (c j)⁻¹ * q.2 j a : Matrix hid d ℝ))
  | mla _sees H dh dc dq dR _K Rot ν ν' => fun q q' => ∃ σ : MlaSym H dh dc dq dR,
      σ.Valid ν ν' Rot ∧ q' = (σ.act q.1, σ.actWrite q.2)
  | mlaDirect _sees H dh dc dR _K Rot ν => fun q q' => ∃ σ : DirectSym H dh dc dR,
      σ.Valid ν Rot ∧ q' = (σ.act q.1, σ.actWrite q.2)

/-! ### Helpers for the two exact statements -/

/-- Helper: `(A B) (B⁻¹ C) = A C` for an invertible `B`. -/
private theorem mul_mul_inv_mul_ins {l m n : Type*} [Fintype m] [DecidableEq m] {B : Matrix m m ℝ}
    (hB : IsUnit B.det) (A : Matrix l m ℝ) (C : Matrix m n ℝ) : A * B * (B⁻¹ * C) = A * C := by
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left B C hB]

omit [Fintype d] [DecidableEq d] in
/-- Helper: the identity on the write, `1⁻¹ W_O,i = W_O,i` for every head. -/
private theorem of_inv_one_mul_headWrite_ins {H dh : Type} [Fintype dh] [DecidableEq dh]
    (W : Matrix (H × dh) d ℝ) :
    (Matrix.of fun p a => ((1 : Matrix dh dh ℝ)⁻¹ * headWrite W p.1) p.2 a : Matrix (H × dh) d ℝ)
      = W := by
  ext p a
  rw [Matrix.of_apply, inv_one, Matrix.one_mul]
  rfl

omit [Fintype T] in
/-- Helper: the softmax reads the scores only at the pairs of tokens that the mask allows. -/
private theorem attnWeights_congr_ins [Fintype T] (sees : T → T → Prop) [DecidableRel sees]
    {Z Z' : Matrix T T ℝ} (h : ∀ t s, sees t s → Z' t s = Z t s) :
    Skips.attnWeights sees Z' = Skips.attnWeights sees Z := by
  have hE : ∀ t s, (if sees t s then Real.exp (Z' t s) else 0)
      = if sees t s then Real.exp (Z t s) else 0 := by
    intro t s
    split_ifs with hts
    · rw [h t s hts]
    · rfl
  ext t s
  simp only [Skips.attnWeights, Matrix.of_apply, hE]
  split_ifs with hts
  · rw [h t s hts]
  · rfl

omit [DecidableEq d] in
/-- **The symmetries inside the heads preserve an attention layer:** `P_i` commutes with the kernel
at the pairs of tokens that the mask allows, so no score changes there, and `P'_i` cancels in
`W_V,i W_O,i`. -/
private theorem attention_out_eq_ins (sees : T → T → Prop) [DecidableRel sees] {H dh : Type}
    [Fintype H] [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    {Rot : Matrix dh dh ℝ} (hK : CommutesWith sees K Rot)
    (R : (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ))
    (W : Matrix (H × dh) d ℝ) {P P' : H → Matrix dh dh ℝ}
    (hP : ∀ i, IsUnit (P i).det ∧ P i * Rot = Rot * P i ∧ IsUnit (P' i).det) (v : Matrix T d ℝ) :
    (attentionLayer d sees H dh K b).out ((fun i => R.1 i * P i, fun i => R.2.1 i * ((P i)⁻¹)ᵀ,
        fun i => R.2.2 i * P' i),
        (Matrix.of fun p a => ((P' p.1)⁻¹ * headWrite W p.1) p.2 a : Matrix (H × dh) d ℝ)) v
      = (attentionLayer d sees H dh K b).out (R, W) v := by
  rw [attentionLayer_out, attentionLayer_out]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1, h2, h3⟩ := hP i
  -- the scores as entries of `(v W_Q,i) K(t, s) (v W_K,i)ᵀ`
  have hS : ∀ A B : Matrix T dh ℝ, ∀ t s,
      Skips.posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b i) A B t s
        = (Real.sqrt (Fintype.card dh))⁻¹ * (A * (K t s * Bᵀ)) t s + b i t s :=
    fun _ _ _ _ => rfl
  have hA : Skips.attnWeights sees (Skips.posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b i)
        (v * (R.1 i * P i)) (v * (R.2.1 i * ((P i)⁻¹)ᵀ)))
      = Skips.attnWeights sees (Skips.posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b i)
        (v * R.1 i) (v * R.2.1 i)) := by
    refine attnWeights_congr_ins sees fun t s hts => ?_
    -- `P_i K(t, s) P_i⁻¹ = K(t, s)`
    have e : v * (R.1 i * P i) * (K t s * (v * (R.2.1 i * ((P i)⁻¹)ᵀ))ᵀ)
        = v * R.1 i * (K t s * (v * R.2.1 i)ᵀ) := by
      rw [← Matrix.mul_assoc v, ← Matrix.mul_assoc v, Matrix.transpose_mul (v * R.2.1 i),
        Matrix.transpose_transpose, Matrix.mul_assoc _ (P i), ← Matrix.mul_assoc (P i),
        hK _ h2 t s hts, Matrix.mul_assoc (K t s), Matrix.mul_nonsing_inv_cancel_left _ _ h1]
    rw [hS, hS, e]
  -- the values times the write
  have hV : R.2.2 i * P' i * ((P' i)⁻¹ * headWrite W i) = R.2.2 i * headWrite W i :=
    mul_mul_inv_mul_ins h3 _ _
  show Skips.attnWeights sees (Skips.posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b i)
      (v * (R.1 i * P i)) (v * (R.2.1 i * ((P i)⁻¹)ᵀ))) * v
      * (R.2.2 i * P' i * ((P' i)⁻¹ * headWrite W i)) = _
  rw [hA, hV]

omit [DecidableEq d] [Fintype T] in
/-- **The rescalings of the hidden units preserve a gated layer:** `(v e_j c_j) (c_j⁻¹ ω_j)`. -/
private theorem gated_out_eq_ins (σ : ℝ → ℝ) {hid : Type} [Fintype hid]
    (G E : Matrix d hid ℝ) (W : Matrix hid d ℝ) {c : hid → ℝ} (hc : ∀ j, c j ≠ 0)
    (v : Matrix T d ℝ) :
    (gatedLayer T d σ hid).out ((G, (Matrix.of fun a j => E a j * c j : Matrix d hid ℝ)),
        (Matrix.of fun j a => (c j)⁻¹ * W j a : Matrix hid d ℝ)) v
      = (gatedLayer T d σ hid).out ((G, E), W) v := by
  ext t a
  show ∑ j, σ ((v * G) t j) * (v * (Matrix.of fun a j => E a j * c j : Matrix d hid ℝ)) t j
      * ((c j)⁻¹ * W j a) = ∑ j, σ ((v * G) t j) * (v * E) t j * W j a
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (v * (Matrix.of fun a j => E a j * c j : Matrix d hid ℝ)) t j = (v * E) t j * c j := by
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, mul_assoc]
  rw [e, ← mul_assoc (σ _), mul_assoc _ (c j), mul_inv_cancel_left₀ (hc j)]

omit [Fintype d] [DecidableEq d] in
/-- The rescalings with `c_j = 1`. -/
private theorem gated_refl_ins {hid : Type}
    (q : (Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ) :
    ∃ c : hid → ℝ, (∀ j, c j ≠ 0) ∧
      q = ((q.1.1, (Matrix.of fun a j => q.1.2 a j * c j : Matrix d hid ℝ)),
        (Matrix.of fun j a => (c j)⁻¹ * q.2 j a : Matrix hid d ℝ)) := by
  refine ⟨fun _ => 1, fun _ => one_ne_zero, Prod.ext (Prod.ext rfl ?_) ?_⟩
  · ext a j
    exact (mul_one _).symm
  · ext j a
    show _ = (1 : ℝ)⁻¹ * _
    rw [inv_one, one_mul]

section Identity

variable {H dh dc dq dR : Type} [Fintype dh] [DecidableEq dh] [Fintype dc] [DecidableEq dc]
  [Fintype dq] [DecidableEq dq] [Fintype dR] [DecidableEq dR]

/-- The identity as a symmetry of latent attention. -/
private def MlaSym.one_ins : MlaSym H dh dc dq dR := ⟨1, 1, 1, fun _ => 1, fun _ => 1⟩

/-- The identity as a symmetry of latent attention without query compression. -/
private def DirectSym.one_ins : DirectSym H dh dc dR := ⟨1, 1, fun _ => 1, fun _ => 1⟩

/-- The identity passes every normalization. -/
private theorem passes_one_ins (ν : Normalization) : ν.Passes (1 : Matrix dc dc ℝ) := by
  cases ν with
  | none => show IsUnit (1 : Matrix dc dc ℝ).det; rw [Matrix.det_one]; exact isUnit_one
  | rms ε => exact one_mem _

/-- The determinant of the identity is a unit. -/
private theorem isUnit_det_one_ins : IsUnit (1 : Matrix dc dc ℝ).det := by
  rw [Matrix.det_one]; exact isUnit_one

/-- The identity satisfies the conditions of Proposition 1. -/
private theorem MlaSym.one_valid_ins (ν ν' : Normalization) (Rot : Matrix dR dR ℝ) :
    (MlaSym.one_ins : MlaSym H dh dc dq dR).Valid ν ν' Rot :=
  ⟨passes_one_ins ν, passes_one_ins ν', isUnit_det_one_ins,
    (Matrix.one_mul Rot).trans (Matrix.mul_one Rot).symm, fun _ => isUnit_det_one_ins,
    fun _ => isUnit_det_one_ins⟩

/-- The same without query compression. -/
private theorem DirectSym.one_valid_ins (ν : Normalization) (Rot : Matrix dR dR ℝ) :
    (DirectSym.one_ins : DirectSym H dh dc dR).Valid ν Rot :=
  ⟨passes_one_ins ν, isUnit_det_one_ins,
    (Matrix.one_mul Rot).trans (Matrix.mul_one Rot).symm, fun _ => isUnit_det_one_ins,
    fun _ => isUnit_det_one_ins⟩

omit [Fintype d] [DecidableEq d] in
/-- The identity leaves the inner weights in their place. -/
private theorem MlaSym.one_act_ins (R : MlaIn d H dh dc dq dR) : MlaSym.one_ins.act R = R := by
  simp only [MlaSym.act, MlaSym.one_ins, inv_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.transpose_one]

omit [Fintype d] [DecidableEq d] in
/-- The same without query compression. -/
private theorem DirectSym.one_act_ins (R : DirectIn d H dh dc dR) :
    DirectSym.one_ins.act R = R := by
  simp only [DirectSym.act, DirectSym.one_ins, inv_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.transpose_one]

end Identity

omit [DecidableEq d] in
/-- The identity is a symmetry. -/
theorem Inside.refl (κ : LayerKind T) (q : (κ.spec d).Wt) : κ.Inside q q := by
  cases κ with
  | attention sees H dh K b Rot =>
    refine ⟨fun _ => 1, fun _ => 1, fun _ => ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [Matrix.det_one]; exact isUnit_one
    · rw [Matrix.one_mul, Matrix.mul_one]
    · rw [Matrix.det_one]; exact isUnit_one
    · refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (of_inv_one_mul_headWrite_ins _).symm
      · exact funext fun i => (Matrix.mul_one _).symm
      · funext i
        show q.1.2.1 i = q.1.2.1 i * ((1 : Matrix dh dh ℝ)⁻¹)ᵀ
        rw [inv_one, Matrix.transpose_one, Matrix.mul_one]
      · exact funext fun i => (Matrix.mul_one _).symm
  | tanh hid => rfl
  | gelu hid => rfl
  | swiglu hid => exact gated_refl_ins q
  | geglu hid => exact gated_refl_ins q
  | mla sees H dh dc dq dR K Rot ν ν' =>
    exact ⟨MlaSym.one_ins, MlaSym.one_valid_ins ν ν' Rot,
      Prod.ext (MlaSym.one_act_ins q.1).symm (of_inv_one_mul_headWrite_ins _).symm⟩
  | mlaDirect sees H dh dc dR K Rot ν =>
    exact ⟨DirectSym.one_ins, DirectSym.one_valid_ins ν Rot,
      Prod.ext (DirectSym.one_act_ins q.1).symm (of_inv_one_mul_headWrite_ins _).symm⟩

omit [DecidableEq d] in
/-- **The symmetries inside a layer preserve its map.** -/
theorem Inside.out_eq {κ : LayerKind T} {t : T} (h : κ.Scope d t) {q q' : (κ.spec d).Wt}
    (hq : κ.Inside q q') (v : Matrix T d ℝ) : (κ.spec d).out q' v = (κ.spec d).out q v := by
  cases κ with
  | attention sees H dh K b Rot =>
    obtain ⟨P, P', hP, rfl⟩ := hq
    exact attention_out_eq_ins sees K b h.2.2.2.2.1 q.1 q.2 hP v
  | tanh hid => rw [show q' = q from hq]
  | gelu hid => rw [show q' = q from hq]
  | swiglu hid =>
    obtain ⟨c, hc, rfl⟩ := hq
    exact gated_out_eq_ins Skips.silu q.1.1 q.1.2 q.2 hc v
  | geglu hid =>
    obtain ⟨c, hc, rfl⟩ := hq
    exact gated_out_eq_ins Skips.gelu q.1.1 q.1.2 q.2 hc v
  | mla sees H dh dc dq dR K Rot ν ν' =>
    -- Proposition 1
    obtain ⟨σ, hσ, rfl⟩ := hq
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hR, -, hK⟩ := h
    exact mlaLayer_act sees K Rot hR hK ν ν' σ hσ q.1 q.2 v
  | mlaDirect sees H dh dc dR K Rot ν =>
    obtain ⟨σ, hσ, rfl⟩ := hq
    obtain ⟨-, -, -, -, -, -, hR, -, hK⟩ := h
    exact directLayer_act sees K Rot hR hK ν σ hσ q.1 q.2 v

/-! ### Helpers for the symmetries near the identity -/

section Exponentials

variable {E F G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The map `f` has at `0` a strict derivative with the values `l`.** With this form a derivative
is computed by rules, and compared with a known direction by its values only. -/
private def StrictAt_ins (f l : E → F) : Prop :=
  ∃ f' : E →L[ℝ] F, HasStrictFDerivAt f f' 0 ∧ ∀ v, f' v = l v

/-- A constant map. -/
private theorem StrictAt_ins.const (c : F) : StrictAt_ins (fun _ : E => c) fun _ => 0 :=
  ⟨0, hasStrictFDerivAt_const c 0, fun _ => rfl⟩

/-- The values of the derivative can be rewritten. -/
private theorem StrictAt_ins.congr {f l l' : E → F} (h : StrictAt_ins f l) (e : ∀ v, l v = l' v) :
    StrictAt_ins f l' := by
  obtain ⟨f', hf, hl⟩ := h
  exact ⟨f', hf, fun v => (hl v).trans (e v)⟩

/-- A linear map after `f`. -/
private theorem StrictAt_ins.comp_left [FiniteDimensional ℝ F] {f l : E → F} (L : F →ₗ[ℝ] G)
    (h : StrictAt_ins f l) : StrictAt_ins (fun x => L (f x)) fun v => L (l v) := by
  obtain ⟨f', hf, hl⟩ := h
  exact ⟨_, (LinearMap.toContinuousLinearMap L).hasStrictFDerivAt.comp (0 : E) hf,
    fun v => congrArg L (hl v)⟩

/-- A linear map before `f`. -/
private theorem StrictAt_ins.comp_right [FiniteDimensional ℝ G] {f l : E → F} (L : G →ₗ[ℝ] E)
    (h : StrictAt_ins f l) : StrictAt_ins (fun x => f (L x)) fun v => l (L v) := by
  obtain ⟨f', hf, hl⟩ := h
  have hf' : HasStrictFDerivAt f f' (LinearMap.toContinuousLinearMap L 0) := by rwa [map_zero]
  exact ⟨_, hf'.comp (0 : G) (LinearMap.toContinuousLinearMap L).hasStrictFDerivAt,
    fun v => hl (L v)⟩

/-- A pair of maps. -/
private theorem StrictAt_ins.prodMk {f l : E → F} {g m : E → G} (hf : StrictAt_ins f l)
    (hg : StrictAt_ins g m) : StrictAt_ins (fun x => (f x, g x)) fun v => (l v, m v) := by
  obtain ⟨f', hf, hl⟩ := hf
  obtain ⟨g', hg, hm⟩ := hg
  exact ⟨f'.prod g', hf.prodMk hg, fun v => Prod.ext (hl v) (hm v)⟩

/-- A family of maps. -/
private theorem StrictAt_ins.pi {ι : Type*} [Fintype ι] {f l : E → ι → F}
    (h : ∀ i, StrictAt_ins (fun x => f x i) fun v => l v i) : StrictAt_ins f l := by
  choose f' hf hl using h
  exact ⟨ContinuousLinearMap.pi f', hasStrictFDerivAt_pi.2 hf, fun v => funext fun i => hl i v⟩

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- A matrix-valued map, entry by entry. -/
private theorem StrictAt_ins.matrix {f k : E → Matrix m n ℝ}
    (h : ∀ a b, StrictAt_ins (fun x => f x a b) fun v => k v a b) : StrictAt_ins f k := by
  choose f' hf hl using h
  exact ⟨ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b => f' a b,
    hasStrictFDerivAt_pi.2 fun a => hasStrictFDerivAt_pi.2 fun b => hf a b,
    fun v => Matrix.ext fun a b => hl a b v⟩

/-- An entry of a matrix-valued map. -/
private theorem StrictAt_ins.entry {f k : E → Matrix m n ℝ} (h : StrictAt_ins f k) (a : m) (b : n) :
    StrictAt_ins (fun x => f x a b) fun v => k v a b := by
  obtain ⟨f', hf, hl⟩ := h
  exact ⟨_, hasStrictFDerivAt_pi'.1 (hasStrictFDerivAt_pi'.1 hf a) b,
    fun v => congrFun (congrFun (hl v) a) b⟩

/-- The transposed matrices. -/
private theorem StrictAt_ins.transpose {f k : E → Matrix m n ℝ} (h : StrictAt_ins f k) :
    StrictAt_ins (fun x => (f x)ᵀ) fun v => (k v)ᵀ :=
  .matrix fun a b => h.entry b a

/-- **The product rule** for numbers. -/
private theorem StrictAt_ins.mul_real {f k g j : E → ℝ} (hf : StrictAt_ins f k)
    (hg : StrictAt_ins g j) :
    StrictAt_ins (fun x => f x * g x) fun v => k v * g 0 + f 0 * j v := by
  obtain ⟨f', hf, hk⟩ := hf
  obtain ⟨g', hg, hj⟩ := hg
  refine ⟨_, hf.fun_mul hg, fun v => ?_⟩
  show f 0 * g' v + g 0 * f' v = _
  rw [hk, hj, add_comm, mul_comm (g 0)]

/-- A finite sum of maps with values in the numbers. -/
private theorem StrictAt_ins.sum {f k : m → E → ℝ} (h : ∀ a, StrictAt_ins (f a) (k a)) :
    StrictAt_ins (fun x => ∑ a, f a x) fun v => ∑ a, k a v := by
  choose f' hf hl using h
  refine ⟨∑ a, f' a, HasStrictFDerivAt.fun_sum fun a _ => hf a, fun v => ?_⟩
  rw [_root_.sum_apply]
  exact Finset.sum_congr rfl fun a _ => hl a v

/-- **The product rule** for matrices, `(f g)' = f' g + f g'`. -/
private theorem StrictAt_ins.mul {f k : E → Matrix l m ℝ} {g j : E → Matrix m n ℝ}
    (hf : StrictAt_ins f k) (hg : StrictAt_ins g j) :
    StrictAt_ins (fun x => f x * g x) fun v => k v * g 0 + f 0 * j v :=
  .matrix fun a b => (StrictAt_ins.sum fun c => (hf.entry a c).mul_real (hg.entry c b)).congr
    fun _ => Finset.sum_add_distrib

variable [DecidableEq n] [FiniteDimensional ℝ E]

/-- **The exponential of a linear map** `π` into the square matrices has the derivative `π`. -/
private theorem StrictAt_ins.exp (π : E →ₗ[ℝ] Matrix n n ℝ) :
    StrictAt_ins (fun x => NormedSpace.exp (π x)) fun v => π v := by
  have hg : HasStrictFDerivAt (fun Y : Matrix n n ℝ => NormedSpace.exp Y)
      (ContinuousLinearMap.id ℝ (Matrix n n ℝ)) (LinearMap.toContinuousLinearMap π 0) := by
    rw [map_zero]
    exact Skips.hasStrictFDerivAt_matrix_exp_zero
  exact ⟨_, hg.comp (0 : E) (LinearMap.toContinuousLinearMap π).hasStrictFDerivAt, fun v => rfl⟩

/-- **Its inverse,** `exp (-π)`, has the derivative `-π`. -/
private theorem StrictAt_ins.exp_inv (π : E →ₗ[ℝ] Matrix n n ℝ) :
    StrictAt_ins (fun x => (NormedSpace.exp (π x))⁻¹) fun v => -π v := by
  have h := StrictAt_ins.exp (-π)
  simp only [LinearMap.neg_apply, Matrix.exp_neg] at h
  exact h

omit [Fintype n] [DecidableEq n] in
/-- The exponential of a linear function has the derivative `π`. -/
private theorem StrictAt_ins.exp_real (π : E →ₗ[ℝ] ℝ) :
    StrictAt_ins (fun x => Real.exp (π x)) fun v => π v := by
  have h := (Real.hasStrictDerivAt_exp
    (LinearMap.toContinuousLinearMap π 0)).comp_hasStrictFDerivAt (0 : E)
    (LinearMap.toContinuousLinearMap π).hasStrictFDerivAt
  refine ⟨_, h, fun w => ?_⟩
  show Real.exp (π 0) * π w = π w
  rw [map_zero, Real.exp_zero, one_mul]

omit [Fintype l] [Fintype m] [Fintype n] [DecidableEq n] in
/-- **A family with `k` parameters from a family on a space of dimension `k`:** compose with a
linear equivalence of `ℝ^k` with this space. The derivative `D` is given by its values. -/
private theorem exists_chart_ins {S : F → Prop} {q : F} {Ψ D : E → F}
    (hΨ : StrictAt_ins Ψ D) (h0 : Ψ 0 = q) (hD : ∀ x, D x = 0 → x = 0) {k : ℕ}
    (hk : Module.finrank ℝ E = k) (hS : ∀ x, S (Ψ x)) :
    ∃ (Φ : (Fin k → ℝ) → F) (Φ' : (Fin k → ℝ) →L[ℝ] F),
      HasStrictFDerivAt Φ Φ' 0 ∧ Φ 0 = q ∧ Function.Injective Φ' ∧ ∀ m, S (Φ m) := by
  obtain ⟨Ψ', hΨ, hl⟩ := hΨ
  let e : (Fin k → ℝ) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun, hk])
  have he : HasStrictFDerivAt Ψ Ψ' (e 0) := by rwa [map_zero]
  refine ⟨fun x => Ψ (e x), Ψ'.comp (e : (Fin k → ℝ) →L[ℝ] E),
    he.comp (0 : Fin k → ℝ) e.hasStrictFDerivAt, ?_,
    (injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => hS _⟩
  · show Ψ (e 0) = q
    rw [map_zero, h0]
  · have h1 : e x = 0 := hD _ ((hl _).symm.trans hx)
    exact e.injective (h1.trans (map_zero e).symm)

end Exponentials

/-- The determinant of an exponential is a unit. -/
private theorem isUnit_det_exp_ins {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    IsUnit (NormedSpace.exp A).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp A)

set_option backward.isDefEq.respectTransparency false in
/-- The exponential of a matrix that commutes with `𝓡` commutes with `𝓡`. -/
private theorem exp_commute_ins {n : Type*} [Fintype n] [DecidableEq n] {A R : Matrix n n ℝ}
    (h : A * R = R * A) : NormedSpace.exp A * R = R * NormedSpace.exp A := by
  open scoped Matrix.Norms.Operator in exact (Commute.exp_left (show Commute A R from h)).eq

/-- The exponential of an element of the tangent space passes the normalization: the exponential of
an antisymmetric matrix is orthogonal. -/
private theorem passes_exp_ins {n : Type*} [Fintype n] [DecidableEq n] {ν : Normalization}
    {A : Matrix n n ℝ} (h : A ∈ ν.lie n) : ν.Passes (NormedSpace.exp A) := by
  cases ν with
  | none => exact isUnit_det_exp_ins A
  | rms ε => exact Skips.exp_mem_orthogonalGroup_of_transpose_eq_neg h

/-- Helper: a matrix with independent columns can be cancelled on the left. -/
private theorem eq_zero_of_mul_ins {m n p : Type} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype p] {A : Matrix m n ℝ} {X : Matrix n p ℝ} (hA : A.rank = Fintype.card n)
    (h : A * X = 0) : X = 0 := by
  obtain ⟨L, hL⟩ := exists_left_inverse_mlh hA
  exact mul_left_cancel_mlh hL (h.trans (Matrix.mul_zero A).symm)

/-! ### The four charts -/

omit [DecidableEq d] in
/-- **Attention:** the maps with `P_i = exp Γ_i`, `P'_i = exp Γ'_i`, where `Γ_i` commutes with
`𝓡`. -/
private theorem exists_chart_attention_ins (sees : T → T → Prop) [DecidableRel sees] {H dh : Type}
    [Fintype H] [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (Rot : Matrix dh dh ℝ)
    (q : ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ)
    (hQ : ∀ i, (q.1.1 i).rank = Fintype.card dh) (hV : ∀ i, (q.1.2.2 i).rank = Fintype.card dh)
    {k : ℕ} (hk : k = Fintype.card H * (Module.finrank ℝ (Skips.commutant Rot)
      + Fintype.card dh ^ 2)) :
    ∃ (Φ : (Fin k → ℝ) → ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ))
          × Matrix (H × dh) d ℝ)
      (Φ' : (Fin k → ℝ) →L[ℝ] ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ))
          × Matrix (H × dh) d ℝ),
      HasStrictFDerivAt Φ Φ' 0 ∧ Φ 0 = q ∧ Function.Injective Φ'
        ∧ ∀ m, (attention sees H dh K b Rot).Inside q (Φ m) := by
  -- the projections to `Γ_i` and `Γ'_i`
  let π : H → (H → Skips.commutant Rot × Matrix dh dh ℝ) →ₗ[ℝ] Matrix dh dh ℝ := fun i =>
    (Skips.commutant Rot).subtype ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.proj i
  let π' : H → (H → Skips.commutant Rot × Matrix dh dh ℝ) →ₗ[ℝ] Matrix dh dh ℝ := fun i =>
    LinearMap.snd ℝ _ _ ∘ₗ LinearMap.proj i
  have hΨ : StrictAt_ins (fun x : H → Skips.commutant Rot × Matrix dh dh ℝ =>
      (((fun i => q.1.1 i * NormedSpace.exp (π i x),
        fun i => q.1.2.1 i * ((NormedSpace.exp (π i x))⁻¹)ᵀ,
        fun i => q.1.2.2 i * NormedSpace.exp (π' i x)),
        Matrix.of fun p a => ((NormedSpace.exp (π' p.1 x))⁻¹ * headWrite q.2 p.1) p.2 a) :
        ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ))
      _ :=
    ((StrictAt_ins.pi fun i => (StrictAt_ins.const (q.1.1 i)).mul (.exp (π i))).prodMk
      ((StrictAt_ins.pi fun i => (StrictAt_ins.const (q.1.2.1 i)).mul
          (StrictAt_ins.exp_inv (π i)).transpose).prodMk
        (StrictAt_ins.pi fun i => (StrictAt_ins.const (q.1.2.2 i)).mul (.exp (π' i))))).prodMk
      (StrictAt_ins.matrix fun p a =>
        ((StrictAt_ins.exp_inv (π' p.1)).mul (.const (headWrite q.2 p.1))).entry p.2 a)
  refine exists_chart_ins (F := ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ))
    × Matrix (H × dh) d ℝ) (S := fun q' => (attention sees H dh K b Rot).Inside q q') hΨ
    ?_ ?_ ?_ ?_
  · -- `exp 0 = 1`
    simp only [map_zero, NormedSpace.exp_zero, Matrix.mul_one, inv_one, Matrix.transpose_one]
    exact Prod.ext rfl (by simpa only [inv_one] using of_inv_one_mul_headWrite_ins q.2)
  · -- the directions `W_Q,i Γ_i` and `W_V,i Γ'_i` determine `Γ_i` and `Γ'_i`
    intro x hx
    refine funext fun i => Prod.ext (Subtype.ext ?_) ?_
    · refine eq_zero_of_mul_ins (hQ i) ?_
      have e : (0 : Matrix d dh ℝ) * NormedSpace.exp (π i 0) + q.1.1 i * π i x = 0 :=
        congrFun (congrArg (fun r => r.1.1) hx) i
      rwa [Matrix.zero_mul, zero_add] at e
    · refine eq_zero_of_mul_ins (hV i) ?_
      have e : (0 : Matrix d dh ℝ) * NormedSpace.exp (π' i 0) + q.1.2.2 i * π' i x = 0 :=
        congrFun (congrArg (fun r => r.1.2.2) hx) i
      rwa [Matrix.zero_mul, zero_add] at e
  · rw [hk, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  · exact fun x => ⟨fun i => NormedSpace.exp (π i x), fun i => NormedSpace.exp (π' i x), fun i =>
      ⟨isUnit_det_exp_ins _, exp_commute_ins (x i).1.2, isUnit_det_exp_ins _⟩, rfl⟩

omit [Fintype T] [DecidableEq d] in
/-- **Gated layers:** the rescalings with `c_j = exp x_j`. -/
private theorem exists_chart_gated_ins {hid : Type} [Fintype hid]
    (q : (Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ) (k₀ : d)
    (hq : ∀ j, q.1.2 k₀ j ≠ 0) :
    ∃ (Φ : (Fin (Fintype.card hid) → ℝ) → (Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ)
      (Φ' : (Fin (Fintype.card hid) → ℝ) →L[ℝ]
        (Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ),
      HasStrictFDerivAt Φ Φ' 0 ∧ Φ 0 = q ∧ Function.Injective Φ'
        ∧ ∀ m, ∃ c : hid → ℝ, (∀ j, c j ≠ 0) ∧
          Φ m = ((q.1.1, (Matrix.of fun a j => q.1.2 a j * c j : Matrix d hid ℝ)),
            (Matrix.of fun j a => (c j)⁻¹ * q.2 j a : Matrix hid d ℝ)) := by
  let π : hid → (hid → ℝ) →ₗ[ℝ] ℝ := fun j => LinearMap.proj j
  have hΨ : StrictAt_ins (fun x : hid → ℝ =>
      (((q.1.1, Matrix.of fun a j => q.1.2 a j * Real.exp (π j x)),
        Matrix.of fun j a => Real.exp ((-π j) x) * q.2 j a) :
        (Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ)) _ :=
    ((StrictAt_ins.const q.1.1).prodMk (StrictAt_ins.matrix fun a j =>
      (StrictAt_ins.const (q.1.2 a j)).mul_real (.exp_real (π j)))).prodMk
      (StrictAt_ins.matrix fun j a => (StrictAt_ins.exp_real (-π j)).mul_real (.const (q.2 j a)))
  refine exists_chart_ins (S := fun q' => ∃ c : hid → ℝ, (∀ j, c j ≠ 0) ∧
    q' = ((q.1.1, (Matrix.of fun a j => q.1.2 a j * c j : Matrix d hid ℝ)),
      (Matrix.of fun j a => (c j)⁻¹ * q.2 j a : Matrix hid d ℝ))) hΨ ?_ ?_ ?_ ?_
  · -- `exp 0 = 1`
    simp only [map_zero, Real.exp_zero, mul_one, one_mul]
    rfl
  · -- the direction `e_j x_j` determines `x_j`
    intro x hx
    funext j
    have e : 0 * Real.exp (π j 0) + q.1.2 k₀ j * x j = 0 :=
      congrFun (congrFun (congrArg (fun r => r.1.2) hx) k₀) j
    rw [zero_mul, zero_add] at e
    exact (mul_eq_zero.1 e).resolve_left (hq j)
  · exact Module.finrank_fintype_fun_eq_card ℝ
  · refine fun x => ⟨fun j => Real.exp (π j x), fun j => Real.exp_ne_zero _, ?_⟩
    simp only [LinearMap.neg_apply, Real.exp_neg]

section LatentCharts

variable {H dh dc dq dR : Type} [Fintype H] [Fintype dh] [DecidableEq dh] [Fintype dc]
  [DecidableEq dc] [Fintype dq] [DecidableEq dq] [Fintype dR] [DecidableEq dR]

/-- The matrices of Proposition 1 as exponentials of the elements of the tangent space. -/
private noncomputable def expSym_ins {ν ν' : Normalization} {Rot : Matrix dR dR ℝ}
    (x : MlaLie H dh dc dq dR ν ν' Rot) : MlaSym H dh dc dq dR :=
  ⟨NormedSpace.exp (x.1 : Matrix dc dc ℝ), NormedSpace.exp (x.2.1 : Matrix dq dq ℝ),
    NormedSpace.exp (x.2.2.1 : Matrix dR dR ℝ), fun i => NormedSpace.exp (x.2.2.2.1 i),
    fun i => NormedSpace.exp (x.2.2.2.2 i)⟩

omit [Fintype H] in
/-- They satisfy the conditions of Proposition 1. -/
private theorem expSym_valid_ins {ν ν' : Normalization} {Rot : Matrix dR dR ℝ}
    (x : MlaLie H dh dc dq dR ν ν' Rot) : (expSym_ins x).Valid ν ν' Rot :=
  ⟨passes_exp_ins x.1.2, passes_exp_ins x.2.1.2, isUnit_det_exp_ins _,
    exp_commute_ins x.2.2.1.2, fun _ => isUnit_det_exp_ins _, fun _ => isUnit_det_exp_ins _⟩

omit [Fintype H] in
/-- At `0` they are the identity. -/
private theorem expSym_zero_ins {ν ν' : Normalization} {Rot : Matrix dR dR ℝ} :
    expSym_ins (0 : MlaLie H dh dc dq dR ν ν' Rot) = MlaSym.one_ins := by
  simp only [expSym_ins, MlaSym.one_ins, Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero,
    Pi.zero_apply, NormedSpace.exp_zero]

omit [DecidableEq d] in
/-- **The maps (i) to (v) of Proposition 1 near the identity** have the derivative `mlaDir`. -/
private theorem strictAt_mla_ins (ν ν' : Normalization) (Rot : Matrix dR dR ℝ)
    (q : MlaWt d H dh dc dq dR) :
    StrictAt_ins (fun x : MlaLie H dh dc dq dR ν ν' Rot =>
        (((expSym_ins x).act q.1, (expSym_ins x).actWrite q.2) : MlaWt d H dh dc dq dR))
      fun x => mlaDir ν ν' Rot q x := by
  -- the projections to `γ`, `γ'`, `ζ`, `κ_i` and `κ'_i`
  let πG : MlaLie H dh dc dq dR ν ν' Rot →ₗ[ℝ] Matrix dc dc ℝ :=
    { toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let πG' : MlaLie H dh dc dq dR ν ν' Rot →ₗ[ℝ] Matrix dq dq ℝ :=
    { toFun := fun x => x.2.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let πZ : MlaLie H dh dc dq dR ν ν' Rot →ₗ[ℝ] Matrix dR dR ℝ :=
    { toFun := fun x => x.2.2.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let πP : H → MlaLie H dh dc dq dR ν ν' Rot →ₗ[ℝ] Matrix dh dh ℝ := fun i =>
    { toFun := fun x => x.2.2.2.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let πP' : H → MlaLie H dh dc dq dR ν ν' Rot →ₗ[ℝ] Matrix dh dh ℝ := fun i =>
    { toFun := fun x => x.2.2.2.2 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have z : ∀ {n : Type} [Fintype n] [DecidableEq n]
      (π : MlaLie H dh dc dq dR ν ν' Rot →ₗ[ℝ] Matrix n n ℝ), NormedSpace.exp (π 0) = 1 :=
    fun π => by rw [map_zero, NormedSpace.exp_zero]
  -- the product rule for `A exp(π)` and for `exp(π)⁻¹ A B`
  have r1 : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
      (π : MlaLie H dh dc dq dR ν ν' Rot →ₗ[ℝ] Matrix n n ℝ),
      StrictAt_ins (fun x => A * NormedSpace.exp (π x)) fun v => A * π v := fun A π =>
    ((StrictAt_ins.const A).mul (.exp π)).congr fun v => by rw [Matrix.zero_mul, zero_add]
  have r2 : ∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
      (π : MlaLie H dh dc dq dR ν ν' Rot →ₗ[ℝ] Matrix m m ℝ) (A : Matrix m n ℝ),
      StrictAt_ins (fun x => (NormedSpace.exp (π x))⁻¹ * A) fun v => -(π v * A) := fun π A =>
    ((StrictAt_ins.exp_inv π).mul (.const A)).congr fun v => by
      rw [Matrix.mul_zero, add_zero, Matrix.neg_mul]
  have r3 : ∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (π : MlaLie H dh dc dq dR ν ν' Rot →ₗ[ℝ] Matrix m m ℝ) (A : Matrix m n ℝ)
      (π' : MlaLie H dh dc dq dR ν ν' Rot →ₗ[ℝ] Matrix n n ℝ),
      StrictAt_ins (fun x => (NormedSpace.exp (π x))⁻¹ * A * NormedSpace.exp (π' x))
        fun v => A * π' v - π v * A := fun π A π' =>
    ((r2 π A).mul (.exp π')).congr fun v => by
      rw [z, z, inv_one, Matrix.one_mul, Matrix.mul_one, neg_add_eq_sub]
  have r4 : ∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (π : MlaLie H dh dc dq dR ν ν' Rot →ₗ[ℝ] Matrix m m ℝ) (A : Matrix m n ℝ)
      (π' : MlaLie H dh dc dq dR ν ν' Rot →ₗ[ℝ] Matrix n n ℝ),
      StrictAt_ins (fun x => (NormedSpace.exp (π x))⁻¹ * A * ((NormedSpace.exp (π' x))⁻¹)ᵀ)
        fun v => -(A * (π' v)ᵀ) - π v * A := fun π A π' =>
    ((r2 π A).mul (StrictAt_ins.exp_inv π').transpose).congr fun v => by
      simp only [z, inv_one, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
        Matrix.transpose_neg, Matrix.mul_neg]
      abel
  exact ((r1 q.1.DKV πG).prodMk ((r1 q.1.DQ πG').prodMk ((r1 q.1.KR πZ).prodMk
    ((StrictAt_ins.pi fun i => r3 πG' (q.1.UQ i) (πP i)).prodMk
    ((StrictAt_ins.pi fun i => r4 πG (q.1.UK i) (πP i)).prodMk
    ((StrictAt_ins.pi fun i => r3 πG (q.1.UV i) (πP' i)).prodMk
    (StrictAt_ins.pi fun i => r4 πG' (q.1.QR i) πZ))))))).prodMk
    (StrictAt_ins.matrix fun p a => (r2 (πP' p.1) (headWrite q.2 p.1)).entry p.2 a)

omit [DecidableEq d] in
/-- **Latent attention:** the maps (i) to (v) near the identity. -/
private theorem exists_chart_mla_ins (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (Rot : Matrix dR dR ℝ) (ν ν' : Normalization)
    {q : MlaWt d H dh dc dq dR}
    (h1 : q.1.DKV.rank = Fintype.card dc) (h2 : q.1.DQ.rank = Fintype.card dq)
    (h3 : q.1.KR.rank = Fintype.card dR) (h4 : ∀ i, (q.1.UQ i).rank = Fintype.card dh)
    (h5 : ∀ i, (q.1.UV i).rank = Fintype.card dh) {k : ℕ}
    (hk : Module.finrank ℝ (MlaLie H dh dc dq dR ν ν' Rot) = k) :
    ∃ (Φ : (Fin k → ℝ) → MlaWt d H dh dc dq dR) (Φ' : (Fin k → ℝ) →L[ℝ] MlaWt d H dh dc dq dR),
      HasStrictFDerivAt Φ Φ' 0 ∧ Φ 0 = q ∧ Function.Injective Φ'
        ∧ ∀ m, (mla sees H dh dc dq dR K Rot ν ν').Inside q (Φ m) := by
  refine exists_chart_ins (F := MlaWt d H dh dc dq dR)
    (S := fun q' => (mla sees H dh dc dq dR K Rot ν ν').Inside q q')
    (strictAt_mla_ins ν ν' Rot q) ?_
    ((injective_iff_map_eq_zero _).1 (mlaDir_injective ν ν' Rot h1 h2 h3 h4 h5)) hk
    fun x => ⟨expSym_ins x, expSym_valid_ins x, rfl⟩
  rw [expSym_zero_ins]
  exact Prod.ext (MlaSym.one_act_ins q.1) (of_inv_one_mul_headWrite_ins q.2)

/-- **Latent attention without query compression:** the maps (i), (iii), (iv) and (v) near the
identity. They are those of latent attention with `W_DQ = 1` and `G' = exp 0 = 1`. -/
private theorem exists_chart_direct_ins (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (Rot : Matrix dR dR ℝ) (ν : Normalization)
    {q : DirectWt d H dh dc dR}
    (h1 : q.1.DKV.rank = Fintype.card dc) (h2 : q.1.KR.rank = Fintype.card dR)
    (h3 : ∀ i, (q.1.Q i).rank = Fintype.card dh) (h4 : ∀ i, (q.1.UV i).rank = Fintype.card dh)
    {k : ℕ} (hk : Module.finrank ℝ (DirectLie H dh dc dR ν Rot) = k) :
    ∃ (Φ : (Fin k → ℝ) → DirectWt d H dh dc dR) (Φ' : (Fin k → ℝ) →L[ℝ] DirectWt d H dh dc dR),
      HasStrictFDerivAt Φ Φ' 0 ∧ Φ 0 = q ∧ Function.Injective Φ'
        ∧ ∀ m, (mlaDirect sees H dh dc dR K Rot ν).Inside q (Φ m) := by
  have hΨ := ((strictAt_mla_ins ν ν Rot (withDQ 1 q)).comp_right (zeroLie d ν Rot)).comp_left dropDQ
  -- the symmetry of the layer without query compression
  let σ : DirectLie H dh dc dR ν Rot → DirectSym H dh dc dR := fun x =>
    ⟨NormedSpace.exp (x.1 : Matrix dc dc ℝ), NormedSpace.exp (x.2.1 : Matrix dR dR ℝ),
      fun i => NormedSpace.exp (x.2.2.1 i), fun i => NormedSpace.exp (x.2.2.2 i)⟩
  have hσ : ∀ x, dropDQ ((expSym_ins (zeroLie d ν Rot x)).act (withDQ 1 q).1,
      (expSym_ins (zeroLie d ν Rot x)).actWrite (withDQ 1 q).2) = ((σ x).act q.1,
        (σ x).actWrite q.2) := by
    intro x
    have e : ∀ {n : Type} (A : Matrix d n ℝ),
        (NormedSpace.exp (((0 : ν.lie d) : Matrix d d ℝ)))⁻¹ * A = A := fun A => by
      rw [ZeroMemClass.coe_zero, NormedSpace.exp_zero, inv_one, Matrix.one_mul]
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext rfl
      (Prod.ext rfl (funext fun i => ?_)))))) rfl
    · exact congrArg (· * _) (e (q.1.Q i))
    · exact congrArg (· * _) (e (q.1.QR i))
  refine exists_chart_ins (F := DirectWt d H dh dc dR)
    (S := fun q' => (mlaDirect sees H dh dc dR K Rot ν).Inside q q')
    hΨ ?_ ((injective_iff_map_eq_zero (directDir ν Rot q)).1
      (directDir_injective ν Rot h1 h2 h3 h4)) hk
    fun x => ⟨σ x, ⟨passes_exp_ins x.1.2, isUnit_det_exp_ins _, exp_commute_ins x.2.1.2,
      fun _ => isUnit_det_exp_ins _, fun _ => isUnit_det_exp_ins _⟩, hσ x⟩
  have h0 : σ 0 = DirectSym.one_ins := by
    simp only [σ, DirectSym.one_ins, Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero,
      Pi.zero_apply, NormedSpace.exp_zero]
  refine (hσ 0).trans ?_
  rw [h0]
  exact Prod.ext (DirectSym.one_act_ins q.1) (of_inv_one_mul_headWrite_ins q.2)

end LatentCharts

omit [Fintype T] in
/-- **`tanh` and GELU layers** have no symmetries inside: the constant family. -/
private theorem exists_chart_zero_ins {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : F) : ∃ (Φ : (Fin 0 → ℝ) → F) (Φ' : (Fin 0 → ℝ) →L[ℝ] F),
      HasStrictFDerivAt Φ Φ' 0 ∧ Φ 0 = q ∧ Function.Injective Φ' ∧ ∀ m, Φ m = q :=
  ⟨fun _ => q, 0, hasStrictFDerivAt_const q 0, rfl, Function.injective_of_subsingleton _,
    fun _ => rfl⟩

/-- At generic weights of an attention layer the `W_Q,i` and the `W_V,i` have independent
columns. -/
private theorem generic_attention_ins {H dh : Type} [Fintype H] [Fintype dh] [DecidableEq dh]
    (h : Fintype.card dh ≤ Fintype.card d) :
    Generically fun q : ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ))
        × Matrix (H × dh) d ℝ => (∀ i, (q.1.1 i).rank = Fintype.card dh)
      ∧ ∀ i, (q.1.2.2 i).rank = Fintype.card dh :=
  (Generically.all fun i => generically_rank_linear_mlf (E := ((H → Matrix d dh ℝ)
      × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ) h (fun q => q.1.1 i)
      (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((fun _ => M, 0, 0), 0), rfl⟩).and
    (Generically.all fun i => generically_rank_linear_mlf (E := ((H → Matrix d dh ℝ)
      × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ) h (fun q => q.1.2.2 i)
      (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, 0, fun _ => M), 0), rfl⟩)

omit [DecidableEq d] in
/-- At generic weights of a gated layer no entry `k₀` of a column `e_j` is zero. -/
private theorem generic_gated_ins (hid : Type) [Fintype hid] (k₀ : d) :
    Generically fun q : (Matrix d hid ℝ × Matrix d hid ℝ) × Matrix hid d ℝ =>
      ∀ j, q.1.2 k₀ j ≠ 0 :=
  Generically.all fun j =>
    ⟨_, (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ k₀ j ∘ₗ LinearMap.snd ℝ _ _
      ∘ₗ LinearMap.fst ℝ (Matrix d hid ℝ × Matrix d hid ℝ) (Matrix hid d ℝ))).analyticOnNhd _,
      ⟨((0, Matrix.of fun _ _ => 1), 0), one_ne_zero⟩, fun _ h => h⟩

/-- **The symmetries near the identity:** at almost all weights `q` of a layer in the scope they
form a family `Φ` with `κ.sym` parameters, which passes through `q` and has an injective derivative
there. -/
theorem generically_exists_chart (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) (t : T)
    (h : κ.Scope d t) : Generically fun q : (κ.spec d).Wt =>
      ∃ (Φ : (Fin κ.sym → ℝ) → (κ.spec d).Wt) (Φ' : (Fin κ.sym → ℝ) →L[ℝ] (κ.spec d).Wt),
        HasStrictFDerivAt Φ Φ' 0 ∧ Φ 0 = q ∧ Function.Injective Φ' ∧ ∀ m, κ.Inside q (Φ m) := by
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨k₀⟩ := hd0
  cases κ with
  | attention sees H dh K b Rot =>
    exact (generic_attention_ins h.1).mono fun q hq =>
      exists_chart_attention_ins sees K b Rot q hq.1 hq.2 rfl
  | tanh hid => exact Generically.of_forall fun q => exists_chart_zero_ins q
  | gelu hid => exact Generically.of_forall fun q => exists_chart_zero_ins q
  | swiglu hid =>
    exact (generic_gated_ins hid k₀).mono fun q hq => exists_chart_gated_ins q k₀ hq
  | geglu hid =>
    exact (generic_gated_ins hid k₀).mono fun q hq => exists_chart_gated_ins q k₀ hq
  | mla sees H dh dc dq dR K Rot ν ν' =>
    obtain ⟨h2, h3, -, -, h6, h7, -⟩ := h
    -- at generic weights five kinds of matrices have independent columns
    have g1 : Generically fun q : MlaWt d H dh dc dq dR => q.1.DKV.rank = Fintype.card dc :=
      generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) (by omega) (fun q => q.1.DKV)
        (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((M, 0, 0, 0, 0, 0, 0), 0), rfl⟩
    have g2 : Generically fun q : MlaWt d H dh dc dq dR => q.1.DQ.rank = Fintype.card dq :=
      generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) h6 (fun q => q.1.DQ)
        (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, M, 0, 0, 0, 0, 0), 0), rfl⟩
    have g3 : Generically fun q : MlaWt d H dh dc dq dR => q.1.KR.rank = Fintype.card dR :=
      generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) (by omega) (fun q => q.1.KR)
        (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, 0, M, 0, 0, 0, 0), 0), rfl⟩
    have g4 : ∀ i, Generically fun q : MlaWt d H dh dc dq dR =>
        (q.1.UQ i).rank = Fintype.card dh := fun i =>
      generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) h3 (fun q => q.1.UQ i)
        (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, 0, 0, fun _ => M, 0, 0, 0), 0), rfl⟩
    have g5 : ∀ i, Generically fun q : MlaWt d H dh dc dq dR =>
        (q.1.UV i).rank = Fintype.card dh := fun i =>
      generically_rank_linear_mlf (E := MlaWt d H dh dc dq dR) h2 (fun q => q.1.UV i)
        (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, 0, 0, 0, 0, fun _ => M, 0), 0), rfl⟩
    refine (g1.and (g2.and (g3.and ((Generically.all g4).and (Generically.all g5))))).mono ?_
    rintro q ⟨e1, e2, e3, e4, e5⟩
    exact exists_chart_mla_ins sees K Rot ν ν' e1 e2 e3 e4 e5 (finrank_mlaLie ν ν' Rot)
  | mlaDirect sees H dh dc dR K Rot ν =>
    obtain ⟨h2, -, h7, -⟩ := h
    -- at generic weights four kinds of matrices have independent columns
    have g1 : Generically fun q : DirectWt d H dh dc dR => q.1.DKV.rank = Fintype.card dc :=
      generically_rank_linear_mlf (E := DirectWt d H dh dc dR) (by omega) (fun q => q.1.DKV)
        (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((M, 0, 0, 0, 0, 0), 0), rfl⟩
    have g2 : Generically fun q : DirectWt d H dh dc dR => q.1.KR.rank = Fintype.card dR :=
      generically_rank_linear_mlf (E := DirectWt d H dh dc dR) (by omega) (fun q => q.1.KR)
        (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, M, 0, 0, 0, 0), 0), rfl⟩
    have g3 : ∀ i, Generically fun q : DirectWt d H dh dc dR =>
        (q.1.Q i).rank = Fintype.card dh := fun i =>
      generically_rank_linear_mlf (E := DirectWt d H dh dc dR) (by omega) (fun q => q.1.Q i)
        (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, 0, fun _ => M, 0, 0, 0), 0), rfl⟩
    have g4 : ∀ i, Generically fun q : DirectWt d H dh dc dR =>
        (q.1.UV i).rank = Fintype.card dh := fun i =>
      generically_rank_linear_mlf (E := DirectWt d H dh dc dR) h2 (fun q => q.1.UV i)
        (fun _ _ => rfl) (fun _ _ => rfl) fun M => ⟨((0, 0, 0, 0, fun _ => M, 0), 0), rfl⟩
    refine (g1.and (g2.and ((Generically.all g3).and (Generically.all g4)))).mono ?_
    rintro q ⟨e1, e2, e3, e4⟩
    exact exists_chart_direct_ins sees K Rot ν e1 e2 e3 e4 (finrank_directLie ν Rot)

/-- **The weights with the reads multiplied by `a` and the write multiplied by `b`** (`a ≠ 0`): the
change of basis with the matrix `a⁻¹ I` multiplies the reads by `a`. -/
noncomputable def rescale (a b : ℝ) (κ : LayerKind T) (q : (κ.spec d).Wt) : (κ.spec d).Wt :=
  ((κ.changeBasis (a⁻¹ • (1 : Matrix d d ℝ)) q).1, b • q.2)

/-- The layer then maps `v` to `b 𝓛(a v)`. -/
theorem out_rescale {a : ℝ} (ha : a ≠ 0) (b : ℝ) (κ : LayerKind T) (q : (κ.spec d).Wt)
    (v : Matrix T d ℝ) :
    (κ.spec d).out (κ.rescale a b q) v = b • (κ.spec d).out q (a • v) := by
  have hG : IsUnit (a⁻¹ • (1 : Matrix d d ℝ)).det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact (IsUnit.mk0 _ (inv_ne_zero ha)).pow _
  -- the write of the changed basis is `a⁻¹ W`
  have hW : (κ.changeBasis (a⁻¹ • (1 : Matrix d d ℝ)) q).2 = a⁻¹ • q.2 := by
    have e : q.2 * (a⁻¹ • (1 : Matrix d d ℝ)) = a⁻¹ • q.2 := by
      rw [Matrix.mul_smul, Matrix.mul_one]
    cases κ <;> exact e
  -- equation (2) at the input `a v`, with `(a v) (a⁻¹ I) = v`
  have h := κ.out_changeBasis hG q (a • v)
  rw [Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ ha, one_smul, Matrix.mul_smul,
    Matrix.mul_one] at h
  have h1 : (κ.spec d).f (κ.changeBasis (a⁻¹ • (1 : Matrix d d ℝ)) q).1 v * (a⁻¹ • q.2)
      = a⁻¹ • (κ.spec d).out q (a • v) := by
    rw [← hW]; exact h
  rw [Matrix.mul_smul] at h1
  show (κ.spec d).f (κ.changeBasis (a⁻¹ • (1 : Matrix d d ℝ)) q).1 v * (b • q.2) = _
  rw [Matrix.mul_smul, smul_right_injective _ (inv_ne_zero ha) h1]

end LayerKind

end HyperLatent
