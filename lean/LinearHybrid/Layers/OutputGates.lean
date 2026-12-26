import LinearHybrid.Layers.GateNumbers

/-!
# Layers with output gates can be isolated

Paper, proof of Lemma 7, "The output gates", for the layers with `f_t = g_t ⊙ p_t`: Gated DeltaNet,
Kimi Delta Attention, Mamba-3 and softmax attention with an output gate. The numbers of the output
gates are free (Lemma 6). So the gates and the numbers `p` separate: the arguments of the gates do
not move, and `ṗ_j = ϑ_j p_j`, equation (8).

* `gated_hasSymmetries`: the symmetries of the core and of the gates are symmetries of the layer.
* `gated_isolated`: **a layer with output gates can be isolated,** if its core and its gates have no
  other symmetries.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d]

/-! ### The columns of the output gates -/

namespace Gate

variable (G : Gate J)

variable {G} in
/-- The columns of the output gates are analytic in the weights. -/
theorem analyticOnNhd_col (hG : AnalyticOnNhd ℝ G.up Set.univ) :
    AnalyticOnNhd ℝ (G.col : G.Wt d → Matrix d J ℝ) Set.univ := fun φ _ =>
  analyticAt_matrix_mul analyticAt_fst ((hG φ.2 (Set.mem_univ _)).comp_of_eq analyticAt_snd rfl)

/-- The motion of the columns of the output gates. -/
noncomputable def dotCol (φ : G.Wt d) : G.Wt d →ₗ[ℝ] Matrix d J ℝ := (fderiv ℝ G.col φ).toLinearMap

omit [Fintype J] [Fintype d] in
theorem mem_still {φ η : G.Wt d} : η ∈ G.still φ ↔ G.dotCol φ η = 0 := Iff.rfl

/-- The weights with the matrix that acts on the input multiplied by `lam`. -/
def grow (lam : ℝ) (φ : G.Wt d) : G.Wt d := (lam • φ.1, φ.2)

/-- The directions at the weights `G.grow lam φ`. -/
noncomputable def growDir (lam : ℝ) : G.Wt d →ₗ[ℝ] G.Wt d :=
  LinearMap.prodMap LinearMap.id (lam⁻¹ • LinearMap.id)

omit [Fintype J] [Fintype d] in
theorem growDir_surjective {lam : ℝ} (hlam : lam ≠ 0) :
    Function.Surjective (G.growDir lam : G.Wt d →ₗ[ℝ] G.Wt d) := fun φ =>
  ⟨(φ.1, lam • φ.2), Prod.ext rfl (by
    show lam⁻¹ • lam • φ.2 = φ.2
    rw [smul_smul, inv_mul_cancel₀ hlam, one_smul])⟩

omit [Fintype J] [Fintype d] in
theorem col_grow (lam : ℝ) (φ : G.Wt d) : G.col (G.grow lam φ) = lam • G.col φ :=
  Matrix.smul_mul _ _ _

variable {G}

/-- The motion of the columns is a derivative along a line of weights. -/
theorem hasDerivAt_col (hG : AnalyticOnNhd ℝ G.up Set.univ) (φ η : G.Wt d) (i : d) (j : J) :
    HasDerivAt (fun r : ℝ => G.col (φ + r • η) i j) (G.dotCol φ η i j) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => φ + r • η) η 0 := by
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add φ
    rwa [one_smul] at h2
  have h3 := (analyticOnNhd_col hG φ
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
      (by rw [zero_smul, add_zero])
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 i) j

/-- The same at the weights that have grown: the motion does not grow. -/
theorem hasDerivAt_col_grow (hG : AnalyticOnNhd ℝ G.up Set.univ) {lam : ℝ} (hlam : lam ≠ 0)
    (φ η : G.Wt d) (i : d) (j : J) :
    HasDerivAt (fun r : ℝ => G.col (G.grow lam φ + r • G.growDir lam η) i j) (G.dotCol φ η i j)
      0 := by
  have h1 : ∀ r : ℝ, G.grow lam φ + r • G.growDir lam η = G.grow lam (φ + (lam⁻¹ * r) • η) := by
    intro r
    refine Prod.ext ?_ ?_
    · show lam • φ.1 + r • η.1 = lam • (φ.1 + (lam⁻¹ * r) • η.1)
      rw [smul_add, smul_smul, mul_inv_cancel_left₀ hlam]
    · show φ.2 + r • lam⁻¹ • η.2 = φ.2 + (lam⁻¹ * r) • η.2
      rw [smul_smul, mul_comm]
  have h2 : HasDerivAt (fun r : ℝ => lam⁻¹ * r) lam⁻¹ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul lam⁻¹
  have h3 := ((hasDerivAt_col hG φ η i j).comp_of_eq (0 : ℝ) h2 (mul_zero _).symm).const_mul lam
  have h4 : lam * (G.dotCol φ η i j * lam⁻¹) = G.dotCol φ η i j := by
    rw [mul_comm (G.dotCol φ η i j), mul_inv_cancel_left₀ hlam]
  rw [h4] at h3
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  show G.col (G.grow lam φ + r • G.growDir lam η) i j = lam * G.col (φ + (lam⁻¹ * r) • η) i j
  rw [h1, col_grow]
  rfl

omit [Fintype T] [Fintype J] in
/-- The arguments of the output gates move with the columns. -/
theorem hasDerivAt_arg (v : Matrix T d ℝ) {c : ℝ → Matrix d J ℝ} {c' : Matrix d J ℝ} {j : J}
    (hc : ∀ i, HasDerivAt (fun r => c r i j) (c' i j) 0) (t : T) :
    HasDerivAt (fun r => (v * c r) t j) ((v * c') t j) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun l _ => (hc l).const_mul (v t l)

end Gate

/-! ### Motions of layers -/

/-- The motion of the output of an analytic layer is a derivative along a line of weights. -/
theorem hasDerivAt_out {s : LayerSpec T d}
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ)
    (q η : s.Wt) (v : Matrix T d ℝ) (t : T) (i : d) :
    HasDerivAt (fun r : ℝ => s.out (q + r • η) v t i) (fderiv ℝ (fun q' => s.out q' v) q η t i)
      0 := by
  have h0 : DifferentiableAt ℝ (fun q' => s.out q' v) q :=
    ((hs (q, v) (Set.mem_univ _)).comp_of_eq (f := fun q' : s.Wt => (q', v))
      (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
  have h1 : HasDerivAt (fun r : ℝ => q + r • η) η 0 := by
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add q
    rwa [one_smul] at h2
  have h3 := h0.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by rw [zero_smul, add_zero])
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 t) i

/-- When the weights and the input of an analytic layer move together, the output moves by the sum
of the two motions. -/
theorem hasDerivAt_out_both {s : LayerSpec T d}
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ)
    (q η : s.Wt) (v w : Matrix T d ℝ) (t : T) (i : d) :
    HasDerivAt (fun r : ℝ => s.out (q + r • η) (v + r • w) t i)
      ((fderiv ℝ (fun q' => s.out q' v) q η + fderiv ℝ (s.out q) v w) t i) 0 := by
  have h0 := (hs (q, v) (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h1 : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (x y : P),
      HasDerivAt (fun r : ℝ => x + r • y) y 0 := by
    intro P _ _ x y
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
    rwa [one_smul] at h2
  have h3 := h0.comp_hasDerivAt_of_eq (0 : ℝ) ((h1 q η).prodMk (h1 v w))
    (by rw [zero_smul, add_zero, zero_smul, add_zero])
  have e1 : fderiv ℝ (fun q' => s.out q' v) q η
      = fderiv ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) (q, v) (η, 0) :=
    DFunLike.congr_fun (h0.comp (f := fun q' : s.Wt => (q', v)) q
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q v)).fderiv η
  have e2 : fderiv ℝ (s.out q) v w
      = fderiv ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) (q, v) (0, w) :=
    DFunLike.congr_fun (h0.comp (f := fun v' : Matrix T d ℝ => (q, v')) v
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q v)).fderiv w
  rw [e1, e2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 t) i

/-- The motion of columns that undoes a change of basis `Y`. -/
def undo {C : Type*} (M : Matrix d C ℝ) : Matrix d d ℝ →ₗ[ℝ] Matrix d C ℝ where
  toFun Y := -(Y * M)
  map_add' Y Y' := by rw [Matrix.add_mul, neg_add]
  map_smul' c Y := by rw [Matrix.smul_mul, ← smul_neg, RingHom.id_apply]

/-- The motion `ω Y` of the rows of `W_O` under a change of basis. -/
def follow {w : Type*} (ω : Matrix w d ℝ) : Matrix d d ℝ →ₗ[ℝ] Matrix w d ℝ where
  toFun Y := ω * Y
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

omit [Fintype T] in
/-- **A change of basis that is undone:** when the input moves by `v Y` and the columns by `-Y M`,
the products `v M` do not move. -/
theorem hasDerivAt_moved {C : Type*} (v : Matrix T d ℝ) (M : Matrix d C ℝ) (Y : Matrix d d ℝ)
    (t : T) (j : C) :
    HasDerivAt (fun r : ℝ => ((v + r • (v * Y)) * (M + r • -(Y * M))) t j) 0 0 := by
  have h1 : ∀ r : ℝ, ((v + r • (v * Y)) * (M + r • -(Y * M))) t j
      = (v * M) t j - r ^ 2 * (v * Y * Y * M) t j := by
    intro r
    have h2 : (v + r • (v * Y)) * (M + r • -(Y * M)) = v * M - r ^ 2 • (v * Y * Y * M) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg,
        smul_neg, ← Matrix.mul_assoc, pow_two]
      module
    rw [h2]
    rfl
  have h3 := (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const ((v * Y * Y * M) t j)).const_sub
    ((v * M) t j)
  simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero, zero_mul, neg_zero] at h3
  exact h3.congr_of_eventuallyEq (Eventually.of_forall h1)

/-- The numbers of a core do not move along a change of basis that is undone. -/
theorem Core.Analytic.hasDerivAt_moved {K : Core T J} (hK : K.Analytic) (θ : K.Wt d)
    (v : Matrix T d ℝ) (Y : Matrix d d ℝ) (t : T) (j : J) :
    HasDerivAt (fun r : ℝ => K.val (θ + r • ((-(Y * θ.1), 0) : K.Wt d)) (v + r • (v * Y)) t j)
      0 0 := by
  have h1 : HasDerivAt (fun r : ℝ => (((v + r • (v * Y)) * (θ.1 + r • -(Y * θ.1)),
      θ.2 + r • (0 : K.E)) : Matrix T K.C ℝ × K.E)) 0 0 := by
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun s => hasDerivAt_pi.2 fun l =>
      LinearHybrid.hasDerivAt_moved v θ.1 Y s l) ?_
    simp only [smul_zero, add_zero]
    exact hasDerivAt_const _ _
  have h2 := (hK _ (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  rw [map_zero] at h2
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 t) j

omit [Fintype T] [Fintype J] in
/-- The arguments of the output gates do not move along a change of basis that is undone. -/
theorem Gate.hasDerivAt_moved {G : Gate J} (φ : G.Wt d) (v : Matrix T d ℝ) (Y : Matrix d d ℝ)
    (t : T) (j : J) : HasDerivAt (fun r : ℝ => ((v + r • (v * Y))
      * G.col (φ + r • ((-(Y * φ.1), 0) : G.Wt d))) t j) 0 0 := by
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
    (LinearHybrid.hasDerivAt_moved v φ.1 Y t l).mul_const (G.up φ.2 l j)
  simp only [zero_mul, Finset.sum_const_zero] at h1
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  have h2 : G.col (φ + r • ((-(Y * φ.1), 0) : G.Wt d)) = (φ.1 + r • -(Y * φ.1)) * G.up φ.2 := by
    show (φ.1 + r • -(Y * φ.1)) * G.up (φ.2 + r • 0) = _
    rw [smul_zero, add_zero]
  show ((v + r • (v * Y)) * G.col (φ + r • ((-(Y * φ.1), 0) : G.Wt d))) t j = _
  rw [h2, ← Matrix.mul_assoc, Matrix.mul_apply]

/-- **The motion of a sum of gated numbers** `∑_j a(z_j) p_j ω_j`. -/
theorem hasDerivAt_gatedSum (a : Act) {z p ω : ℝ → J → ℝ} {z' p' ω' : J → ℝ}
    (hz : ∀ j, HasDerivAt (fun r => z r j) (z' j) 0)
    (hp : ∀ j, HasDerivAt (fun r => p r j) (p' j) 0)
    (hω : ∀ j, HasDerivAt (fun r => ω r j) (ω' j) 0) :
    HasDerivAt (fun r => ∑ j, a.fn (z r j) * p r j * ω r j)
      (∑ j, (a.slope 1 (z 0 j) (Real.sigmoid (z 0 j)) * (z' j * p 0 j * ω 0 j)
        + a.fn (z 0 j) * (p' j * ω 0 j + p 0 j * ω' j))) 0 := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h1 := (((a.hasDerivAt (z 0 j)).comp (0 : ℝ) (hz j)).fun_mul (hp j)).fun_mul (hω j)
  refine h1.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

variable {K : Core T J} {G : Gate J} {a : Act}

/-- A layer with output gates is analytic in its weights and its input. -/
theorem gated_analytic (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ) :
    AnalyticOnNhd ℝ (fun x : (gated (d := d) K G a).Wt × Matrix T d ℝ =>
      (gated K G a).out x.1 x.2) Set.univ := by
  suffices h : AnalyticOnNhd ℝ (fun x : ((K.Wt d × G.Wt d) × Matrix J d ℝ) × Matrix T d ℝ =>
      (Matrix.of fun t i => ∑ j, a.fn ((x.2 * G.col x.1.1.2) t j) * K.val x.1.1.1 x.2 t j
        * x.1.2 j i : Matrix T d ℝ)) Set.univ from h
  intro x _
  have h1 : AnalyticAt ℝ (fun x : ((K.Wt d × G.Wt d) × Matrix J d ℝ) × Matrix T d ℝ => x.1.1.1) x :=
    analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)
  have h2 : AnalyticAt ℝ (fun x : ((K.Wt d × G.Wt d) × Matrix J d ℝ) × Matrix T d ℝ => x.1.1.2) x :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have h3 : AnalyticAt ℝ (fun x : ((K.Wt d × G.Wt d) × Matrix J d ℝ) × Matrix T d ℝ => x.1.2) x :=
    analyticAt_snd.comp analyticAt_fst
  refine analyticAt_matrix fun t i => Finset.analyticAt_fun_sum _ fun j _ => ?_
  refine ((analyticAt_act a (analyticAt_mul_apply (fun l => analyticAt_entry analyticAt_snd t l)
    fun l => analyticAt_entry ((Gate.analyticOnNhd_col hG _ (Set.mem_univ _)).comp_of_eq h2 rfl)
      l j)).fun_mul (analyticAt_entry ?_ t j)).fun_mul (analyticAt_entry h3 j i)
  exact (hK.val (x.1.1.1, x.2) (Set.mem_univ _)).comp_of_eq
    (f := fun x : ((K.Wt d × G.Wt d) × Matrix J d ℝ) × Matrix T d ℝ => (x.1.1.1, x.2))
      (h1.prod analyticAt_snd) rfl

/-- **The motion of a layer with output gates** at an input `v`, if the motions of the columns of
the gates are `c'`. -/
theorem fderiv_gated (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ) (θ θ' : K.Wt d)
    {φ φ' : G.Wt d} {c' : Matrix d J ℝ}
    (hc : ∀ i j, HasDerivAt (fun r : ℝ => G.col (φ + r • φ') i j) (c' i j) 0)
    (ω ω' : Matrix J d ℝ) (v : Matrix T d ℝ) (t : T) (i : d) :
    fderiv ℝ (fun q' : (gated (d := d) K G a).Wt => (gated K G a).out q' v) ((θ, φ), ω)
        ((θ', φ'), ω') t i
      = ∑ j, (a.slope 1 ((v * G.col φ) t j) (Real.sigmoid ((v * G.col φ) t j))
          * ((v * c') t j * K.val θ v t j * ω j i)
        + a.fn ((v * G.col φ) t j) * (K.dot θ v θ' t j * ω j i + K.val θ v t j * ω' j i)) := by
  have h1 := hasDerivAt_out (gated_analytic (a := a) hK hG) ((θ, φ), ω) ((θ', φ'), ω') v t i
  have h2 := hasDerivAt_gatedSum a
    (z := fun r j => (v * G.col (φ + r • φ')) t j) (p := fun r j => K.val (θ + r • θ') v t j)
    (ω := fun r j => ω j i + r * ω' j i) (z' := fun j => (v * c') t j)
    (p' := fun j => K.dot θ v θ' t j) (ω' := fun j => ω' j i)
    (fun j => Gate.hasDerivAt_arg v (fun i => hc i j) t) (fun j => hK.hasDerivAt_line θ θ' v t j)
    (fun j => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ω' j i)).const_add (ω j i))
  simp only [zero_smul, add_zero, zero_mul] at h2
  exact h1.unique h2

/-! ### The symmetries of the layer -/

omit [Fintype T] in
/-- At generic weights no entry in a column of a matrix vanishes. -/
theorem generically_ne_zero (i : d) : Generically fun ω : Matrix J d ℝ => ∀ j, ω j i ≠ 0 :=
  Generically.all fun j => ⟨fun ω => ω j i,
    fun _ _ => analyticAt_entry analyticAt_id j i, ⟨fun _ _ => 1, one_ne_zero⟩, fun _ h => h⟩

/-- **The symmetries of a layer with output gates:** those of the core, with the rows of `W_O`
moving against the numbers `p`, and those of the gates. -/
theorem gated_hasSymmetries [Nonempty d] {s₁ s₂ : ℕ} (hK : K.Symmetric d s₁)
    (hG : G.Symmetric d s₂) : (gated (d := d) K G a).HasSymmetries (s₁ + s₂) := by
  have hKa := hK.analytic
  have hGa := hG.analytic
  obtain ⟨i₀⟩ := ‹Nonempty d›
  refine ⟨gated_analytic hKa hGa, ?_, fun q => ?_⟩
  · -- at generic weights
    have h1 : Generically fun q : ((K.Wt d × G.Wt d) × Matrix J d ℝ) =>
        (s₁ ≤ Module.finrank ℝ (K.constPairs q.1.1) ∧ s₂ ≤ Module.finrank ℝ (G.still q.1.2)) ∧
          ∀ j, q.2 j i₀ ≠ 0 :=
      ((hK.generic.comp_linearMap ((ContinuousLinearMap.fst ℝ (K.Wt d) (G.Wt d)).comp
        (ContinuousLinearMap.fst ℝ (K.Wt d × G.Wt d) (Matrix J d ℝ)))
          fun x => ⟨((x, 0), 0), rfl⟩).and
      (hG.generic.comp_linearMap ((ContinuousLinearMap.snd ℝ (K.Wt d) (G.Wt d)).comp
        (ContinuousLinearMap.fst ℝ (K.Wt d × G.Wt d) (Matrix J d ℝ)))
          fun x => ⟨((0, x), 0), rfl⟩)).and
      ((generically_ne_zero i₀).comp_linearMap
        (ContinuousLinearMap.snd ℝ (K.Wt d × G.Wt d) (Matrix J d ℝ)) fun x => ⟨(0, x), rfl⟩)
    have h2 : Generically fun q : ((K.Wt d × G.Wt d) × Matrix J d ℝ) =>
        ∃ V : Submodule ℝ ((K.Wt d × G.Wt d) × Matrix J d ℝ), s₁ + s₂ ≤ Module.finrank ℝ V ∧
          ∀ η ∈ V, ∀ v, fderiv ℝ (fun q' : (gated (d := d) K G a).Wt =>
            (gated K G a).out q' v) q η = 0 := by
      refine h1.mono fun q hq => ?_
      obtain ⟨⟨hs₁, hs₂⟩, hω⟩ := hq
      -- the directions of the symmetries
      let L : (K.constPairs q.1.1 × G.still q.1.2) →ₗ[ℝ] ((K.Wt d × G.Wt d) × Matrix J d ℝ) :=
        { toFun := fun x => (((x.1 : K.Wt d × (J → ℝ)).1, x.2),
            Matrix.of fun j i => -((x.1 : K.Wt d × (J → ℝ)).2 j * q.2 j i))
          map_add' := fun x y => Prod.ext rfl (funext fun j => funext fun i => by
            show -(((x.1 : K.Wt d × (J → ℝ)).2 j + (y.1 : K.Wt d × (J → ℝ)).2 j) * q.2 j i) = _ + _
            rw [add_mul, neg_add]
            rfl)
          map_smul' := fun c x => Prod.ext rfl (funext fun j => funext fun i => by
            show -((c * (x.1 : K.Wt d × (J → ℝ)).2 j) * q.2 j i) = c * -(_ * _)
            rw [mul_assoc, mul_neg]) }
      have hL : Function.Injective L := by
        intro x y h
        have e1 := congrArg (fun z => z.1.1) h
        have e2 := congrArg (fun z => z.1.2) h
        have e3 : (x.1 : K.Wt d × (J → ℝ)).2 = (y.1 : K.Wt d × (J → ℝ)).2 := by
          funext j
          have e4 := congrFun (congrFun (congrArg (fun z => z.2) h) j) i₀
          exact mul_right_cancel₀ (hω j) (neg_injective e4)
        exact Prod.ext (Subtype.ext (Prod.ext e1 e3)) (Subtype.ext e2)
      refine ⟨LinearMap.range L, ?_, ?_⟩
      · rw [LinearMap.finrank_range_of_inj hL, Module.finrank_prod]
        exact add_le_add hs₁ hs₂
      · rintro _ ⟨x, rfl⟩ v
        refine funext fun t => funext fun i => ?_
        have hp := (x.1).2 v t
        have hc := G.mem_still.1 (x.2).2
        refine (fderiv_gated (a := a) hKa hGa q.1.1 (x.1 : K.Wt d × (J → ℝ)).1
          (Gate.hasDerivAt_col hGa q.1.2 (x.2 : G.Wt d)) q.2 (L x).2 v t i).trans ?_
        refine Finset.sum_eq_zero fun j _ => ?_
        have hx : (L x).2 j i = -((x.1 : K.Wt d × (J → ℝ)).2 j * q.2 j i) := rfl
        rw [hc, hp j, hx, Matrix.mul_zero, Matrix.zero_apply]
        ring
    exact h2
  · -- a change of basis is undone by the columns and by `W_O`
    let ρ : Matrix d d ℝ →ₗ[ℝ] ((K.Wt d × G.Wt d) × Matrix J d ℝ) :=
      (((undo q.1.1.1).prod 0).prod ((undo q.1.2.1).prod 0)).prod (follow q.2)
    refine ⟨ρ, fun Y v => funext fun t => funext fun i => ?_⟩
    have h1 := hasDerivAt_out_both (gated_analytic (a := a) hKa hGa) q (ρ Y) v (v * Y) t i
    have h2 := hasDerivAt_gatedSum a
      (z := fun r j => ((v + r • (v * Y)) * G.col (q.1.2 + r • ((-(Y * q.1.2.1), 0) : G.Wt d))) t j)
      (p := fun r j => K.val (q.1.1 + r • ((-(Y * q.1.1.1), 0) : K.Wt d)) (v + r • (v * Y)) t j)
      (ω := fun r j => q.2 j i + r * (q.2 * Y : Matrix J d ℝ) j i) (z' := fun _ => 0)
      (p' := fun _ => 0) (ω' := fun j => (q.2 * Y : Matrix J d ℝ) j i)
      (fun j => Gate.hasDerivAt_moved q.1.2 v Y t j) (fun j => hKa.hasDerivAt_moved q.1.1 v Y t j)
      (fun j => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        ((q.2 * Y : Matrix J d ℝ) j i)).const_add (q.2 j i))
    simp only [zero_smul, add_zero, zero_mul, mul_zero, zero_add] at h2
    refine (h1.unique h2).trans ?_
    show _ = (((gated K G a).f q.1 v * q.2) * Y) t i
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    rfl

/-! ### The layer can be isolated -/

/-- An analytic function of the input that vanishes at the inputs `χ(h)` of an open set of hidden
states vanishes everywhere. -/
theorem eq_zero_of_nhd {χ : Normalization} (hχ : χ.Pos) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Matrix T d ℝ → E} (hf : AnalyticOnNhd ℝ f Set.univ)
    {𝒳 : Set (Matrix T d ℝ)} (h𝒳 : IsOpen 𝒳) (hne : 𝒳.Nonempty) (h : ∀ h ∈ 𝒳, f (χ.map h) = 0)
    (v : Matrix T d ℝ) : f v = 0 := by
  obtain ⟨h₀, hh₀⟩ := hne
  refine eq_zero_of_comp_map hχ hf (fun u => ?_) v
  exact (hf.comp (Normalization.analyticOnNhd_map hχ)
    (Set.mapsTo_univ _ _)).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ h₀) (Filter.eventually_of_mem (h𝒳.mem_nhds hh₀) h) (Set.mem_univ u)

/-- The motion of the numbers of an analytic core is analytic in the input. -/
theorem Core.Analytic.dot {K : Core T J} (hK : K.Analytic) (θ θ' : K.Wt d) :
    AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => K.dot θ v θ') Set.univ := fun v _ =>
  analyticAt_fderiv_partial hK.val θ θ' v

/-- The numbers of an analytic core are analytic in the input. -/
theorem Core.Analytic.val_right {K : Core T J} (hK : K.Analytic) (θ : K.Wt d) :
    AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => K.val θ v) Set.univ := fun v _ =>
  (hK.val (θ, v) (Set.mem_univ _)).comp_of_eq (f := fun v : Matrix T d ℝ => (θ, v))
    (analyticAt_const.prod analyticAt_id) rfl

section Isolated

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **The motion of a layer with output gates beside other terms** `R(h) u`, times `a.unit μ`, as a
function of `p = (μ, h, ς)`: of `μ = 1/λ`, of the hidden state `h` and of the numbers `ς` of the
output gates. The columns of the gates are `λ` times those at the weights `φ`, and all entries of
`W_O` are `1`. -/
noncomputable def gatedMap (K : Core T J) (G : Gate J) (a : Act) (χ : Normalization) (θ : K.Wt d)
    (φ : G.Wt d) (R : Matrix T d ℝ → U →ₗ[ℝ] Matrix T d ℝ)
    (p : ℝ × Matrix T d ℝ × (T × J → ℝ)) :
    (((K.Wt d × G.Wt d) × Matrix J d ℝ) × U) →ₗ[ℝ] Matrix T d ℝ where
  toFun x := Matrix.of fun t i => ∑ j,
      (a.slope p.1 ((χ.map p.2.1 * G.col φ) t j) (p.2.2 (t, j))
          * ((χ.map p.2.1 * G.dotCol φ x.1.1.2) t j * K.val θ (χ.map p.2.1) t j)
        + a.level ((χ.map p.2.1 * G.col φ) t j) (p.2.2 (t, j))
          * (K.dot θ (χ.map p.2.1) x.1.1.1 t j + K.val θ (χ.map p.2.1) t j * x.1.2 j i))
    + a.unit p.1 * R p.2.1 x.2 t i
  map_add' x y := by
    funext t i
    simp only [Matrix.of_apply, Matrix.add_apply, Prod.fst_add, Prod.snd_add, map_add,
      Matrix.mul_add]
    rw [mul_add, add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  map_smul' c x := by
    funext t i
    simp only [Matrix.of_apply, Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul,
      Matrix.mul_smul, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

variable {K : Core T J} {G : Gate J} {a : Act} {χ : Normalization} {θ : K.Wt d} {φ : G.Wt d}
  {R : Matrix T d ℝ → U →ₗ[ℝ] Matrix T d ℝ}

omit [Fintype T] in
theorem gatedMap_apply (μ : ℝ) (h : Matrix T d ℝ) (ς : T × J → ℝ)
    (x : ((K.Wt d × G.Wt d) × Matrix J d ℝ) × U) (t : T) (i : d) :
    gatedMap K G a χ θ φ R (μ, h, ς) x t i = ∑ j,
      (a.slope μ ((χ.map h * G.col φ) t j) (ς (t, j))
          * ((χ.map h * G.dotCol φ x.1.1.2) t j * K.val θ (χ.map h) t j)
        + a.level ((χ.map h * G.col φ) t j) (ς (t, j))
          * (K.dot θ (χ.map h) x.1.1.1 t j + K.val θ (χ.map h) t j * x.1.2 j i))
      + a.unit μ * R h x.2 t i := rfl

/-- `gatedMap` is analytic. -/
theorem analyticOnNhd_gatedMap (hχ : χ.Pos) (hK : K.Analytic)
    (hR : ∀ u, AnalyticOnNhd ℝ (fun h => R h u) Set.univ)
    (x : ((K.Wt d × G.Wt d) × Matrix J d ℝ) × U) :
    AnalyticOnNhd ℝ (fun p => gatedMap K G a χ θ φ R p x) Set.univ := by
  intro p _
  have e1 : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.2.1) p :=
    analyticAt_fst.comp analyticAt_snd
  have e2 : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.2.2) p :=
    analyticAt_snd.comp analyticAt_snd
  have hv : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => χ.map p.2.1) p :=
    (Normalization.analyticOnNhd_map hχ _ (Set.mem_univ _)).comp_of_eq e1 rfl
  have hς : ∀ i, AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.2.2 i) p := fun i =>
    analyticAt_pi_iff.1 e2 i
  have hz : ∀ (c : Matrix d J ℝ) t j,
      AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => (χ.map p.2.1 * c) t j) p :=
    fun c t j => analyticAt_mul_apply (fun l => analyticAt_entry hv t l) fun _ => analyticAt_const
  have hp : ∀ t j,
      AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => K.val θ (χ.map p.2.1) t j) p :=
    fun t j => analyticAt_entry ((hK.val_right θ _ (Set.mem_univ _)).comp_of_eq hv rfl) t j
  have hp' : ∀ t j, AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) =>
      K.dot θ (χ.map p.2.1) x.1.1.1 t j) p :=
    fun t j => analyticAt_entry ((hK.dot θ x.1.1.1 _ (Set.mem_univ _)).comp_of_eq hv rfl) t j
  refine analyticAt_matrix fun t i => ?_
  refine (Finset.analyticAt_fun_sum _ fun j _ => ?_).fun_add
    ((a.analyticAt_unit analyticAt_fst).fun_mul (analyticAt_entry
      ((hR x.2 _ (Set.mem_univ _)).comp_of_eq e1 rfl) t i))
  exact ((a.analyticAt_slope analyticAt_fst (hz _ t j) (hς _)).fun_mul
      ((hz _ t j).fun_mul (hp t j))).fun_add
    ((a.analyticAt_level (hz _ t j) (hς _)).fun_mul
      ((hp' t j).fun_add ((hp t j).fun_mul analyticAt_const)))

/-- **The layer at large weights:** `gatedMap` is the motion of the layer at the weights
`G.grow λ φ` of the output gates, beside the other terms, times `a.unit (1/λ)`. -/
theorem gatedMap_eq (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ) {lam : ℝ}
    (hlam : 0 < lam) (x : ((K.Wt d × G.Wt d) × Matrix J d ℝ) × U) (h : Matrix T d ℝ) :
    gatedMap K G a χ θ φ R (lam⁻¹, h, fun i =>
        Real.sigmoid (lam * (χ.map h * G.col φ) i.1 i.2)) x
      = a.unit lam⁻¹ • (motion (gated K G a) χ ((θ, G.grow lam φ), Matrix.of fun _ _ => 1) h
          ((x.1.1.1, G.growDir lam x.1.1.2), x.1.2) + R h x.2) := by
  funext t i
  have h1 := fderiv_gated (a := a) hK hG θ x.1.1.1
    (Gate.hasDerivAt_col_grow hG hlam.ne' φ x.1.1.2) (Matrix.of fun _ _ => 1) x.1.2 (χ.map h) t i
  have hz : ∀ j, (χ.map h * G.col (G.grow lam φ)) t j = lam * (χ.map h * G.col φ) t j := by
    intro j
    rw [Gate.col_grow, Matrix.mul_smul]
    rfl
  have h2 : (motion (gated K G a) χ ((θ, G.grow lam φ), Matrix.of fun _ _ => 1) h
      ((x.1.1.1, G.growDir lam x.1.1.2), x.1.2)) t i = _ := h1
  rw [gatedMap_apply, Matrix.smul_apply, Matrix.add_apply, h2, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (a.scaled hlam ((χ.map h * G.col φ) t j) _ _).trans ?_
  rw [hz]
  simp only [Matrix.of_apply, mul_one]

/-- **With free numbers the gates and the memory separate:** the other terms vanish, the columns of
the gates do not move, and the numbers `p_j` move by multiples of themselves, equation (8). -/
theorem gatedMap_free [Nonempty T] (hχ : χ.Pos) (hK : K.Analytic)
    (hR : ∀ u, AnalyticOnNhd ℝ (fun h => R h u) Set.univ) {𝒳 : Set (Matrix T d ℝ)}
    (h𝒳 : IsOpen 𝒳) (hne : 𝒳.Nonempty) (hz : ∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * G.col φ) t j)
    (hp : ∀ h ∈ 𝒳, ∀ i : T × J, K.val θ (χ.map h) i.1 i.2 ≠ 0)
    {x : ((K.Wt d × G.Wt d) × Matrix J d ℝ) × U}
    (hx : ∀ h ∈ 𝒳, ∀ ς, gatedMap K G a χ θ φ R (1, h, ς) x = 0) :
    (∀ h, R h x.2 = 0) ∧ G.dotCol φ x.1.1.2 = 0 ∧
      ∀ v t j i, K.dot θ v x.1.1.1 t j = -(x.1.2 j i) * K.val θ v t j := by
  classical
  -- all numbers zero
  have h1 : ∀ h ∈ 𝒳, R h x.2 = 0 := by
    intro h hh
    funext t i
    have h2 := congrFun (congrFun (hx h hh fun _ => 0) t) i
    rw [gatedMap_apply, Finset.sum_eq_zero fun j _ => by
      simp only [Act.slope_zero, Act.level_zero, zero_mul, add_zero]] at h2
    rw [zero_add, Act.unit_one, one_mul] at h2
    exact h2
  -- all numbers but one zero
  have h2 : ∀ h ∈ 𝒳, ∀ t j i, (χ.map h * G.dotCol φ x.1.1.2) t j * K.val θ (χ.map h) t j = 0 ∧
      K.dot θ (χ.map h) x.1.1.1 t j + K.val θ (χ.map h) t j * x.1.2 j i = 0 := by
    intro h hh t j i
    refine a.eq_zero_of_forall (hz h hh t j).ne' fun s => ?_
    have h3 := congrFun (congrFun (hx h hh (Pi.single (t, j) s)) t) i
    rw [gatedMap_apply, Finset.sum_eq_single j] at h3
    · rw [Pi.single_eq_same, h1 h hh] at h3
      simpa using h3
    · intro l _ hl
      have h4 : (Pi.single (t, j) s : T × J → ℝ) (t, l) = 0 :=
        Pi.single_eq_of_ne (fun h => hl (congrArg Prod.snd h)) _
      rw [h4, Act.slope_zero, Act.level_zero, zero_mul, zero_mul, add_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  refine ⟨fun h => ?_, ?_, fun v t j i => ?_⟩
  · obtain ⟨h₀, hh₀⟩ := hne
    exact (hR x.2).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ h₀) (Filter.eventually_of_mem (h𝒳.mem_nhds hh₀) h1) (Set.mem_univ h)
  · -- the arguments of the gates do not move, for all inputs
    obtain ⟨t⟩ := ‹Nonempty T›
    funext l j
    have h3 : AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => (v * G.dotCol φ x.1.1.2) t j) Set.univ :=
      fun v _ => analyticAt_mul_apply (fun l => analyticAt_entry analyticAt_id t l)
        fun _ => analyticAt_const
    have h4 := eq_zero_of_nhd hχ h3 h𝒳 hne (fun h hh =>
      (mul_eq_zero.1 (h2 h hh t j l).1).resolve_right (hp h hh (t, j)))
        (Matrix.of fun s => if s = t then Pi.single l 1 else 0)
    have h5 : ((Matrix.of fun s => if s = t then Pi.single l (1 : ℝ) else 0)
        * G.dotCol φ x.1.1.2) t j = G.dotCol φ x.1.1.2 l j := by
      simp only [Matrix.mul_apply, Matrix.of_apply, ite_true, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    exact h5.symm.trans h4
  · have h3 : AnalyticOnNhd ℝ (fun v : Matrix T d ℝ =>
        K.dot θ v x.1.1.1 t j + K.val θ v t j * x.1.2 j i) Set.univ := fun v hv =>
      (analyticAt_entry (hK.dot θ x.1.1.1 v hv) t j).fun_add
        ((analyticAt_entry (hK.val_right θ v hv) t j).fun_mul analyticAt_const)
    have h4 := eq_zero_of_nhd hχ h3 h𝒳 hne (fun h hh => (h2 h hh t j i).2) v
    linear_combination h4

end Isolated

/-- **A layer with output gates can be isolated,** if neither its core nor its output gates have
other symmetries. -/
theorem gated_isolated {K : Core T J} {G : Gate J} {a : Act} [Nonempty T] [Nonempty d] {s₁ s₂ : ℕ}
    (hKa : K.Analytic) (hGa : AnalyticOnNhd ℝ G.up Set.univ) (hK : K.Rigid d s₁)
    (hG : G.Rigid d s₂) : Isolated (gated (d := d) K G a) (s₁ + s₂) := by
  classical
  intro χ hχ U _ _ _ R hR
  obtain ⟨θ, hθ, hval⟩ := hK
  obtain ⟨φ, hφ, y, hy, hyi⟩ := hG
  obtain ⟨i₀⟩ := ‹Nonempty d›
  obtain ⟨𝒳, h𝒳, h𝒳c, hne, hz, hp⟩ := exists_nhd_of_gates (T := T) hχ hy
    (f := fun (i : T × J) v => K.val θ v i.1 i.2)
    (fun i v hv => analyticAt_entry (hKa.val_right θ v hv) i.1 i.2) (fun i => hval i.1 i.2)
  -- large weights of the output gates
  obtain ⟨lam, hle, hlam⟩ := ((eventually_finrank_le_of_gates hχ hyi h𝒳 h𝒳c hne hz
    isPreconnected_univ (Set.mem_univ _) (𝒯 := gatedMap K G a χ θ φ R) fun x =>
      (analyticOnNhd_gatedMap hχ hKa hR x).mono (Set.subset_univ _)).and
        (eventually_gt_atTop 0)).exists
  refine ⟨((θ, G.grow lam φ), Matrix.of fun _ _ => 1), ?_⟩
  -- the solutions with free numbers
  have hfree : Module.finrank ℝ (⨅ p : (𝒳 ×ˢ Set.univ : Set (Matrix T d ℝ × (T × J → ℝ))),
      LinearMap.ker (gatedMap K G a χ θ φ R (1, p)) :
        Submodule ℝ (((K.Wt d × G.Wt d) × Matrix J d ℝ) × U))
          ≤ s₁ + s₂ + Module.finrank ℝ (commonKer R) := by
    set S : Submodule ℝ (((K.Wt d × G.Wt d) × Matrix J d ℝ) × U) :=
      ⨅ p : (𝒳 ×ˢ Set.univ : Set (Matrix T d ℝ × (T × J → ℝ))),
        LinearMap.ker (gatedMap K G a χ θ φ R (1, p)) with hS
    have hmem : ∀ x ∈ S, (∀ h, R h x.2 = 0) ∧ G.dotCol φ x.1.1.2 = 0 ∧
        ∀ v t j i, K.dot θ v x.1.1.1 t j = -(x.1.2 j i) * K.val θ v t j := fun x hx =>
      gatedMap_free (a := a) hχ hKa hR h𝒳 hne hz hp fun h hh ς =>
        LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx ⟨(h, ς), hh, trivial⟩)
    let g : S →ₗ[ℝ] (K.pairs θ × G.still φ) × commonKer R :=
      { toFun := fun x => ((⟨(x.1.1.1.1, fun _ j => -(x.1.1.2 j i₀)),
            fun v t j => (hmem x.1 x.2).2.2 v t j i₀⟩,
          ⟨x.1.1.1.2, G.mem_still.2 (hmem x.1 x.2).2.1⟩),
          ⟨x.1.2, mem_commonKer.2 (hmem x.1 x.2).1⟩)
        map_add' := fun x y => Prod.ext (Prod.ext (Subtype.ext (Prod.ext rfl
          (funext fun _ => funext fun j => neg_add _ _))) rfl) rfl
        map_smul' := fun c x => Prod.ext (Prod.ext (Subtype.ext (Prod.ext rfl
          (funext fun _ => funext fun j => (mul_neg _ _).symm))) rfl) rfl }
    have hg : Function.Injective g := by
      refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx => ?_)
      have e1 : x.1.1.1.1 = 0 := congrArg (fun z => z.1.1.1.1) hx
      have e2 : x.1.1.1.2 = 0 := congrArg (fun z => z.1.2.1) hx
      have e3 : x.1.2 = 0 := congrArg (fun z => z.2.1) hx
      have e4 : x.1.1.2 = 0 := by
        funext j i
        obtain ⟨t⟩ := ‹Nonempty T›
        obtain ⟨v, hv⟩ := hval t j
        have h1 := (hmem x.1 x.2).2.2 v t j i
        rw [e1, map_zero] at h1
        exact neg_eq_zero.1 ((mul_eq_zero.1 (Eq.symm h1)).resolve_right hv)
      exact Subtype.ext (Prod.ext (Prod.ext (Prod.ext e1 e2) e4) e3)
    refine (LinearMap.finrank_le_finrank_of_injective hg).trans ?_
    rw [Module.finrank_prod, Module.finrank_prod]
    exact Nat.add_le_add_right (add_le_add hθ hφ) _
  -- the solutions at the weights of the layer are images of solutions of `gatedMap`
  refine le_trans ?_ (hle.trans hfree)
  let σ : (((K.Wt d × G.Wt d) × Matrix J d ℝ) × U) →ₗ[ℝ] (((K.Wt d × G.Wt d) × Matrix J d ℝ) × U) :=
    ((LinearMap.id.prodMap (G.growDir lam)).prodMap LinearMap.id).prodMap LinearMap.id
  have key : ∀ S S' : Submodule ℝ (((K.Wt d × G.Wt d) × Matrix J d ℝ) × U), S ≤ S'.map σ →
      Module.finrank ℝ S ≤ Module.finrank ℝ S' := fun S S' h =>
    (Submodule.finrank_mono h).trans (Submodule.finrank_map_le σ _)
  refine key _ _ ?_
  rintro ⟨⟨⟨θ', φ'⟩, ω'⟩, u⟩ hx
  obtain ⟨φ₁, rfl⟩ := G.growDir_surjective hlam.ne' φ'
  refine ⟨(((θ', φ₁), ω'), u), (Submodule.mem_iInf _).2 fun h => LinearMap.mem_ker.2 ?_, rfl⟩
  rw [gatedMap_eq hKa hGa hlam]
  have h1 := (mem_commonKer (U := (gated (d := d) K G a).Wt × U)).1 hx (h : Matrix T d ℝ)
  exact (congrArg (fun y => a.unit lam⁻¹ • y) h1).trans (smul_zero _)

end LinearHybrid
