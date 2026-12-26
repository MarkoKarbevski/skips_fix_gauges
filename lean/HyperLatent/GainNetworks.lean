import HyperLatent.Main
import HyperLatent.Latent.Gains
import HyperLatent.General.Submersion

/-!
# The gains of the latents are redundant

Paper, Appendix B.1: "If the RMSNorms of the latents have trainable gains, these `d_c + d_c'`
numbers can be moved into the matrices that read the latents. They are then redundant as well, and
we count them as layer symmetries." Section 5: "For MLA we count the gains of the RMSNorms on the
latents".

* `LayerKind.gainSpec`: the layer with trainable gains, one for every coordinate of every latent of
  an MLA layer; the other kinds of layers have none. `LayerKind.gains` is their number.
* `LayerKind.out_gainSpec`: the layer is the one without gains at the weights
  `LayerKind.moveGains`.
* `ae_funDimOf_residual_gains`, `ae_funDimOf_static_gains`, `ae_funDimOf_mhc_gains`: Theorems 2, 4
  and 5 for networks whose MLA layers have gains: the gains count as layer symmetries.

The proofs: moving the gains is a submersion at generic points (`submersive_moveGains_gn`), because
gains without a zero can be divided out again. So the functional dimension stays that of the network
without gains (`ae_funDimOf_net_gn`, from `HyperLatent/General/Submersion.lean`), while the number
of parameters grows by the number of the gains.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut] {n L : ℕ}

namespace LayerKind

/-- **The gains of a layer:** the pairs `(g, g')` of the gains of both latents of an MLA layer, or
the gains `g` of its one latent without query compression; the other kinds have no gains. -/
def Gains : LayerKind T → Type
  | attention _sees _H _dh _K _b _Rot => Fin 0 → ℝ
  | tanh _hid => Fin 0 → ℝ
  | gelu _hid => Fin 0 → ℝ
  | swiglu _hid => Fin 0 → ℝ
  | geglu _hid => Fin 0 → ℝ
  | mla _sees _H _dh dc dq _dR _K _Rot _ν _ν' => (dc → ℝ) × (dq → ℝ)
  | mlaDirect _sees _H _dh dc _dR _K _Rot _ν => dc → ℝ

noncomputable instance : (κ : LayerKind T) → NormedAddCommGroup κ.Gains
  | attention _sees _H _dh _K _b _Rot => inferInstanceAs (NormedAddCommGroup (Fin 0 → ℝ))
  | tanh _hid => inferInstanceAs (NormedAddCommGroup (Fin 0 → ℝ))
  | gelu _hid => inferInstanceAs (NormedAddCommGroup (Fin 0 → ℝ))
  | swiglu _hid => inferInstanceAs (NormedAddCommGroup (Fin 0 → ℝ))
  | geglu _hid => inferInstanceAs (NormedAddCommGroup (Fin 0 → ℝ))
  | mla _sees _H _dh dc dq _dR _K _Rot _ν _ν' =>
      inferInstanceAs (NormedAddCommGroup ((dc → ℝ) × (dq → ℝ)))
  | mlaDirect _sees _H _dh dc _dR _K _Rot _ν => inferInstanceAs (NormedAddCommGroup (dc → ℝ))

noncomputable instance : (κ : LayerKind T) → NormedSpace ℝ κ.Gains
  | attention _sees _H _dh _K _b _Rot => inferInstanceAs (NormedSpace ℝ (Fin 0 → ℝ))
  | tanh _hid => inferInstanceAs (NormedSpace ℝ (Fin 0 → ℝ))
  | gelu _hid => inferInstanceAs (NormedSpace ℝ (Fin 0 → ℝ))
  | swiglu _hid => inferInstanceAs (NormedSpace ℝ (Fin 0 → ℝ))
  | geglu _hid => inferInstanceAs (NormedSpace ℝ (Fin 0 → ℝ))
  | mla _sees _H _dh dc dq _dR _K _Rot _ν _ν' =>
      inferInstanceAs (NormedSpace ℝ ((dc → ℝ) × (dq → ℝ)))
  | mlaDirect _sees _H _dh dc _dR _K _Rot _ν => inferInstanceAs (NormedSpace ℝ (dc → ℝ))

instance : (κ : LayerKind T) → FiniteDimensional ℝ κ.Gains
  | attention _sees _H _dh _K _b _Rot => inferInstanceAs (FiniteDimensional ℝ (Fin 0 → ℝ))
  | tanh _hid => inferInstanceAs (FiniteDimensional ℝ (Fin 0 → ℝ))
  | gelu _hid => inferInstanceAs (FiniteDimensional ℝ (Fin 0 → ℝ))
  | swiglu _hid => inferInstanceAs (FiniteDimensional ℝ (Fin 0 → ℝ))
  | geglu _hid => inferInstanceAs (FiniteDimensional ℝ (Fin 0 → ℝ))
  | mla _sees _H _dh dc dq _dR _K _Rot _ν _ν' =>
      inferInstanceAs (FiniteDimensional ℝ ((dc → ℝ) × (dq → ℝ)))
  | mlaDirect _sees _H _dh dc _dR _K _Rot _ν => inferInstanceAs (FiniteDimensional ℝ (dc → ℝ))

/-- **The number of the gains:** `d_c + d_c'` for an MLA layer, `d_c` without query compression. -/
def gains : LayerKind T → ℕ
  | attention _sees _H _dh _K _b _Rot => 0
  | tanh _hid => 0
  | gelu _hid => 0
  | swiglu _hid => 0
  | geglu _hid => 0
  | mla _sees _H _dh dc dq _dR _K _Rot _ν _ν' => Fintype.card dc + Fintype.card dq
  | mlaDirect _sees _H _dh dc _dR _K _Rot _ν => Fintype.card dc

omit [Fintype T] [DecidableEq T] in
theorem finrank_gains (κ : LayerKind T) : Module.finrank ℝ κ.Gains = κ.gains := by
  have h0 : Module.finrank ℝ (Fin 0 → ℝ) = 0 := Module.finrank_fin_fun ℝ
  cases κ with
  | attention sees H dh K b Rot => exact h0
  | tanh hid => exact h0
  | gelu hid => exact h0
  | swiglu hid => exact h0
  | geglu hid => exact h0
  | mla sees H dh dc dq dR K Rot ν ν' =>
    exact (Module.finrank_prod (R := ℝ) (M := dc → ℝ) (M' := dq → ℝ)).trans
      (congrArg₂ (· + ·) (Module.finrank_fintype_fun_eq_card ℝ)
        (Module.finrank_fintype_fun_eq_card ℝ))
  | mlaDirect sees H dh dc dR K Rot ν => exact Module.finrank_fintype_fun_eq_card ℝ

/-- **The layer with trainable gains:** its inner weights are those of the layer and the gains. An
MLA layer computes with the latents `ν(v W_DKV) diag(g)` and `ν'(v W_DQ) diag(g')`
(`mlaMapGain`, `directMapGain`). -/
noncomputable def gainSpec (d : Type) [Fintype d] : LayerKind T → LayerSpec T d
  | attention sees H dh K b Rot =>
      { In := ((attention sees H dh K b Rot).spec d).In × (Fin 0 → ℝ)
        w := H × dh
        f := fun p v => ((attention sees H dh K b Rot).spec d).f p.1 v }
  | tanh hid =>
      { In := Matrix d hid ℝ × (Fin 0 → ℝ)
        w := hid
        f := fun p v => ((tanh hid : LayerKind T).spec d).f p.1 v }
  | gelu hid =>
      { In := Matrix d hid ℝ × (Fin 0 → ℝ)
        w := hid
        f := fun p v => ((gelu hid : LayerKind T).spec d).f p.1 v }
  | swiglu hid =>
      { In := (Matrix d hid ℝ × Matrix d hid ℝ) × (Fin 0 → ℝ)
        w := hid
        f := fun p v => ((swiglu hid : LayerKind T).spec d).f p.1 v }
  | geglu hid =>
      { In := (Matrix d hid ℝ × Matrix d hid ℝ) × (Fin 0 → ℝ)
        w := hid
        f := fun p v => ((geglu hid : LayerKind T).spec d).f p.1 v }
  | mla sees H dh dc dq dR K _Rot ν ν' =>
      { In := MlaIn d H dh dc dq dR × ((dc → ℝ) × (dq → ℝ))
        w := H × dh
        f := fun p v => mlaMapGain sees K ν ν' p.2.1 p.2.2 p.1 v }
  | mlaDirect sees H dh dc dR K _Rot ν =>
      { In := DirectIn d H dh dc dR × (dc → ℝ)
        w := H × dh
        f := fun p v => directMapGain sees K ν p.2 p.1 v }

/-- **The weights of the layer without gains that compute the same map:** the gains are moved into
the matrices that read the latents. -/
noncomputable def moveGains :
    (κ : LayerKind T) → (κ.gainSpec d).Wt → (κ.spec d).Wt
  | attention _sees _H _dh _K _b _Rot => fun q => (q.1.1, q.2)
  | tanh _hid => fun q => (q.1.1, q.2)
  | gelu _hid => fun q => (q.1.1, q.2)
  | swiglu _hid => fun q => (q.1.1, q.2)
  | geglu _hid => fun q => (q.1.1, q.2)
  | mla _sees _H _dh _dc _dq _dR _K _Rot _ν _ν' => fun q =>
      ((MlaIn.DKV q.1.1, MlaIn.DQ q.1.1, MlaIn.KR q.1.1,
        fun i => diagonal q.1.2.2 * MlaIn.UQ q.1.1 i, fun i => diagonal q.1.2.1 * MlaIn.UK q.1.1 i,
        fun i => diagonal q.1.2.1 * MlaIn.UV q.1.1 i,
        fun i => diagonal q.1.2.2 * MlaIn.QR q.1.1 i), q.2)
  | mlaDirect _sees _H _dh _dc _dR _K _Rot _ν => fun q =>
      ((DirectIn.DKV q.1.1, DirectIn.KR q.1.1, DirectIn.Q q.1.1,
        fun i => diagonal q.1.2 * DirectIn.UK q.1.1 i,
        fun i => diagonal q.1.2 * DirectIn.UV q.1.1 i, DirectIn.QR q.1.1), q.2)

omit [DecidableEq T] [DecidableEq d] in
/-- The layer with gains is the layer without gains at these weights. -/
theorem out_gainSpec (κ : LayerKind T) (q : (κ.gainSpec d).Wt) (v : Matrix T d ℝ) :
    (κ.gainSpec d).out q v = (κ.spec d).out (κ.moveGains q) v := by
  cases κ with
  | attention sees H dh K b Rot => rfl
  | tanh hid => rfl
  | gelu hid => rfl
  | swiglu hid => rfl
  | geglu hid => rfl
  | mla sees H dh dc dq dR K Rot ν ν' =>
    exact mlaLayerGain_eq sees K ν ν' q.1.2.1 q.1.2.2 q.1.1 q.2 v
  | mlaDirect sees H dh dc dR K Rot ν => exact directLayerGain_eq sees K ν q.1.2 q.1.1 q.2 v

end LayerKind

/-! ### Submersions at generic points

The derivative of a map `M` of the parameters is onto at generic points if `M` is linear and onto,
if `M` is a product or a family of such maps, and if `M` multiplies a part of the parameters by
other parameters that are invertible at generic points. -/

section Submersive

variable {E F E' F' X G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **A submersion at generic points:** `M` is analytic, and at generic points its derivative is
onto. -/
private structure Submersive_gn (M : E → F) : Prop where
  analytic : AnalyticOnNhd ℝ M Set.univ
  onto : Generically fun q => Function.Surjective (fderiv ℝ M q)

/-- A linear map that is onto is one. -/
private theorem submersive_linear_gn (l : E →L[ℝ] F) (hl : Function.Surjective l) :
    Submersive_gn l :=
  ⟨l.analyticOnNhd _, Generically.of_forall fun q => by rw [l.fderiv]; exact hl⟩

/-- The identity is one. -/
private theorem submersive_id_gn : Submersive_gn fun q : E => q :=
  submersive_linear_gn (ContinuousLinearMap.id ℝ E) Function.surjective_id

/-- Forgetting a part of the parameters is one. -/
private theorem submersive_fst_gn : Submersive_gn fun q : E × F => q.1 :=
  submersive_linear_gn (ContinuousLinearMap.fst ℝ E F) Prod.fst_surjective

/-- The product of two of them is one. -/
private theorem Submersive_gn.prodMap {M : E → F} {M' : E' → F'} (h : Submersive_gn M)
    (h' : Submersive_gn M') : Submersive_gn (Prod.map M M') := by
  refine ⟨(h.analytic.comp analyticOnNhd_fst (Set.mapsTo_univ _ _)).prod
    (h'.analytic.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)), ?_⟩
  refine ((h.onto.comp_linearMap (ContinuousLinearMap.fst ℝ E E') Prod.fst_surjective).and
    (h'.onto.comp_linearMap (ContinuousLinearMap.snd ℝ E E') Prod.snd_surjective)).mono
      fun q hq => ?_
  -- the derivative is the product of the derivatives
  have h1 : HasFDerivAt (Prod.map M M') ((fderiv ℝ M q.1).prodMap (fderiv ℝ M' q.2)) q :=
    HasFDerivAt.prodMap q (h.analytic q.1 trivial).differentiableAt.hasFDerivAt
      (h'.analytic q.2 trivial).differentiableAt.hasFDerivAt
  rw [h1.fderiv]
  exact hq.1.prodMap hq.2

/-- A finite family of them, each on its own coordinate, is one. -/
private theorem Submersive_gn.pi {ι : Type*} [Fintype ι] {V W : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, NormedAddCommGroup (W i)]
    [∀ i, NormedSpace ℝ (W i)] {M : ∀ i, V i → W i} (h : ∀ i, Submersive_gn (M i)) :
    Submersive_gn fun (q : ∀ i, V i) i => M i (q i) := by
  classical
  have h1 : ∀ (i : ι) (q : ∀ i, V i), HasFDerivAt (fun q : ∀ i, V i => M i (q i))
      ((fderiv ℝ (M i) (q i)).comp (ContinuousLinearMap.proj i)) q := fun i q =>
    ((h i).analytic (q i) trivial).differentiableAt.hasFDerivAt.comp q
      (ContinuousLinearMap.proj (R := ℝ) (φ := V) i).hasFDerivAt
  refine ⟨AnalyticOnNhd.pi fun i => (h i).analytic.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := V) i).analyticOnNhd _) (Set.mapsTo_univ _ _), ?_⟩
  refine (Generically.all fun i => (h i).onto.comp_linearMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := V) i) (Function.surjective_eval i)).mono
      fun q hq => ?_
  -- the derivative is the family of the derivatives, and each of them is onto
  rw [(hasFDerivAt_pi.2 fun i => h1 i q).fderiv]
  intro y
  choose x hx using fun i => hq i (y i)
  exact ⟨x, funext hx⟩

/-- **Multiplication by parameters:** let the elements `g` of a monoid act on `X` by maps `φ g`,
analytic in `g` and `x` together, and let generic `g` be invertible. Then `(x, g) ↦ φ g x` is a
submersion at generic points: at an invertible `g` it has the right inverse `y ↦ (φ g⁻¹ y, g)`. -/
private theorem submersive_action_gn [Monoid G] (φ : G → X → X)
    (hφ : AnalyticOnNhd ℝ (fun p : X × G => φ p.2 p.1) Set.univ)
    (hmul : ∀ g g' x, φ g (φ g' x) = φ (g * g') x) (hone : ∀ x, φ 1 x = x)
    (hunit : Generically fun g : G => IsUnit g) :
    Submersive_gn fun p : X × G => φ p.2 p.1 := by
  refine ⟨hφ, (hunit.comp_linearMap (ContinuousLinearMap.snd ℝ X G)
    Prod.snd_surjective).mono ?_⟩
  rintro ⟨x, _⟩ ⟨u, rfl⟩
  -- the right inverse `S`, with `S (φ g x) = (x, g)`
  let S : X → X × G := fun y => (φ (↑u⁻¹ : G) y, (u : G))
  have hS : DifferentiableAt ℝ S (φ u x) := by
    have h1 : DifferentiableAt ℝ (fun y : X => (y, (↑u⁻¹ : G))) (φ u x) :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have h2 := (hφ (φ u x, (↑u⁻¹ : G)) trivial).differentiableAt.comp (φ u x) h1
    exact h2.prodMk (differentiableAt_const _)
  have hSx : S (φ u x) = (x, (u : G)) :=
    Prod.ext (by show φ (↑u⁻¹ : G) (φ u x) = x; rw [hmul, Units.inv_mul, hone]) rfl
  have hid : (fun y => φ (S y).2 (S y).1) = fun y => y := funext fun y => by
    show φ u (φ (↑u⁻¹ : G) y) = y
    rw [hmul, Units.mul_inv, hone]
  -- so the derivative has a right inverse, by the chain rule
  have h1 : HasFDerivAt (fun p : X × G => φ p.2 p.1)
      (fderiv ℝ (fun p : X × G => φ p.2 p.1) (x, (u : G))) (S (φ u x)) := by
    rw [hSx]
    exact (hφ _ trivial).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun y => φ (S y).2 (S y).1) _ (φ u x) := h1.comp (φ u x) hS.hasFDerivAt
  rw [hid] at h2
  exact fun w => ⟨fderiv ℝ S (φ u x) w, DFunLike.congr_fun (h2.unique (hasFDerivAt_id _)) w⟩

end Submersive

/-! ### Moving the gains is a submersion at generic points

Paper, Appendix B.1: "these `d_c + d_c'` numbers can be moved into the matrices that read the
latents." At fixed gains `g` without a zero, the products `diag(g) U` already take all values. -/

section MoveGains

/-- Generic gains are not zero, so they are a unit of the ring `ℝ^n`. -/
private theorem generically_isUnit_gn (n : Type) [Fintype n] :
    Generically fun g : n → ℝ => IsUnit g := by
  have h : Generically fun x : ℝ => x ≠ 0 :=
    ⟨fun x => x, analyticOnNhd_id, ⟨1, one_ne_zero⟩, fun _ hx => hx⟩
  exact (Generically.all fun a : n => h.comp_linearMap
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) a) (Function.surjective_eval a)).mono
      fun g hg => Pi.isUnit_iff.2 fun a => (hg a).isUnit

/-- The matrices `diag(g) U_i` are analytic if the numbers `g` and the matrices `U_i` are. -/
private theorem analytic_diagonal_mul_gn {E n m ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype ι] {g : E → n → ℝ} {U : E → ι → Matrix n m ℝ}
    (hg : AnalyticOnNhd ℝ g Set.univ) (hU : AnalyticOnNhd ℝ U Set.univ) :
    AnalyticOnNhd ℝ (fun x i => diagonal (g x) * U x i) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun g : n → ℝ => diagonal g) Set.univ :=
    (LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap n ℝ ℝ)).analyticOnNhd _
  exact AnalyticOnNhd.pi fun i => Skips.analyticOnNhd_matrix_mul
    (h1.comp hg (Set.mapsTo_univ _ _)) (analyticOnNhd_pi_iff.1 hU i)

/-- The factors `diag(g')` and then `diag(g)` are together the factor `diag(g g')`. -/
private theorem diagonal_mul_mul_gn {n m ι : Type} [Fintype n] [DecidableEq n] (g g' : n → ℝ)
    (U : ι → Matrix n m ℝ) :
    (fun i => diagonal g * (diagonal g' * U i)) = fun i => diagonal (g * g') * U i := by
  funext i
  rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  rfl

variable {H dh dc dq dR : Type} [Fintype H] [Fintype dh] [Fintype dc] [DecidableEq dc] [Fintype dq]
  [DecidableEq dq] [Fintype dR]

/-- **The gains `(g, g')` of both latents of an MLA layer, moved into the matrices that read the
latents.** -/
private def scaleMla_gn (g : (dc → ℝ) × (dq → ℝ)) (R : MlaIn d H dh dc dq dR) :
    MlaIn d H dh dc dq dR :=
  (R.DKV, R.DQ, R.KR, fun i => diagonal g.2 * R.UQ i, fun i => diagonal g.1 * R.UK i,
    fun i => diagonal g.1 * R.UV i, fun i => diagonal g.2 * R.QR i)

omit [DecidableEq d] in
/-- This is a submersion at generic points: gains without a zero can be divided out again. -/
private theorem submersive_scaleMla_gn : Submersive_gn
    fun p : MlaIn d H dh dc dq dR × ((dc → ℝ) × (dq → ℝ)) => scaleMla_gn p.2 p.1 := by
  refine submersive_action_gn scaleMla_gn ?_ (fun g g' R => ?_) (fun R => ?_) ?_
  · -- the entries are products of a gain and an entry of the weights
    have hR : AnalyticOnNhd ℝ (fun p : MlaIn d H dh dc dq dR × ((dc → ℝ) × (dq → ℝ)) => p.1)
        Set.univ := analyticOnNhd_fst
    have hg : AnalyticOnNhd ℝ (fun p : MlaIn d H dh dc dq dR × ((dc → ℝ) × (dq → ℝ)) => p.2)
        Set.univ := analyticOnNhd_snd
    have hg1 := analyticOnNhd_fst_mlh hg
    have hg2 := analyticOnNhd_snd_mlh hg
    have h1 := analyticOnNhd_snd_mlh hR
    have h2 := analyticOnNhd_snd_mlh h1
    have h3 := analyticOnNhd_snd_mlh h2
    have h4 := analyticOnNhd_snd_mlh h3
    have h5 := analyticOnNhd_snd_mlh h4
    exact (analyticOnNhd_fst_mlh hR).prod ((analyticOnNhd_fst_mlh h1).prod
      ((analyticOnNhd_fst_mlh h2).prod
        ((analytic_diagonal_mul_gn hg2 (analyticOnNhd_fst_mlh h3)).prod
          ((analytic_diagonal_mul_gn hg1 (analyticOnNhd_fst_mlh h4)).prod
            ((analytic_diagonal_mul_gn hg1 (analyticOnNhd_fst_mlh h5)).prod
              (analytic_diagonal_mul_gn hg2 (analyticOnNhd_snd_mlh h5)))))))
  · -- `diag(g) diag(g') = diag(g g')`
    exact Prod.ext rfl <| Prod.ext rfl <| Prod.ext rfl <| Prod.ext (diagonal_mul_mul_gn _ _ _) <|
      Prod.ext (diagonal_mul_mul_gn _ _ _) <| Prod.ext (diagonal_mul_mul_gn _ _ _)
        (diagonal_mul_mul_gn _ _ _)
  · -- `diag(1) = I`
    have h1 : diagonal (1 : dc → ℝ) = 1 := Matrix.diagonal_one
    have h2 : diagonal (1 : dq → ℝ) = 1 := Matrix.diagonal_one
    simp only [scaleMla_gn, Prod.fst_one, Prod.snd_one, h1, h2, Matrix.one_mul]
  · -- the gains of both latents are not zero at generic points
    exact (((generically_isUnit_gn dc).comp_linearMap
      (ContinuousLinearMap.fst ℝ (dc → ℝ) (dq → ℝ)) Prod.fst_surjective).and
        ((generically_isUnit_gn dq).comp_linearMap
          (ContinuousLinearMap.snd ℝ (dc → ℝ) (dq → ℝ)) Prod.snd_surjective)).mono
            fun g hg => Prod.isUnit_iff.2 hg

/-- **The gains `g` of the one latent of an MLA layer without query compression, moved into the
matrices that read it.** -/
private def scaleDirect_gn (g : dc → ℝ) (R : DirectIn d H dh dc dR) : DirectIn d H dh dc dR :=
  (R.DKV, R.KR, R.Q, fun i => diagonal g * R.UK i, fun i => diagonal g * R.UV i, R.QR)

omit [DecidableEq d] in
/-- This is a submersion at generic points as well. -/
private theorem submersive_scaleDirect_gn : Submersive_gn
    fun p : DirectIn d H dh dc dR × (dc → ℝ) => scaleDirect_gn p.2 p.1 := by
  refine submersive_action_gn scaleDirect_gn ?_ (fun g g' R => ?_) (fun R => ?_)
    (generically_isUnit_gn dc)
  · have hR : AnalyticOnNhd ℝ (fun p : DirectIn d H dh dc dR × (dc → ℝ) => p.1) Set.univ :=
      analyticOnNhd_fst
    have hg : AnalyticOnNhd ℝ (fun p : DirectIn d H dh dc dR × (dc → ℝ) => p.2) Set.univ :=
      analyticOnNhd_snd
    have h1 := analyticOnNhd_snd_mlh hR
    have h2 := analyticOnNhd_snd_mlh h1
    have h3 := analyticOnNhd_snd_mlh h2
    have h4 := analyticOnNhd_snd_mlh h3
    exact (analyticOnNhd_fst_mlh hR).prod ((analyticOnNhd_fst_mlh h1).prod
      ((analyticOnNhd_fst_mlh h2).prod
        ((analytic_diagonal_mul_gn hg (analyticOnNhd_fst_mlh h3)).prod
          ((analytic_diagonal_mul_gn hg (analyticOnNhd_fst_mlh h4)).prod
            (analyticOnNhd_snd_mlh h4)))))
  · exact Prod.ext rfl <| Prod.ext rfl <| Prod.ext rfl <| Prod.ext (diagonal_mul_mul_gn _ _ _) <|
      Prod.ext (diagonal_mul_mul_gn _ _ _) rfl
  · have h1 : diagonal (1 : dc → ℝ) = 1 := Matrix.diagonal_one
    simp only [scaleDirect_gn, h1, Matrix.one_mul]

omit [DecidableEq T] [DecidableEq d] in
/-- **Moving the gains of a layer is a submersion at generic points.** For the kinds of layers
without gains the map only forgets the point of `ℝ^0`. -/
private theorem submersive_moveGains_gn (κ : LayerKind T) :
    Submersive_gn (κ.moveGains (d := d)) := by
  cases κ with
  | attention sees H dh K b Rot => exact submersive_fst_gn.prodMap submersive_id_gn
  | tanh hid => exact submersive_fst_gn.prodMap submersive_id_gn
  | gelu hid => exact submersive_fst_gn.prodMap submersive_id_gn
  | swiglu hid => exact submersive_fst_gn.prodMap submersive_id_gn
  | geglu hid => exact submersive_fst_gn.prodMap submersive_id_gn
  | mla sees H dh dc dq dR K Rot ν ν' => exact submersive_scaleMla_gn.prodMap submersive_id_gn
  | mlaDirect sees H dh dc dR K Rot ν =>
    exact submersive_scaleDirect_gn.prodMap submersive_id_gn

end MoveGains

/-! ### Networks with gains -/

section Networks

/-- A further factor `G` of a product adds its dimension. -/
private theorem finrank_prod_gn (A G C : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] :
    Module.finrank ℝ ((A × G) × C) = Module.finrank ℝ (A × C) + Module.finrank ℝ G := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod]
  ring

omit [DecidableEq T] in
omit [DecidableEq d] in
/-- **The gains of a layer are `κ.gains` further parameters.** -/
theorem LayerKind.finrank_gainSpec (κ : LayerKind T) :
    Module.finrank ℝ (κ.gainSpec d).Wt = Module.finrank ℝ (κ.spec d).Wt + κ.gains := by
  rw [← κ.finrank_gains]
  cases κ with
  | attention sees H dh K b Rot => exact finrank_prod_gn _ _ _
  | tanh hid => exact finrank_prod_gn _ _ _
  | gelu hid => exact finrank_prod_gn _ _ _
  | swiglu hid => exact finrank_prod_gn _ _ _
  | geglu hid => exact finrank_prod_gn _ _ _
  | mla sees H dh dc dq dR K Rot ν ν' => exact finrank_prod_gn _ _ _
  | mlaDirect sees H dh dc dR K Rot ν => exact finrank_prod_gn _ _ _

/-- The weights of the layers without gains that compute the same maps. -/
private noncomputable def moveAll_gn (κ : Fin L → LayerKind T)
    (w : LayerWts fun ℓ => (κ ℓ).gainSpec d) : LayerWts fun ℓ => (κ ℓ).spec d :=
  fun ℓ => (κ ℓ).moveGains (w ℓ)

omit [DecidableEq T] [DecidableEq d] in
/-- The layers with gains are the layers without gains at these weights. -/
private theorem lyr_gainSpec_gn (κ : Fin L → LayerKind T)
    (w : LayerWts fun ℓ => (κ ℓ).gainSpec d) :
    lyr (fun ℓ => (κ ℓ).gainSpec d) w = lyr (fun ℓ => (κ ℓ).spec d) (moveAll_gn κ w) :=
  funext fun ℓ => funext fun v => (κ ℓ).out_gainSpec (w ℓ) v

omit [DecidableEq T] [DecidableEq d] in
/-- The gains of all layers are moved by a submersion at generic points. -/
private theorem submersive_moveAll_gn (κ : Fin L → LayerKind T) :
    Submersive_gn (moveAll_gn (d := d) κ) :=
  Submersive_gn.pi fun ℓ => submersive_moveGains_gn (κ ℓ)

omit [DecidableEq T] in
omit [DecidableEq d] in
/-- The gains of all layers are `∑ ℓ, (κ ℓ).gains` further parameters. -/
private theorem finrank_gainWts_gn (κ : Fin L → LayerKind T) :
    Module.finrank ℝ (LayerWts fun ℓ => (κ ℓ).gainSpec d)
      = Module.finrank ℝ (LayerWts fun ℓ => (κ ℓ).spec d) + ∑ ℓ, (κ ℓ).gains := by
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ℓ _ => LayerKind.finrank_gainSpec (κ ℓ)

variable {Mid Mid' : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid] [FiniteDimensional ℝ Mid]
  [NormedAddCommGroup Mid'] [NormedSpace ℝ Mid'] [FiniteDimensional ℝ Mid']

omit [DecidableEq d] in
/-- A network whose middle part has `k` further parameters has `k` further parameters. -/
private theorem finrank_net_gn {k : ℕ}
    (h : Module.finrank ℝ Mid' = Module.finrank ℝ Mid + k) :
    Module.finrank ℝ (NetParams d dIn dOut Mid')
      = Module.finrank ℝ (NetParams d dIn dOut Mid) + k := by
  have h1 : ∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M],
      Module.finrank ℝ (NetParams d dIn dOut M) = Module.finrank ℝ (Matrix dIn d ℝ)
        + (Module.finrank ℝ M + Module.finrank ℝ (Matrix d dOut ℝ)) := by
    intro M _ _ _
    exact (Module.finrank_prod (R := ℝ) (M := Matrix dIn d ℝ) (M' := M × Matrix d dOut ℝ)).trans
      (congrArg _ Module.finrank_prod)
  rw [h1, h1, h]
  ring

omit [DecidableEq d] [DecidableEq T] in
/-- The gains of all layers are `∑ ℓ, (κ ℓ).gains` further parameters of a residual network. -/
private theorem finrank_gainNet_gn (κ : Fin L → LayerKind T) :
    Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).gainSpec d))
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))
        + ∑ ℓ, (κ ℓ).gains :=
  finrank_net_gn (finrank_gainWts_gn κ)

omit [DecidableEq T] [DecidableEq d] in
/-- **The functional dimension of a network whose middle part enters through `m`,** a submersion at
generic points: at almost all parameters it is that of the network `F` with the middle part `m w` in
the place of `w`. -/
private theorem ae_funDimOf_net_gn {m : Mid' → Mid} (hm : Submersive_gn m)
    {F : NetParams d dIn dOut Mid → Matrix T dIn ℝ → Matrix T dOut ℝ}
    (hF : ∀ x, AnalyticOnNhd ℝ (fun θ => F θ x) Set.univ)
    {F' : NetParams d dIn dOut Mid' → Matrix T dIn ℝ → Matrix T dOut ℝ}
    (hF' : ∀ θ, F' θ = F (θ.1, m θ.2.1, θ.2.2)) {a b : ℕ}
    (h : ∀ (μ : Measure (NetParams d dIn dOut Mid)) [μ.IsAddHaarMeasure],
      ∀ᵐ θ ∂μ, Skips.funDimOf F θ + a = b)
    (μ : Measure (NetParams d dIn dOut Mid')) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf F' θ + a = b := by
  obtain rfl : F' = fun θ => F (θ.1, m θ.2.1, θ.2.2) := funext hF'
  -- the map of the parameters, which moves only the middle part
  have hM : Submersive_gn fun θ : NetParams d dIn dOut Mid' =>
      ((θ.1, m θ.2.1, θ.2.2) : NetParams d dIn dOut Mid) :=
    submersive_id_gn.prodMap (hm.prodMap submersive_id_gn)
  -- the functional dimension of `F` is the number of parameters minus one number `c`
  have hle : ∀ θ, Skips.funDimOf F θ ≤ Module.finrank ℝ (NetParams d dIn dOut Mid) := fun θ =>
    (Nat.le_add_right _ _).trans
      (funDimOf_add_finrank_flatOf F θ fun x => (hF x θ trivial).differentiableAt).le
  have h0 := h Measure.addHaar
  obtain ⟨θ₀, hθ₀⟩ := h0.exists
  have h1 := h0.mono fun θ hθ => show Skips.funDimOf F θ
      + (Module.finrank ℝ (NetParams d dIn dOut Mid) + a - b)
        = Module.finrank ℝ (NetParams d dIn dOut Mid) by
    have := hle θ
    omega
  filter_upwards [ae_funDimOf_comp Measure.addHaar μ F hF hM.analytic (hM.onto.ae μ) h1] with θ hθ
  have := hle θ₀
  omega

end Networks

/-! ### Theorems 2, 4 and 5 with gains -/

/-- **Theorem 2 for layers with gains:** the gains count as layer symmetries. -/
theorem ae_funDimOf_residual_gains (κ : Fin L → LayerKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (μ : Measure (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).gainSpec d)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (fun ℓ => (κ ℓ).gainSpec d) χ) θ
        + (χ.dim (Fintype.card d) + ∑ ℓ, ((κ ℓ).sym + (κ ℓ).gains))
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).gainSpec d)) := by
  have h := ae_funDimOf_net_gn (submersive_moveAll_gn κ)
    (F := residualFam (fun ℓ => (κ ℓ).spec d) χ)
    (analyticOnNhd_residualFam (fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic) hχ)
    (F' := residualFam (fun ℓ => (κ ℓ).gainSpec d) χ)
    (fun θ => funext fun x => congrArg (fun lay => residualEval lay χ.map θ.1 θ.2.2 x)
      (lyr_gainSpec_gn κ θ.2.1))
    (fun μ' _ => functionalDimension_residual κ χ hχ hd hIn hOut t hκ μ') μ
  -- the gains are as many further parameters as further layer symmetries
  filter_upwards [h] with θ hθ
  rw [finrank_gainNet_gn κ, Finset.sum_add_distrib]
  omega

/-- **Theorem 4 for layers with gains:** static hyper-connections add as much as without gains. -/
theorem ae_funDimOf_static_gains (κ : Fin L → LayerKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (hn : 0 < n) (hL : 0 < L)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).gainSpec d) × StaticConn n L))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (staticFam (fun ℓ => (κ ℓ).gainSpec d) χ n) θ
        + (χ.dim (Fintype.card d) + ∑ ℓ, ((κ ℓ).sym + (κ ℓ).gains))
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).gainSpec d))
        + staticRise χ n := by
  have h := ae_funDimOf_net_gn ((submersive_moveAll_gn κ).prodMap submersive_id_gn)
    (F := staticFam (fun ℓ => (κ ℓ).spec d) χ n)
    (analyticOnNhd_staticFam (fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic) hχ)
    (F' := staticFam (fun ℓ => (κ ℓ).gainSpec d) χ n)
    (fun θ => funext fun x => congrArg (fun lay => staticEval lay χ.map θ.2.1.2.1 θ.2.1.2.2.1
      θ.2.1.2.2.2 θ.1 θ.2.2 x) (lyr_gainSpec_gn κ θ.2.1.1))
    (fun μ' _ => functionalDimension_static κ χ hχ hd hIn hOut t hκ hn hL μ') μ
  filter_upwards [h] with θ hθ
  rw [finrank_gainNet_gn κ, Finset.sum_add_distrib]
  omega

/-- **Theorem 5 for layers with gains.** -/
theorem ae_funDimOf_mhc_gains (κ : Fin L → LayerKind T) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ}
    (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).gainSpec d) × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcFam (fun ℓ => (κ ℓ).gainSpec d) (.rms ε) εg n) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, ((κ ℓ).sym + (κ ℓ).gains)
          + mhcRedundant n (Fintype.card d) L)
      = Module.finrank ℝ (NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).gainSpec d) × (Fin L → GateIn n d))) := by
  have h := ae_funDimOf_net_gn ((submersive_moveAll_gn κ).prodMap submersive_id_gn)
    (F := mhcFam (fun ℓ => (κ ℓ).spec d) (.rms ε) εg n)
    (analyticOnNhd_mhcFam _ (fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic)
      (χ := .rms ε) hε hεg n)
    (F' := mhcFam (fun ℓ => (κ ℓ).gainSpec d) (.rms ε) εg n)
    (fun θ => funext fun x => congrArg (fun lay => streamEval lay (HiddenNorm.rms ε).map
      (fun ℓ h => mhcConn (εg ℓ) (θ.2.1.2 ℓ) h) θ.1 θ.2.2 x) (lyr_gainSpec_gn κ θ.2.1.1))
    (fun μ' _ => functionalDimension_mhc κ hε hεg hd hIn hOut t hκ hn hL μ') μ
  -- the weights of the layers and the connection parameters are `∑ ℓ, (κ ℓ).gains` more
  have hk : Module.finrank ℝ ((LayerWts fun ℓ => (κ ℓ).gainSpec d) × (Fin L → GateIn n d))
      = Module.finrank ℝ ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d))
        + ∑ ℓ, (κ ℓ).gains := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_gainWts_gn κ]
    ring
  filter_upwards [h] with θ hθ
  rw [finrank_net_gn hk, Finset.sum_add_distrib]
  omega

end HyperLatent
