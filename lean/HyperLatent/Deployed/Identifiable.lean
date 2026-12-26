import HyperLatent.Deployed.Consequences
import HyperLatent.Manifold.Identifiable

/-!
# mHC as deployed: local identifiability

Paper, Section 5 and Appendix E ("Local identifiability"), for the networks of Theorem 14. The named
changes of the weights are in `HyperLatent/Deployed/Named.lean`.

* `ae_identifiable_mhc_steps`, `ae_identifiable_mhcEnd`: for almost all weights `θ`, the weights
  near `θ` with the function of `θ` are exactly the images of `θ` under these changes.

The proof follows `HyperLatent/Manifold/Identifiable.lean`. The named changes near the identity form
a family with an injective derivative (`exists_family_did`), and gates at the end add one parameter,
their scale (`exists_endFamily_did`). Their number is the one that Theorem 14 subtracts, so
`exists_mem_orbit_of_fam_eq` applies.
-/

namespace HyperLatent

open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise Kronecker

variable {T d dIn dOut : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut] {n L : ℕ}

/-! ### The redundant directions of the connection parameters -/

/-- The redundant logits of a layer: all of them in the first layer, and those that the mixing map
does not see in the others. -/
private def logitRed_did (s : Option ℕ) (n : ℕ) (first : Prop) [Decidable first] :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  if first then ⊤ else unseenLogits n s

/-- **The redundant directions of the connection parameters** of the layer `ℓ`. -/
private noncomputable def layerRed_did (s : Option ℕ) (n : ℕ) (d : Type) (ℓ : Fin L) :
    Submodule ℝ (GateIn n d) :=
  (gateRed_idm n d ((ℓ : ℕ) = 0)).prod ((gateRed_idm n d ((ℓ : ℕ) = 0)).prod
    ((rowsIn_idm (Fin n × d) (logitRed_did s n ((ℓ : ℕ) = 0))).prod
      ((logitRed_did s n ((ℓ : ℕ) = 0)).prod ⊤)))

/-- They form a space of dimension `n²` in the first layer and `redundantLogits n s` in the others.
-/
private theorem finrank_logitRed_did (s : Option ℕ) (n : ℕ) (first : Prop) [Decidable first] :
    Module.finrank ℝ (logitRed_did s n first)
      = if first then n ^ 2 else redundantLogits n s := by
  rw [logitRed_did, finrank_ite_idm, finrank_unseenLogits, finrank_top,
    Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one, pow_two]

omit [DecidableEq d] in
/-- **The redundant directions of the layer `ℓ` form a space of dimension `leftRedundant`.** -/
private theorem finrank_layerRed_did (s : Option ℕ) (hn : 1 ≤ n) (ℓ : Fin L) :
    Module.finrank ℝ (layerRed_did s n d ℓ)
      = leftRedundant (redundantLogits n s) n (Fintype.card d) ℓ := by
  rw [layerRed_did, finrank_submodule_prod_idm, finrank_submodule_prod_idm,
    finrank_submodule_prod_idm, finrank_submodule_prod_idm, finrank_rowsIn_idm,
    finrank_gateRed_idm hn, finrank_logitRed_did, finrank_top, Module.finrank_self,
    Fintype.card_prod, Fintype.card_fin, leftRedundant]
  split_ifs <;> ring

omit [DecidableEq d] in
/-- **The redundant directions of the mixing matrix give the same mixing matrices.** -/
private theorem sameMixingD_moveGate_did {s : Option ℕ}
    {γ ζ : Matrix (Fin n × d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ}
    (hk : ∀ x, logitRow ζ.1 x ∈ unseenLogits n s) (hb : ζ.2.1 ∈ unseenLogits n s)
    (hα : γ.2.2 + ζ.2.2 ≠ 0) : SameMixingD s γ (moveGate_idm γ ζ) := by
  refine ⟨?_, fun x => ?_⟩
  · show γ.2.1 + ζ.2.1 - γ.2.1 ∈ unseenLogits n s
    rwa [add_sub_cancel_left]
  · -- the rows of `α' φ' - α φ` are those of `k`
    convert hk x using 1
    ext r m
    have h := congrFun (congrFun (smul_moveGate_idm γ hα) x) (r, m)
    exact (congrArg (fun a => a - γ.2.2 * γ.1 x (r, m)) h).trans (add_sub_cancel_left _ _)

omit [DecidableEq d] in
/-- **The redundant directions of a layer give the same connections.** -/
private theorem sameGatesD_moveGates_did {s : Option ℕ} {ℓ : Fin L} {g ζ : GateIn n d}
    (hζ : ζ ∈ layerRed_did s n d ℓ) (h1 : g.1.2.2 + ζ.1.2.2 ≠ 0)
    (h2 : g.2.1.2.2 + ζ.2.1.2.2 ≠ 0) (h3 : g.2.2.2.2 + ζ.2.2.2.2 ≠ 0) :
    SameGatesD s ℓ g (moveGates_idm g ζ) := by
  obtain ⟨k1, k2, k3, k4, -⟩ := hζ
  refine ⟨sameGate_moveGate_idm k1 h1, sameGate_moveGate_idm k2 h2, ?_⟩
  by_cases h : (ℓ : ℕ) = 0
  · exact Or.inl h
  · refine Or.inr (sameMixingD_moveGate_did (fun x => ?_) ?_ h3)
    · have := k3 x
      rwa [logitRed_did, ite_eq_right h] at this
    · have := k4
      rwa [SetLike.mem_coe, logitRed_did, ite_eq_right h] at this

/-- Near a zero of the continuous function `l` a scale `a ≠ 0` stays away from `-l`. -/
private theorem eventually_scale_did {V : Type*} [TopologicalSpace V] [Zero V] {l : V → ℝ} {a : ℝ}
    (hl : Continuous l) (h0 : l 0 = 0) (ha : a ≠ 0) : ∀ᶠ ζ in 𝓝 0, a + l ζ ≠ 0 :=
  (continuousAt_const.add hl.continuousAt).eventually_ne (by
    show a + l 0 ≠ 0
    rwa [h0, add_zero])

omit [DecidableEq d] in
/-- Near `0` the changes along the redundant directions give the same connections. -/
private theorem eventually_sameGatesD_did (s : Option ℕ) (ℓ : Fin L) {g : GateIn n d}
    (h : ScalesNe_idm g) :
    ∀ᶠ ζ : layerRed_did s n d ℓ in 𝓝 0, SameGatesD s ℓ g (moveGates_idm g ζ) := by
  have hs : Continuous fun ζ : layerRed_did s n d ℓ => (ζ : GateIn n d) := continuous_subtype_val
  filter_upwards [eventually_scale_did hs.fst.snd.snd rfl h.1,
    eventually_scale_did hs.snd.fst.snd.snd rfl h.2.1,
    eventually_scale_did hs.snd.snd.snd.snd rfl h.2.2] with ζ h1 h2 h3
  exact sameGatesD_moveGates_did ζ.2 h1 h2 h3

/-! ### The named changes near the identity -/

/-- **The parameters of the named changes near the identity:** an antisymmetric matrix `Y`, the
parameters of the symmetries inside the layers, and the redundant directions of the connection
parameters. -/
private abbrev Changes_did (s : Option ℕ) (κ : Fin L → LayerKind T) (n : ℕ) (d : Type)
    [Fintype d] : Type :=
  Skips.antisymmetric d × ((∀ ℓ, Fin (κ ℓ).sym → ℝ) × ∀ ℓ : Fin L, layerRed_did s n d ℓ)

omit [Fintype T] [DecidableEq T] in
/-- **Their number is the number of redundant parameters of Theorem 14.** -/
private theorem finrank_changes_did (s : Option ℕ) (κ : Fin L → LayerKind T) (hn : 1 ≤ n)
    (hL : 1 ≤ L) :
    Module.finrank ℝ (Changes_did s κ n d) = Fintype.card d * (Fintype.card d - 1) / 2
      + ∑ ℓ, (κ ℓ).sym + connRedundant (redundantLogits n s) n (Fintype.card d) L := by
  rw [Module.finrank_prod, Module.finrank_prod, Skips.finrank_antisymmetric,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype, ← sum_leftRedundant _ _ _ hL, add_assoc]
  simp only [finrank_layerRed_did s hn, Module.finrank_fin_fun]

omit [DecidableEq T] in
/-- **The named changes near the identity form a family with an injective derivative:** at good
weights `θ` there is a family `Φ` through `θ` whose members are the images of `θ` under symmetries
inside the layers, changes of the connection parameters and the change of basis `exp Y`. -/
private theorem exists_family_did (s : Option ℕ) (κ : Fin L → LayerKind T)
    {θ : NetParams d dIn dOut (Mid_idm κ d n)} (h : Good_idm κ θ) :
    ∃ Φ : Changes_did s κ n d → NetParams d dIn dOut (Mid_idm κ d n), Immersed_idm Φ 0 ∧ Φ 0 = θ
      ∧ ∀ᶠ p in 𝓝 0, ∃ (w : LayerWts fun ℓ => (κ ℓ).spec d) (g : Fin L → GateIn n d),
        (∀ ℓ, (κ ℓ).Inside (θ.2.1.1 ℓ) (w ℓ)) ∧ (∀ ℓ, SameGatesD s ℓ (θ.2.1.2 ℓ) (g ℓ))
          ∧ Φ p = cobNet_idm κ θ.1 θ.2.2 ((p.1 : Matrix d d ℝ), (w, g)) := by
  obtain ⟨hE, hlayer⟩ := h
  choose φ hφ hφ0 hin using fun ℓ => (hlayer ℓ).1
  have hα := fun ℓ => (hlayer ℓ).2
  -- the symmetries inside the layers and the changes of the connection parameters
  let Ψ : (∀ ℓ, Fin (κ ℓ).sym → ℝ) × (∀ ℓ : Fin L, layerRed_did s n d ℓ) → Mid_idm κ d n :=
    fun p => (fun ℓ => φ ℓ (p.1 ℓ), fun ℓ => moveGates_idm (θ.2.1.2 ℓ) (p.2 ℓ))
  have hΨ : Immersed_idm Ψ 0 := by
    have h1 : Immersed_idm (fun (x : ∀ ℓ, Fin (κ ℓ).sym → ℝ) ℓ => φ ℓ (x ℓ)) 0 :=
      Immersed_idm.piMap (a := 0) hφ
    have h2 : Immersed_idm (fun (x : ∀ ℓ : Fin L, layerRed_did s n d ℓ) ℓ =>
        moveGates_idm (θ.2.1.2 ℓ) (x ℓ)) 0 :=
      Immersed_idm.piMap (a := 0) fun ℓ => (immersed_moveGates_idm (hα ℓ)).comp_linear
        (layerRed_did s n d ℓ).subtypeL Subtype.val_injective
    exact h1.prodMap h2
  have hΨ0 : Ψ 0 = θ.2.1 :=
    Prod.ext (funext fun ℓ => hφ0 ℓ) (funext fun ℓ => moveGates_zero_idm (hα ℓ))
  -- then the change of basis `exp Y`
  obtain ⟨C', hC, hC1, hC2⟩ := hasStrictFDerivAt_cobNet_idm κ θ.1 θ.2.2 θ.2.1
  have hsub : HasStrictFDerivAt
      (fun p : Skips.antisymmetric d × Mid_idm κ d n => ((p.1 : Matrix d d ℝ), p.2))
      ((Skips.antisymmetric d).subtypeL.prodMap (ContinuousLinearMap.id ℝ _)) (0, θ.2.1) :=
    HasStrictFDerivAt.prodMap (p := ((0 : Skips.antisymmetric d), θ.2.1))
      (Skips.antisymmetric d).subtypeL.hasStrictFDerivAt (hasStrictFDerivAt_id θ.2.1)
  have hC0 := HasStrictFDerivAt.comp (g := cobNet_idm κ θ.1 θ.2.2)
    ((0 : Skips.antisymmetric d), θ.2.1) hC hsub
  refine ⟨fun p => cobNet_idm κ θ.1 θ.2.2 (p.1, Ψ p.2), hΨ.act hΨ0 hC0 (fun Y η hYη => ?_)
    (fun η hη => ?_), ?_, ?_⟩
  · -- `E Y = 0`, so `Y = 0`
    have h1 : C' ((Y : Matrix d d ℝ), η) = 0 := hYη
    refine Subtype.ext (hE _ ((hC1 _ η).symm.trans ?_))
    rw [h1]
    rfl
  · have h1 : C' ((0 : Matrix d d ℝ), η) = 0 := hη
    refine (hC2 η).symm.trans ?_
    rw [h1]
    rfl
  · show cobNet_idm κ θ.1 θ.2.2 (0, Ψ 0) = θ
    rw [hΨ0, cobNet_zero_idm]
    rfl
  · -- near `0` the scales do not vanish, so the connections stay
    have h1 : ∀ ℓ, ∀ᶠ p : Changes_did s κ n d in 𝓝 0,
        SameGatesD s ℓ (θ.2.1.2 ℓ) (moveGates_idm (θ.2.1.2 ℓ) (p.2.2 ℓ)) := fun ℓ => by
      have hc : Continuous fun p : Changes_did s κ n d => p.2.2 ℓ :=
        (continuous_apply ℓ).comp (continuous_snd.comp continuous_snd)
      exact (hc.tendsto' 0 0 rfl).eventually (eventually_sameGatesD_did s ℓ (hα ℓ))
    filter_upwards [eventually_all.2 h1] with p hp
    exact ⟨fun ℓ => φ ℓ (p.2.1 ℓ), fun ℓ => moveGates_idm (θ.2.1.2 ℓ) (p.2.2 ℓ),
      fun ℓ => hin ℓ _, hp, rfl⟩

/-! ### The gates at the end -/

section End

variable {A C X M D E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup C]
  [NormedSpace ℝ C] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup M]
  [NormedSpace ℝ M] [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **One more factor:** let `f : A → X × M × D` have an injective derivative at `0`, and let `g`
have a strict derivative at `0`, with an injective derivative of `g (0, ·)`. Then the map that puts
`g (a, c)` next to the middle part of `f a` has an injective derivative at `0`. -/
private theorem immersed_factor_did {f : A → X × M × D} (hf : Immersed_idm f 0) {g : A × C → E}
    {g' : A × C →L[ℝ] E} (hg : HasStrictFDerivAt g g' 0)
    (h : Immersed_idm (fun c => g (0, c)) 0) :
    Immersed_idm (fun p : A × C => ((f p.1).1, ((f p.1).2.1, g p), (f p.1).2.2)) 0 := by
  obtain ⟨f', hf, hf'⟩ := hf
  obtain ⟨k', hk, hk'⟩ := h
  have h1 : HasStrictFDerivAt (fun p : A × C => f p.1)
      (f'.comp (ContinuousLinearMap.fst ℝ A C)) 0 :=
    HasStrictFDerivAt.comp (g := f) (0 : A × C) hf hasStrictFDerivAt_fst
  refine ⟨_, h1.fst.prodMk ((h1.snd.fst.prodMk hg).prodMk h1.snd.snd),
    (injective_iff_map_eq_zero _).2 fun p hp => ?_⟩
  -- the derivative of `f` vanishes in the direction `p.1`, so `p.1 = 0`
  have hp1 : (f' p.1).1 = 0 := congrArg (fun q : X × (M × E) × D => q.1) hp
  have hp2 : (f' p.1).2.1 = 0 := congrArg (fun q : X × (M × E) × D => q.2.1.1) hp
  have hp3 : (f' p.1).2.2 = 0 := congrArg (fun q : X × (M × E) × D => q.2.2) hp
  have hp4 : g' p = 0 := congrArg (fun q : X × (M × E) × D => q.2.1.2) hp
  have ha : p.1 = 0 := hf' ((Prod.ext hp1 (Prod.ext hp2 hp3)).trans (map_zero f').symm)
  -- then the direction is `(0, p.2)`, along which `g (0, ·)` moves
  have h2 : HasFDerivAt (fun c => g (0, c)) (g'.comp (ContinuousLinearMap.inr ℝ A C)) 0 :=
    HasFDerivAt.comp (g := g) (0 : C) hg.hasFDerivAt (hasFDerivAt_prodMk_right (0 : A) (0 : C))
  have h3 : k' p.2 = g' (0, p.2) := DFunLike.congr_fun (hk.hasFDerivAt.unique h2) p.2
  refine Prod.ext ha (hk' ((h3.trans ?_).trans (map_zero k').symm))
  rw [← ha]
  exact hp4

omit [DecidableEq d] in
/-- The change of basis of the gates at the end is strictly differentiable, if the matrix and the
parameters are. -/
private theorem exists_strict_endBasis_did {G : A → Matrix d d ℝ} {G' : A →L[ℝ] Matrix d d ℝ}
    {e : C → EndIn n d} {e' : C →L[ℝ] EndIn n d} (hG : HasStrictFDerivAt G G' 0)
    (he : HasStrictFDerivAt e e' 0) :
    ∃ g' : A × C →L[ℝ] EndIn n d,
      HasStrictFDerivAt (fun p : A × C => (e p.2).changeBasis (G p.1)) g' 0 := by
  -- it is analytic in the matrix and in the parameters
  have hB : AnalyticOnNhd ℝ (fun q : Matrix d d ℝ × EndIn n d => q.2.changeBasis q.1)
      Set.univ := by
    have h0 : AnalyticOnNhd ℝ (fun q : Matrix d d ℝ × EndIn n d => q) Set.univ :=
      analyticOnNhd_id
    have h1 := analytic_snd_idm h0
    exact (Skips.analyticOnNhd_matrix_mul (analytic_kron_idm (n := n) (analytic_fst_idm h0))
      (analytic_fst_idm h1)).prod (analytic_snd_idm h1)
  have hin : HasStrictFDerivAt (fun p : A × C => (G p.1, e p.2)) (G'.prodMap e') 0 :=
    hG.prodMap (p := (0 : A × C)) he
  have hBin := HasStrictFDerivAt.comp
    (g := fun q : Matrix d d ℝ × EndIn n d => q.2.changeBasis q.1) (0 : A × C)
    (hB (G 0, e 0) (Set.mem_univ _)).hasStrictFDerivAt hin
  exact ⟨_, hBin⟩

end End

/-- The change of basis with the identity matrix leaves the gates at the end. -/
private theorem end_changeBasis_one_did (e : EndIn n d) : e.changeBasis 1 = e := by
  simp only [EndIn.changeBasis, Matrix.transpose_one, Matrix.one_kronecker_one, Matrix.one_mul]

/-- The parameters of a network with gates at the end without these gates. -/
private def netFront_did (κ : Fin L → LayerKind T) (n : ℕ) :
    NetParams d dIn dOut (Mid_idm κ d n × EndIn n d)
      →ₗ[ℝ] NetParams d dIn dOut (Mid_idm κ d n) where
  toFun θ := (θ.1, θ.2.1.1, θ.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The scale of the gates at the end, as a linear map of the parameters. -/
private def endScale_did (κ : Fin L → LayerKind T) (n : ℕ) :
    NetParams d dIn dOut (Mid_idm κ d n × EndIn n d) →ₗ[ℝ] ℝ where
  toFun θ := θ.2.1.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq T] [DecidableEq d] in
/-- The middle part of the parameters with gates at the end has finite dimension. -/
private theorem finiteDimensional_mid_did (κ : Fin L → LayerKind T) (n : ℕ) :
    FiniteDimensional ℝ (Mid_idm κ d n × EndIn n d) := by
  have h1 : FiniteDimensional ℝ (Mid_idm κ d n) := inferInstance
  have h2 : FiniteDimensional ℝ (EndIn n d) := inferInstance
  exact Module.Finite.prod

/-- **The change of the scale of the gates at the end:** the scale `α + a`, and the matrix `φ'` with
`(α + a) φ' = α φ`. -/
private noncomputable def moveEnd_did (e : EndIn n d) (a : ℝ) : EndIn n d :=
  moveGate_idm e (0, 0, a)

omit [DecidableEq d] in
/-- It has an injective derivative at `0`, if the scale does not vanish. -/
private theorem immersed_moveEnd_did {e : EndIn n d} (h : e.2.2 ≠ 0) :
    Immersed_idm (moveEnd_did e) 0 :=
  (immersed_moveGate_idm h).comp_linear
    ((ContinuousLinearMap.inr ℝ (Matrix (Fin n × d) (Fin n) ℝ) ((Fin n → ℝ) × ℝ)).comp
      (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ))
    ((Prod.mk_right_injective _).comp (Prod.mk_right_injective _))

omit [DecidableEq d] in
/-- Near `0` it gives the same gates. -/
private theorem eventually_sameGate_moveEnd_did {e : EndIn n d} (h : e.2.2 ≠ 0) :
    ∀ᶠ a in 𝓝 0, SameGate False e (moveEnd_did e a) := by
  filter_upwards [eventually_scale_did continuous_id rfl h] with a ha
  refine sameGate_moveGate_idm (ζ := (0, 0, a)) ⟨?_, rfl, trivial⟩ ha
  exact Submodule.zero_mem _

omit [DecidableEq T] in
/-- **The gates at the end as one more factor:** let `Φ` be a family of images of the network
without these gates, with the changes of basis `exp (Y p)`, which has an injective derivative. If
the scale of the gates at the end does not vanish, then the images of the whole network with these
changes of basis and with changes of this scale form such a family with one more parameter. -/
private theorem exists_endFamily_did {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (s : Option ℕ) (κ : Fin L → LayerKind T)
    {θ : NetParams d dIn dOut (Mid_idm κ d n × EndIn n d)} (hα : θ.2.1.2.2.2 ≠ 0)
    {Φ : A → NetParams d dIn dOut (Mid_idm κ d n)} (hΦ : Immersed_idm Φ 0)
    (hΦ0 : Φ 0 = netFront_did κ n θ) (Y : A →L[ℝ] Matrix d d ℝ)
    (hfam : ∀ᶠ p in 𝓝 0, ∃ (w : LayerWts fun ℓ => (κ ℓ).spec d) (g : Fin L → GateIn n d),
      NormedSpace.exp (Y p) ∈ Matrix.orthogonalGroup d ℝ
        ∧ (∀ ℓ, (κ ℓ).Inside (θ.2.1.1.1 ℓ) (w ℓ)) ∧ (∀ ℓ, SameGatesD s ℓ (θ.2.1.1.2 ℓ) (g ℓ))
        ∧ Φ p = cobNet_idm κ θ.1 θ.2.2 (Y p, (w, g))) :
    ∃ Φ' : A × ℝ → NetParams d dIn dOut (Mid_idm κ d n × EndIn n d),
      Immersed_idm Φ' 0 ∧ Φ' 0 = θ ∧ ∀ᶠ p in 𝓝 0, EndNamed s κ θ (Φ' p) := by
  -- the gates at the end: the change of their scale, then the change of basis `exp Y`
  let g : A × ℝ → EndIn n d := fun p =>
    (moveEnd_did θ.2.1.2 p.2).changeBasis (NormedSpace.exp (Y p.1))
  have hg0 : ∀ a, g (0, a) = moveEnd_did θ.2.1.2 a := fun a => by
    show (moveEnd_did θ.2.1.2 a).changeBasis (NormedSpace.exp (Y 0)) = _
    rw [map_zero, NormedSpace.exp_zero, end_changeBasis_one_did]
  have he := immersed_moveEnd_did hα
  obtain ⟨e', he', -⟩ := id he
  have hexp : HasStrictFDerivAt (fun Z : Matrix d d ℝ => NormedSpace.exp Z)
      (ContinuousLinearMap.id ℝ (Matrix d d ℝ)) (Y 0) := by
    rw [map_zero]
    exact Skips.hasStrictFDerivAt_matrix_exp_zero
  have hY : HasStrictFDerivAt (fun p : A => NormedSpace.exp (Y p))
      ((ContinuousLinearMap.id ℝ (Matrix d d ℝ)).comp Y) 0 :=
    hexp.comp (0 : A) Y.hasStrictFDerivAt
  obtain ⟨g', hg'⟩ := exists_strict_endBasis_did hY he'
  have hg1 : Immersed_idm (fun a => g (0, a)) 0 := by
    rw [funext hg0]
    exact he
  have hΦ' := immersed_factor_did hΦ (g := g) hg' hg1
  refine ⟨fun p => ((Φ p.1).1, ((Φ p.1).2.1, g p), (Φ p.1).2.2), hΦ', ?_, ?_⟩
  · -- at `0` nothing changes
    have h1 : g 0 = θ.2.1.2 := (hg0 0).trans (moveGate_zero_idm hα)
    show ((Φ 0).1, ((Φ 0).2.1, g 0), (Φ 0).2.2) = θ
    rw [hΦ0, h1]
    rfl
  · have h1 := (continuous_fst.tendsto' (0 : A × ℝ) 0 rfl).eventually hfam
    have h2 := (continuous_snd.tendsto' (0 : A × ℝ) 0 rfl).eventually
      (eventually_sameGate_moveEnd_did hα)
    filter_upwards [h1, h2] with p ⟨w, γ, hG, hw, hγ, hp⟩ he
    refine ⟨NormedSpace.exp (Y p.1), w, γ, moveEnd_did θ.2.1.2 p.2, hG, hw, hγ, he, ?_⟩
    rw [hp]
    rfl

/-! ### No other weights near `θ` have the same function -/

/-- **mHC with finitely many Sinkhorn steps is locally identifiable:** for almost all weights `θ`,
the weights near `θ` with the function of `θ` are the images of `θ` under the named changes. The
number of steps is `K + 1`. -/
theorem ae_identifiable_mhc_steps (K : ℕ) (κ : Fin L → LayerKind T) {ε : Fin (L + 1) → ℝ}
    {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᶠ θ' in 𝓝 θ,
      mhcFamWith (mixingMap (some K)) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg θ'
          = mhcFamWith (mixingMap (some K)) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg θ
        ↔ StepsNamed K κ θ θ' := by
  have hcount : ∀ᵐ θ ∂μ,
      Skips.funDimOf (mhcFamWith (mixingMap (some K)) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg) θ
          + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym
            + connRedundant (redundantLogits n (some K)) n (Fintype.card d) L)
        = Module.finrank ℝ (NetParams d dIn dOut
            ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d))) :=
    functionalDimension_mhc_steps κ hε hεg hd hIn hOut t hκ hn hL (Nat.succ_pos K) μ
  filter_upwards [hcount, (generically_good_idm (n := n) (dOut := dOut) κ hd hIn t hκ).ae μ] with
    θ hdim hgood
  -- the named changes near the identity, with as many parameters as Theorem 14 subtracts
  obtain ⟨Φ, ⟨Φ', hΦ, hinj⟩, hΦ0, hfam⟩ := exists_family_did (some K) κ hgood
  have hnamed : ∀ᶠ p in 𝓝 0, StepsNamed K κ θ (Φ p) :=
    hfam.mono fun p ⟨w, g, hw, hg, hp⟩ => ⟨NormedSpace.exp (p.1 : Matrix d d ℝ), w, g,
      Skips.exp_mem_orthogonalGroup_of_transpose_eq_neg p.1.2, hw, hg, hp⟩
  rw [← finrank_changes_did (some K) κ hn hL] at hdim
  have key := exists_mem_orbit_of_fam_eq
    (analytic_mhcSteps_dq (Nat.succ_pos K) hd hκ hε hεg) hΦ hΦ0 hinj
    (hnamed.mono fun p hp => hp.mhcFamWith_eq hκ ε εg) hdim hnamed
  filter_upwards [key] with θ' hθ'
  refine ⟨fun h => ?_, fun h => h.mhcFamWith_eq hκ ε εg⟩
  -- "no other weights near `θ` have the same function"
  obtain ⟨p, hp, rfl⟩ := hθ' h
  exact hp

omit [DecidableEq T] [Fintype dIn] in
/-- **The conclusion for a family with one more parameter:** let the images `N` of `θ` have the
function of `θ`, and let `Φ` be a family of such images with an injective derivative, and with as
many parameters as the functional dimension of `F` leaves. Then the parameters near `θ` with the
function of `θ` are exactly the images. -/
private theorem eventually_iff_named_did {A P : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {F : P → Matrix T dIn ℝ → Matrix T dOut ℝ}
    (hF : ∀ x, AnalyticOnNhd ℝ (fun q => F q x) Set.univ) {θ : P} {N : P → Prop}
    (hN : ∀ θ', N θ' → F θ' = F θ) {Φ : A × ℝ → P} (hΦ : Immersed_idm Φ 0) (hΦ0 : Φ 0 = θ)
    (hnamed : ∀ᶠ p in 𝓝 0, N (Φ p))
    (hdim : Skips.funDimOf F θ + (Module.finrank ℝ A + 1) = Module.finrank ℝ P) :
    ∀ᶠ θ' in 𝓝 θ, F θ' = F θ ↔ N θ' := by
  obtain ⟨Φ', hΦ, hinj⟩ := hΦ
  rw [← Module.finrank_self ℝ, ← Module.finrank_prod] at hdim
  have key := exists_mem_orbit_of_fam_eq hF hΦ hΦ0 hinj (hnamed.mono fun p hp => hN _ hp) hdim
    hnamed
  filter_upwards [key] with θ' hθ'
  refine ⟨fun h => ?_, hN θ'⟩
  -- "no other weights near `θ` have the same function"
  obtain ⟨p, hp, rfl⟩ := hθ' h
  exact hp

/-- **mHC with gates at the end is locally identifiable,** with the doubly stochastic matrix and
with finitely many Sinkhorn steps. -/
theorem ae_identifiable_mhcEnd (s : Option ℕ) (κ : Fin L → LayerKind T) {ε : Fin (L + 1) → ℝ}
    {εg : Fin L → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hεe : 0 < εe)
    (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᶠ θ' in 𝓝 θ,
      mhcEndFam (mixingMap s) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg εe θ'
          = mhcEndFam (mixingMap s) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg εe θ
        ↔ EndNamed s κ θ θ' := by
  have := finiteDimensional_mid_did (d := d) κ n
  -- generic weights: as before, and the scale at the end does not vanish
  have h1 := generically_coord_idm (generically_good_idm (n := n) (dOut := dOut) κ hd hIn t hκ)
    (netFront_did κ n) fun θ => ⟨(θ.1, (θ.2.1, 0), θ.2.2), rfl⟩
  have h2 : Generically fun a : ℝ => a ≠ 0 :=
    ⟨fun a => a, analyticOnNhd_id, ⟨1, one_ne_zero⟩, fun _ h => h⟩
  have h3 := generically_coord_idm h2 (endScale_did (dIn := dIn) (dOut := dOut) (d := d) κ n)
    fun a => ⟨(0, (0, (0, 0, a)), 0), rfl⟩
  filter_upwards [functionalDimension_mhcEnd s κ hε hεg hεe hd hIn hOut t hκ hn hL μ,
    (h1.and h3).ae μ] with θ hdim ⟨hgood, hα⟩
  -- the named changes near the identity, with as many parameters as Theorem 14 subtracts
  obtain ⟨Φ₀, hΦ₀, hΦ₀0, hfam⟩ := exists_family_did s κ hgood
  obtain ⟨Φ, hΦ, hΦ0, hnamed⟩ := exists_endFamily_did s κ hα hΦ₀ hΦ₀0
    ((Skips.antisymmetric d).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _))
    (hfam.mono fun p ⟨w, g, hw, hg, hp⟩ => ⟨w, g,
      Skips.exp_mem_orthogonalGroup_of_transpose_eq_neg p.1.2, hw, hg, hp⟩)
  refine eventually_iff_named_did (analytic_mhcEnd_dq s hd hκ hε hεg hεe)
    (fun θ' h => h.mhcEndFam_eq hκ ε εg εe) hΦ hΦ0 hnamed ?_
  rw [finrank_changes_did s κ hn hL, add_assoc (_ + _)]
  exact hdim

end HyperLatent
