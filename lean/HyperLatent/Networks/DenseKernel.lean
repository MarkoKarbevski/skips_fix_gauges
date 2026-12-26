import HyperLatent.Networks.DenseLimit
import HyperLatent.Layers.FreeForm
import HyperLatent.General.Ends

/-!
# Free numbers in the dense network (Lemma 12, the steps after "Small writes")

Paper, Appendix C.4, proof of Lemma 12: the directions for which the limit vanishes "are given by a
matrix `Ξ ∈ 𝔤` and by a solution of

  `Ψ(u) = u Ξ''` for all `u`,  `Ξ'' = 0` in the case (N),   (14)

and by Lemma 6 it suffices to show for free numbers `w_k` in all layers that the solutions form a
space of dimension at most layer symmetries." The steps "All `ξ_kj` vanish" and "All `ξ_k`
vanish" leave (9) for free numbers, "and by the proof of Theorem 2 its solutions are the directions
of the layer symmetries."

`exists_finrank_layerSolutions_le`: if every layer has a free form
(`HyperLatent/Layers/FreeForm.lean`) at some weights, for the same token `t`, there are weights of
all layers at which the solutions of (14) form a space of dimension at most the sum of the layer
symmetries.

Every layer reads through its own normalization: `χ : HiddenNorm L`, and `χ k.castSucc` is that of
layer `k`. In (14) the readout matters only by the condition on `Ξ''`, and it has a normalization if
and only if the layers have one.

The steps, for layers with the free forms `F k`:
* `densePsi_scale_dk`: at the weights `scale λ_k q_k`, equation (14) is `Φ₀ + ∑_k λ_k Φ_k = 0` at
  the numbers of the layers (`phi₀_dk`, `phi_dk`), for the unknowns `(ẇ, ξ, Ξ'')` (`Dirs_dk`);
* `exists_scales_layerSolutions_dk`: Lemma 6 chooses the scales;
* `conn_eq_zero_dk`: "All `ξ_kj` vanish". The equation `p_t B = 0` of Lemma 10 is analytic in the
  state, so it holds for all states and not only for almost all, and then for all other rows of the
  input of layer `j`, by the normalization of layer `j`; the derivative `Dχ(u)` in the row `p_t` is
  that of the normalization of layer `k`. Lemma 11 gives `r B = 0` for all rows `r`, against
  `B ≠ 0`;
* `conn_zero_eq_zero_dk`: "All `ξ_k` vanish";
* `finrank_free_le_dk`: the count for free numbers.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

section Helpers

/-! ### Real-analytic functions -/

section Analytic

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Helper: an analytic function on a normed space that vanishes on a nonempty open set vanishes. -/
private theorem eq_zero_of_open_dk {f : E → F} (hf : AnalyticOnNhd ℝ f Set.univ) {O : Set E}
    (hO : IsOpen O) {x₀ : E} (hx₀ : x₀ ∈ O) (h : ∀ x ∈ O, f x = 0) (x : E) : f x = 0 :=
  hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ x₀)
    (Filter.eventually_of_mem (hO.mem_nhds hx₀) h) (Set.mem_univ x)

/-- Helper: a vector-valued analytic function that vanishes where an analytic function `g` that is
not zero everywhere does not vanish is zero. -/
private theorem eq_zero_of_ne_zero_dk {f : E → F} (hf : AnalyticOnNhd ℝ f Set.univ) {g : E → ℝ}
    (hg : Continuous g) {x₀ : E} (hx₀ : g x₀ ≠ 0) (h : ∀ x, g x ≠ 0 → f x = 0) (x : E) : f x = 0 :=
  eq_zero_of_open_dk hf (isOpen_ne_fun hg continuous_const) hx₀ h x

/-- Helper: the derivative of an analytic map along a fixed vector is analytic. -/
private theorem analyticOnNhd_fderiv_apply_dk [CompleteSpace F] {f : E → F}
    (hf : AnalyticOnNhd ℝ f Set.univ) (p : E) :
    AnalyticOnNhd ℝ (fun u => fderiv ℝ f u p) Set.univ := fun u _ =>
  ((ContinuousLinearMap.apply ℝ F p).analyticAt _).comp_of_eq (hf.fderiv u (Set.mem_univ u)) rfl

/-- Helper: linear maps `A(z)` that are analytic at every vector, applied to an analytic vector
`r(z)`. -/
private theorem analyticOnNhd_apply_dk [FiniteDimensional ℝ E] {A : G → E →ₗ[ℝ] F}
    (hA : ∀ e, AnalyticOnNhd ℝ (fun z => A z e) Set.univ) {r : G → E}
    (hr : AnalyticOnNhd ℝ r Set.univ) : AnalyticOnNhd ℝ (fun z => A z (r z)) Set.univ := by
  let b := Module.finBasis ℝ E
  -- the expansion of `r(z)` in a basis
  have h1 : (fun z => A z (r z)) = fun z => ∑ i, b.repr (r z) i • A z (b i) := by
    funext z
    conv_lhs => rw [← b.sum_repr (r z)]
    simp only [map_sum, map_smul]
  rw [h1]
  refine Finset.analyticOnNhd_fun_sum _ fun i _ => ?_
  have h2 : AnalyticOnNhd ℝ (fun z => b.repr (r z) i) Set.univ := fun z hz =>
    ((LinearMap.toContinuousLinearMap (b.coord i)).analyticAt _).comp_of_eq (hr z hz) rfl
  exact fun z hz => (h2 z hz).fun_smul (hA (b i) z hz)

end Analytic

variable {T d : Type} [Fintype T] [Fintype d] {L : ℕ}

/-! ### The derivative of the normalization -/

/-- The derivative `Dχ(u)` as a linear map. -/
private noncomputable def dchi_dk (χ : Normalization) (u : Matrix T d ℝ) :
    Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ :=
  (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) u).toLinearMap

omit [Fintype T] in
/-- Helper: without normalization `Dχ(u)[p] = p`. -/
private theorem dchi_none_dk (u p : Matrix T d ℝ) : dchi_dk .none u p = p := by
  have e : fderiv ℝ (fun h : Matrix T d ℝ => h) u = ContinuousLinearMap.id ℝ _ := fderiv_fun_id
  exact DFunLike.congr_fun e p

/-- Helper: row `t` of `DN(u)[p]`. -/
private theorem dchi_rms_dk {ε : ℝ} (hε : 0 < ε) (u p : Matrix T d ℝ) (t : T) :
    dchi_dk (.rms ε) u p t = (Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε))⁻¹ • p t
      - ((u t ⬝ᵥ p t) / (Fintype.card d : ℝ)
          * (Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε))⁻¹ ^ 3) • u t := by
  classical
  exact congrFun (Skips.fderiv_rmsNorm_apply hε u p) t

/-- Helper: a normalization is analytic. -/
private theorem analytic_map_dk {χ : Normalization} (hχ : χ.Pos) :
    AnalyticOnNhd ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) Set.univ := by
  cases χ with
  | none => exact analyticOnNhd_id
  | rms ε => exact Skips.analyticOnNhd_rmsNorm hχ

/-- Helper: `u ↦ Dχ(u)[p]` is analytic. -/
private theorem analytic_dchi_dk {χ : Normalization} (hχ : χ.Pos) (p : Matrix T d ℝ) :
    AnalyticOnNhd ℝ (fun u : Matrix T d ℝ => dchi_dk χ u p) Set.univ :=
  analyticOnNhd_fderiv_apply_dk (analytic_map_dk hχ) p

/-- Helper: `Dχ(u)` is injective. -/
private theorem dchi_injective_dk {χ : Normalization} (hχ : χ.Pos) (u : Matrix T d ℝ) :
    Function.Injective (dchi_dk χ u) := by
  classical
  cases χ with
  | none => exact fun p p' h => by rwa [dchi_none_dk, dchi_none_dk] at h
  | rms ε => exact Skips.injective_fderiv_rmsNorm hχ u

/-- Helper: row `t` of `Dχ(u)[p]` depends on the rows `u_t` and `p_t` only. -/
private theorem dchi_row_dk {χ : Normalization} (hχ : χ.Pos) {u u' p p' : Matrix T d ℝ} {t : T}
    (hu : u t = u' t) (hp : p t = p' t) : dchi_dk χ u p t = dchi_dk χ u' p' t := by
  cases χ with
  | none => rw [dchi_none_dk, dchi_none_dk, hp]
  | rms ε => rw [dchi_rms_dk hχ, dchi_rms_dk hχ, hu, hp]

omit [Fintype T] in
/-- Helper: row `t` of `χ(u)` depends on the row `u_t` only. -/
private theorem map_row_dk (χ : Normalization) {u u' : Matrix T d ℝ} {t : T} (hu : u t = u' t) :
    χ.map u t = χ.map u' t := by
  cases χ with
  | none => exact hu
  | rms ε => exact congrArg (Skips.rmsRow ε) hu

/-- Helper: under RMSNorm `Dχ(u)[u]` has the rows `(1 - ‖v_t‖² / d) v_t`, with `v = χ(u)`. -/
private theorem dchi_self_dk {χ : Normalization} (hχ : χ.Pos) (hN : χ ≠ .none)
    (u : Matrix T d ℝ) : dchi_dk χ u u = radialDir (χ.map u) := by
  cases χ with
  | none => exact absurd rfl hN
  | rms ε =>
    refine funext fun t => ?_
    rw [dchi_rms_dk hχ]
    have h1 : (Normalization.rms ε).map u t
        = (Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε))⁻¹ • u t := rfl
    show _ = (1 - ((Normalization.rms ε).map u t ⬝ᵥ (Normalization.rms ε).map u t)
      / (Fintype.card d : ℝ)) • (Normalization.rms ε).map u t
    rw [h1, smul_dotProduct, dotProduct_smul, smul_smul, ← sub_smul]
    simp only [smul_eq_mul]
    congr 1
    ring

/-- Helper: **an identity at the values `χ(u)` holds for all `v`,** if it is analytic: the values of
`χ` form an open set. -/
private theorem eq_zero_of_map_dk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : Normalization} (hχ : χ.Pos) {f : Matrix T d ℝ → F} (hf : AnalyticOnNhd ℝ f Set.univ)
    (h : ∀ u, f (χ.map u) = 0) (v : Matrix T d ℝ) : f v = 0 := by
  classical
  cases χ with
  | none => exact h v
  | rms ε =>
    have hopen : IsOpen (Set.range (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ)) :=
      (Skips.isOpenMap_rmsNorm hχ).isOpen_range
    refine eq_zero_of_open_dk hf hopen ⟨0, rfl⟩ ?_ v
    rintro _ ⟨u, rfl⟩
    exact h u

/-! ### The numbers of a layer as functions of the state -/

/-- Helper: numbers that are free at the inputs `v` in `N` are free at the states `u` with `χ(u)` in
`N`: `FreeOn.comp_normalization` at the factors `α = 1`. -/
private theorem FreeOn.comp_map_dk {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {χ : Normalization} (hχ : χ.Pos) {N : Set (Matrix T d ℝ)} {wf : ℝ → Matrix T d ℝ → Y}
    (h : FreeOn N wf) :
    FreeOn {u : Matrix T d ℝ | χ.map u ∈ N} fun lam u => wf lam (χ.map u) := by
  intro m O hO hON S ψ hψ hz a ha ⟨x, y⟩ hxy
  -- the states `α u` of the pairs `(u, α)`
  let ρ : (Fin m → Matrix T d ℝ × (T → ℝ)) → Fin m → Matrix T d ℝ := fun p i =>
    scaleRows (p i).2 (p i).1
  have hρ : AnalyticOnNhd ℝ ρ Set.univ := by
    refine AnalyticOnNhd.pi fun i => AnalyticOnNhd.pi fun t => AnalyticOnNhd.pi fun j => ?_
    let h0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Matrix T d ℝ × (T → ℝ)) i
    have h1 : AnalyticOnNhd ℝ (fun p : Fin m → Matrix T d ℝ × (T → ℝ) => (p i).2 t) Set.univ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => ℝ) t).comp
        ((ContinuousLinearMap.snd ℝ (Matrix T d ℝ) (T → ℝ)).comp h0)).analyticOnNhd _
    have h2 : AnalyticOnNhd ℝ (fun p : Fin m → Matrix T d ℝ × (T → ℝ) => (p i).1 t j) Set.univ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) j).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t).comp
          ((ContinuousLinearMap.fst ℝ (Matrix T d ℝ) (T → ℝ)).comp h0))).analyticOnNhd _
    exact h1.mul h2
  have hρc : Continuous ρ := continuousOn_univ.1 hρ.continuousOn
  let O' : Set (Fin m → Matrix T d ℝ × (T → ℝ)) :=
    {p | (∀ i t, 0 < (p i).2 t) ∧ ρ p ∈ O}
  have hO' : IsOpen O' := by
    have h1 : IsOpen {p : Fin m → Matrix T d ℝ × (T → ℝ) | ∀ i t, 0 < (p i).2 t} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun t =>
        isOpen_lt continuous_const
          ((continuous_apply t).comp (continuous_snd.comp (continuous_apply i)))
    exact h1.inter (hO.preimage hρc)
  have h3 := (h.comp_normalization hχ) m O' hO'
    (fun p hp i => ⟨hp.1 i, hON (ρ p) hp.2 i⟩) S (fun b q => ψ b (ρ q.1, q.2))
    (fun b hb q hq => ?_) (fun p hp => hz (ρ p) hp.2) a ha (fun i => (x i, 1), y)
  · have h4 : ρ (fun i => (x i, 1)) = x :=
      funext fun i => funext fun t => one_smul ℝ (x i t)
    simp only [h4] at h3
    exact h3 ⟨⟨fun _ _ => one_pos, h4.symm ▸ hxy.1⟩, trivial⟩
  · have h5 : AnalyticAt ℝ (fun q : (Fin m → Matrix T d ℝ × (T → ℝ)) × (Fin m → Y) => ρ q.1) q :=
      (hρ q.1 (Set.mem_univ _)).comp_of_eq analyticAt_fst rfl
    exact (hψ b hb (ρ q.1, q.2) ⟨hq.1.2, trivial⟩).comp_of_eq (h5.prod analyticAt_snd) rfl

/-! ### The equation at free numbers -/

section FreeNumbers

variable [DecidableEq T] {κ : Fin L → LayerSpec T d} {sym : Fin L → ℕ} {t : T} {e₀ : d → ℝ}
  {q : LayerWts κ} (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k)) (χ : HiddenNorm L)

/-- The matrices `Ξ''` of equation (14): zero under RMSNorm. -/
private def xiDirs_dk (d : Type) (χ : HiddenNorm L) : Submodule ℝ (Matrix d d ℝ) where
  carrier := {Ξ | χ ≠ .none → Ξ = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun h h' hχ => by rw [h hχ, h' hχ, add_zero]
  smul_mem' := fun c Ξ h hχ => by rw [h hχ, smul_zero]

/-- The unknowns of equation (14): the components at the layers and the connections, and `Ξ''`. -/
private abbrev Dirs_dk (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) : Type :=
  LayerWts κ × connDirs χ × xiDirs_dk d χ

/-- The free numbers of all layers. -/
private abbrev Nums_dk : Type := ∀ k t', (F k).Y t'

omit [Fintype T] [Fintype d] [DecidableEq T] in
/-- Helper: what row `k` of the connections reads, with the embedding apart. -/
private theorem connRead_eq_dk (C : ConnIdx L → ℝ) (o : Fin (L + 1) → Matrix T d ℝ)
    (k : Fin (L + 1)) : connRead (connExtend C) o k
      = connExtend C k 0 • o 0 + ∑ i : Fin L, connExtend C k i.succ • o i.succ := by
  rw [← Fin.sum_univ_succ (fun j => connExtend C k j • o j)]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have h : ¬ j ≤ k := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
  have h1 : connExtend C k j = 0 := dite_eq_right h
  rw [h1, zero_smul]

/-- The connections as a linear map of the family. -/
private def connLin_dk (L : ℕ) : (ConnIdx L → ℝ) →ₗ[ℝ] Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ where
  toFun := connExtend
  map_add' C C' := by
    ext k j
    by_cases h : j ≤ k
    · simp only [connExtend, Matrix.of_apply, Matrix.add_apply, h, dite_true, Pi.add_apply]
    · simp only [connExtend, Matrix.of_apply, Matrix.add_apply, h, dite_false, add_zero]
  map_smul' c C := by
    ext k j
    by_cases h : j ≤ k
    · simp only [connExtend, Matrix.of_apply, Matrix.smul_apply, h, dite_true, Pi.smul_apply,
        RingHom.id_apply]
    · simp only [connExtend, Matrix.of_apply, Matrix.smul_apply, h, dite_false, smul_zero]

/-- The embedding and the outputs of the layers at free numbers, each layer with its own
normalization. -/
private noncomputable def freeOuts_dk (p : Matrix T d ℝ × Nums_dk F) : Fin (L + 1) → Matrix T d ℝ :=
  Fin.cons p.1 fun j => (F j).o ((χ j.castSucc).map p.1, p.2 j)

/-- The direction `Dχ(u)[∑_{j<k} ξ_kj o_j]` along which the input of layer `k` moves,
with the normalization `χ` of this layer. -/
private noncomputable def freeRead_dk (k : Fin L) (p : Matrix T d ℝ × Nums_dk F) :
    connDirs χ →ₗ[ℝ] Matrix T d ℝ where
  toFun ξ := dchi_dk (χ k.castSucc) p.1
    (connRead (connExtend (ξ : ConnIdx L → ℝ)) (freeOuts_dk F χ p) k.castSucc)
  map_add' ξ ξ' := by
    rw [← map_add]
    refine congrArg _ ?_
    have h : connExtend ((ξ + ξ' : connDirs χ) : ConnIdx L → ℝ)
        = connExtend (ξ : ConnIdx L → ℝ) + connExtend (ξ' : ConnIdx L → ℝ) :=
      (connLin_dk L).map_add ξ ξ'
    simp only [connRead, h, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ξ := by
    rw [RingHom.id_apply, ← map_smul]
    refine congrArg _ ?_
    have h : connExtend ((c • ξ : connDirs χ) : ConnIdx L → ℝ)
        = c • connExtend (ξ : ConnIdx L → ℝ) := (connLin_dk L).map_smul c ξ
    simp only [connRead, h, Matrix.smul_apply, smul_assoc, Finset.smul_sum]

/-- The term of layer `k`, for parts `P` and `V` of its derivatives in the weights and the input,
at the input `χ(u)` with the normalization `χ` of this layer. -/
private noncomputable def term_dk (k : Fin L)
    (P : Matrix T d ℝ × (∀ t', (F k).Y t') → (κ k).Wt →ₗ[ℝ] Matrix T d ℝ)
    (V : Matrix T d ℝ × (∀ t', (F k).Y t') → Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ)
    (p : Matrix T d ℝ × Nums_dk F) : Dirs_dk κ χ →ₗ[ℝ] Matrix T d ℝ where
  toFun η := P ((χ k.castSucc).map p.1, p.2 k) (η.1 k)
    + V ((χ k.castSucc).map p.1, p.2 k) (freeRead_dk F χ k p η.2.1)
  map_add' η η' := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
    exact add_add_add_comm _ _ _ _
  map_smul' c η := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply, smul_add]

/-- The map `Ξ'' ↦ u Ξ''`. -/
private def xiMap_dk (κ : Fin L → LayerSpec T d) (u : Matrix T d ℝ) :
    Dirs_dk κ χ →ₗ[ℝ] Matrix T d ℝ where
  toFun η := u * (η.2.2 : Matrix d d ℝ)
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

/-- **Equation (14) at free numbers:** the part without the scales. -/
private noncomputable def phi₀_dk (p : Matrix T d ℝ × Nums_dk F) :
    Dirs_dk κ χ →ₗ[ℝ] Matrix T d ℝ :=
  ∑ k, term_dk F χ k (F k).P₀ (F k).V₀ p - xiMap_dk χ κ p.1

/-- **Equation (14) at free numbers:** the factor of the scale of layer `k`. -/
private noncomputable def phi_dk (k : Fin L) (p : Matrix T d ℝ × Nums_dk F) :
    Dirs_dk κ χ →ₗ[ℝ] Matrix T d ℝ :=
  term_dk F χ k (F k).P₁ (F k).V₁ p

variable {χ}

/-- Helper: the outputs at free numbers are analytic in the state and the numbers. -/
private theorem analytic_freeOuts_dk (hχ : χ.Pos) (j : Fin (L + 1)) :
    AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Nums_dk F => freeOuts_dk F χ p j) Set.univ := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact analyticOnNhd_fst
  · have h1 : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Nums_dk F => ((χ i.castSucc).map p.1, p.2 i))
        Set.univ := fun p _ =>
      ((analytic_map_dk (hχ i.castSucc) p.1 (Set.mem_univ _)).comp_of_eq analyticAt_fst rfl).prod
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun k : Fin L => ∀ t', (F k).Y t') i).comp
          (ContinuousLinearMap.snd ℝ (Matrix T d ℝ) (Nums_dk F))).analyticAt p)
    exact fun p hp => ((F i).analytic_o _ (Set.mem_univ _)).comp_of_eq (h1 p hp) rfl

/-- Helper: the direction of the input of layer `k` is analytic in the state and the numbers. -/
private theorem analytic_freeRead_dk (hχ : χ.Pos) (k : Fin L) (ξ : connDirs χ) :
    AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Nums_dk F => freeRead_dk F χ k p ξ) Set.univ := by
  refine analyticOnNhd_apply_dk
    (A := fun p : Matrix T d ℝ × Nums_dk F => dchi_dk (χ k.castSucc) p.1)
    (fun e p _ => (analytic_dchi_dk (hχ k.castSucc) e p.1 (Set.mem_univ _)).comp_of_eq
      analyticAt_fst rfl) ?_
  exact Finset.analyticOnNhd_fun_sum _ fun j _ p hp =>
    (analytic_freeOuts_dk F hχ j p hp).fun_const_smul

/-- Helper: the term of a layer is analytic in the state and the numbers. -/
private theorem analytic_term_dk (hχ : χ.Pos) (k : Fin L)
    {P : Matrix T d ℝ × (∀ t', (F k).Y t') → (κ k).Wt →ₗ[ℝ] Matrix T d ℝ}
    {V : Matrix T d ℝ × (∀ t', (F k).Y t') → Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ}
    (hP : ∀ η, AnalyticOnNhd ℝ (fun x => P x η) Set.univ)
    (hV : ∀ p, AnalyticOnNhd ℝ (fun x => V x p) Set.univ) (η : Dirs_dk κ χ) :
    AnalyticOnNhd ℝ (fun p => term_dk F χ k P V p η) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Nums_dk F => ((χ k.castSucc).map p.1, p.2 k))
      Set.univ := fun p _ =>
    ((analytic_map_dk (hχ k.castSucc) p.1 (Set.mem_univ _)).comp_of_eq analyticAt_fst rfl).prod
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun k : Fin L => ∀ t', (F k).Y t') k).comp
        (ContinuousLinearMap.snd ℝ (Matrix T d ℝ) (Nums_dk F))).analyticAt p)
  have h2 : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Nums_dk F =>
      P ((χ k.castSucc).map p.1, p.2 k) (η.1 k)) Set.univ := fun p hp =>
    (hP (η.1 k) _ (Set.mem_univ _)).comp_of_eq (h1 p hp) rfl
  have h3 : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Nums_dk F =>
      V ((χ k.castSucc).map p.1, p.2 k) (freeRead_dk F χ k p η.2.1)) Set.univ :=
    analyticOnNhd_apply_dk
      (A := fun p : Matrix T d ℝ × Nums_dk F => V ((χ k.castSucc).map p.1, p.2 k))
      (fun e p hp => (hV e _ (Set.mem_univ _)).comp_of_eq (h1 p hp) rfl)
      (analytic_freeRead_dk F hχ k η.2.1)
  exact fun p hp => (h2 p hp).fun_add (h3 p hp)

omit [Fintype T] [DecidableEq T] in
/-- The linear map `u ↦ u Ξ`. -/
private def mulRight_dk (Ξ : Matrix d d ℝ) : Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ where
  toFun u := u * Ξ
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

/-- Helper: `u ↦ u Ξ''` is analytic. -/
private theorem analytic_xiMap_dk (η : Dirs_dk κ χ) :
    AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Nums_dk F => xiMap_dk χ κ p.1 η) Set.univ :=
  fun p _ => ((LinearMap.toContinuousLinearMap (mulRight_dk (T := T)
    (η.2.2 : Matrix d d ℝ))).analyticAt p.1).comp_of_eq analyticAt_fst rfl

/-- Helper: the part without the scales is analytic. -/
private theorem analytic_phi₀_dk (hχ : χ.Pos) (η : Dirs_dk κ χ) :
    AnalyticOnNhd ℝ (fun p => phi₀_dk F χ p η) Set.univ := by
  have h1 : (fun p => phi₀_dk F χ p η)
      = fun p => ∑ k, term_dk F χ k (F k).P₀ (F k).V₀ p η - xiMap_dk χ κ p.1 η := by
    funext p
    rw [phi₀_dk, LinearMap.sub_apply, LinearMap.sum_apply]
  rw [h1]
  exact fun p hp => (Finset.analyticOnNhd_fun_sum _
    (fun k _ => analytic_term_dk F hχ k (F k).analytic_P₀ (F k).analytic_V₀ η) p hp).fun_sub
      (analytic_xiMap_dk F η p hp)

/-- Helper: the factors of the scales are analytic. -/
private theorem analytic_phi_dk (hχ : χ.Pos) (k : Fin L) (η : Dirs_dk κ χ) :
    AnalyticOnNhd ℝ (fun p => phi_dk F χ k p η) Set.univ :=
  analytic_term_dk F hχ k (F k).analytic_P₁ (F k).analytic_V₁ η

/-- **The map `Ψ(u)` at the scales `λ_k`:** at the weights `scale λ_k q_k` and along the direction
`scale λ_k ẇ_k`, `Ψ(u) - u Ξ''` is the equation at free numbers, taken at the numbers of the
layers. -/
private theorem densePsi_scale_dk {lam : Fin L → ℝ} (hlam : ∀ k, 0 < lam k) (u : Matrix T d ℝ)
    (η : Dirs_dk κ χ) :
    densePsi κ χ (fun k => (F k).scale (lam k) (q k)) u
        (fun k => (F k).scale (lam k) (η.1 k), η.2.1) - u * (η.2.2 : Matrix d d ℝ)
      = (phi₀_dk F χ (u, fun k => (F k).num (lam k) ((χ k.castSucc).map u))
          + ∑ k, lam k • phi_dk F χ k
            (u, fun k => (F k).num (lam k) ((χ k.castSucc).map u))) η := by
  -- the outputs of the layers are those at their numbers
  have h1 : firstOuts κ χ (fun k => (F k).scale (lam k) (q k)) u
      = freeOuts_dk F χ (u, fun k => (F k).num (lam k) ((χ k.castSucc).map u)) :=
    congrArg (Fin.cons (α := fun _ : Fin (L + 1) => Matrix T d ℝ) u)
      (funext fun j => (F j).out_eq (lam j) (hlam j) ((χ j.castSucc).map u))
  have h2 : ∀ k, fderiv ℝ (fun q' => (κ k).out q' ((χ k.castSucc).map u))
        ((F k).scale (lam k) (q k)) ((F k).scale (lam k) (η.1 k))
      + fderiv ℝ ((κ k).out ((F k).scale (lam k) (q k))) ((χ k.castSucc).map u)
        (fderiv ℝ (χ k.castSucc).map u (connRead (connExtend (η.2.1 : ConnIdx L → ℝ))
            (firstOuts κ χ (fun k => (F k).scale (lam k) (q k)) u) k.castSucc))
      = term_dk F χ k (F k).P₀ (F k).V₀ (u, fun k => (F k).num (lam k) ((χ k.castSucc).map u)) η
        + lam k • phi_dk F χ k (u, fun k => (F k).num (lam k) ((χ k.castSucc).map u)) η := by
    intro k
    rw [(F k).fderiv_weights (lam k) (hlam k), (F k).fderiv_input (lam k) (hlam k), h1]
    show _ = (F k).P₀ _ (η.1 k) + (F k).V₀ _ (freeRead_dk F χ k _ η.2.1)
      + lam k • ((F k).P₁ _ (η.1 k) + (F k).V₁ _ (freeRead_dk F χ k _ η.2.1))
    rw [smul_add]
    exact add_add_add_comm _ _ _ _
  have h3 : densePsi κ χ (fun k => (F k).scale (lam k) (q k)) u
        (fun k => (F k).scale (lam k) (η.1 k), η.2.1)
      = ∑ k, (term_dk F χ k (F k).P₀ (F k).V₀
            (u, fun k => (F k).num (lam k) ((χ k.castSucc).map u)) η
          + lam k • phi_dk F χ k (u, fun k => (F k).num (lam k) ((χ k.castSucc).map u)) η) := by
    rw [densePsi, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_congr rfl fun k _ => h2 k
  rw [h3, Finset.sum_add_distrib, phi₀_dk, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  exact (sub_add_eq_add_sub _ _ _).symm

end FreeNumbers

/-! ### The choice of the scales -/

section Scales

variable [DecidableEq T] {κ : Fin L → LayerSpec T d} {sym : Fin L → ℕ} {t : T} {e₀ : d → ℝ}
  {q : LayerWts κ} (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k)) {χ : HiddenNorm L}

omit [Fintype T] [DecidableEq T] in
/-- Helper: the normalization of a state whose rows are all equal to `e₀` has positive multiples of
`e₀` as its rows. -/
private theorem exists_map_const_dk {χ : Normalization} (hχ : χ.Pos) (e₀ : d → ℝ) :
    ∃ c : T → ℝ, (∀ t', 0 < c t') ∧
      χ.map (Matrix.of fun _ : T => e₀) = Matrix.of fun t' => c t' • e₀ := by
  cases χ with
  | none => exact ⟨fun _ => 1, fun _ => one_pos, funext fun _ => (one_smul ℝ e₀).symm⟩
  | rms ε =>
    have hε : 0 < ε := hχ
    have h1 : 0 ≤ (e₀ ⬝ᵥ e₀) / (Fintype.card d : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (e₀ j)) (Nat.cast_nonneg _)
    exact ⟨fun _ => (Real.sqrt ((e₀ ⬝ᵥ e₀) / (Fintype.card d : ℝ) + ε))⁻¹,
      fun _ => inv_pos.2 (Real.sqrt_pos.2 (by linarith)), rfl⟩

/-- Helper: the numbers of all layers are free at the states of an open set that is not empty. -/
private theorem exists_open_free_dk (hχ : χ.Pos) :
    ∃ B : Set (Matrix T d ℝ), IsOpen B ∧ B.Nonempty ∧
      ∀ k, FreeOn B fun lam u => (F k).num lam ((χ k.castSucc).map u) := by
  choose c hc hce using fun k : Fin L => exists_map_const_dk (T := T) (hχ k.castSucc) e₀
  choose N hN hfree using fun k => (F k).free (c k) (hc k)
  have hχc : ∀ k : Fin L, Continuous ((χ k.castSucc).map : Matrix T d ℝ → Matrix T d ℝ) := fun k =>
    continuousOn_univ.1 (analytic_map_dk (hχ k.castSucc)).continuousOn
  refine ⟨interior (⋂ k, (χ k.castSucc).map ⁻¹' N k), isOpen_interior,
    ⟨Matrix.of fun _ => e₀, ?_⟩, fun k => ((hfree k).comp_map_dk (hχ k.castSucc)).mono
      (interior_subset.trans (Set.iInter_subset _ k))⟩
  refine mem_interior_iff_mem_nhds.2 (Filter.iInter_mem.2 fun k => ?_)
  refine (hχc k).continuousAt.preimage_mem_nhds ?_
  rw [hce]
  exact hN k

/-- **Lemma 6 for equation (14):** if the solutions at free numbers form a space of dimension at
most `r`, there are positive scales at which the solutions of (14) do. -/
private theorem exists_scales_layerSolutions_dk (hχ : χ.Pos) {B : Set (Matrix T d ℝ)}
    (hB : IsOpen B)
    (hfree : ∀ k, FreeOn B fun lam u => (F k).num lam ((χ k.castSucc).map u)) {r : ℕ}
    (hr : Module.finrank ℝ (⨅ p : (B ×ˢ (Set.univ : Set (Nums_dk F)) :
      Set (Matrix T d ℝ × Nums_dk F)), LinearMap.ker (phi₀_dk F χ p + ∑ k, phi_dk F χ k p) :
        Submodule ℝ (Dirs_dk κ χ)) ≤ r) :
    ∃ lam : Fin L → ℝ, (∀ k, 0 < lam k) ∧ Module.finrank ℝ
      (layerSolutions (χ (Fin.last L)) (densePsi κ χ fun k => (F k).scale (lam k) (q k))) ≤ r := by
  obtain ⟨lam, hlam, hle⟩ := exists_scales_linearMap hB
    (fun k lam u => (F k).num lam ((χ k.castSucc).map u)) hfree
    (fun k lam hl u _ => ((F k).analytic_num lam hl _ (Set.mem_univ _)).comp_of_eq
      (analytic_map_dk (hχ k.castSucc) u (Set.mem_univ _)) rfl)
    (phi₀_dk F χ) (phi_dk F χ) (fun η => (analytic_phi₀_dk F hχ η).mono (Set.subset_univ _))
    (fun k η => (analytic_phi_dk F hχ k η).mono (Set.subset_univ _)) r hr
  refine ⟨lam, hlam, le_trans ?_ hle⟩
  -- the solutions of (14) are images of solutions at the numbers of the layers
  let s : Dirs_dk κ χ →ₗ[ℝ] (LayerWts κ × connDirs χ) :=
    { toFun := fun η => (fun k => (F k).scale (lam k) (η.1 k), η.2.1)
      map_add' := fun η η' => Prod.ext (funext fun k =>
        map_add ((F k).scale (lam k)) (η.1 k) (η'.1 k)) rfl
      map_smul' := fun c η => Prod.ext (funext fun k =>
        map_smul ((F k).scale (lam k)) c (η.1 k)) rfl }
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le s _)
  rintro ⟨w, ξ⟩ ⟨Ξ, h0, h⟩
  -- the readout has a normalization if the network has
  have hΞ : χ ≠ .none → Ξ = 0 := fun hN => h0 (mt (χ.get_eq_none_iff _).1 hN)
  have hsurj : ∀ k, Function.Surjective ((F k).scale (lam k)) := fun k =>
    LinearMap.injective_iff_surjective.1 ((F k).scale_injective (lam k) (hlam k))
  choose w' hw' using fun k => hsurj k (w k)
  refine ⟨(w', ξ, ⟨Ξ, hΞ⟩), (Submodule.mem_iInf _).2 fun u => LinearMap.mem_ker.2 ?_,
    Prod.ext (funext hw') rfl⟩
  refine (densePsi_scale_dk F hlam (u : Matrix T d ℝ) (w', ξ, ⟨Ξ, hΞ⟩)).symm.trans ?_
  have h1 : (fun k => (F k).scale (lam k) (w' k)) = w := funext hw'
  show densePsi κ χ _ (u : Matrix T d ℝ) (fun k => (F k).scale (lam k) (w' k), ξ) - _ = 0
  rw [h1, h, sub_self]

end Scales

/-! ### All `ξ_kj` vanish -/

/-- Helper: **the mixed difference:** let a sum of terms, one for each layer, not depend on the
numbers `y`, where term `m` is affine in the outputs `o_j(y_j)` of the layers with `c_mj ≠ 0`. If
`c_ii`, `c_ik` and `c_kk` vanish, the only part that depends on `y_i` and `y_k` together does not
depend on `y_k`. -/
private theorem mixed_dk {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*} {E G : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G] (α : ∀ m, Y m → G)
    (β : ∀ m, Y m → E →ₗ[ℝ] G) (a : ι → E) (c : ι → ι → ℝ) (o : ∀ j, Y j → E) {R : G}
    (h : ∀ y : ∀ m, Y m, ∑ m, (α m (y m) + β m (y m) (a m + ∑ j, c m j • o j (y j))) = R)
    {i k : ι} (hik : i ≠ k) (hii : c i i = 0) (hic : c i k = 0) (hkk : c k k = 0)
    (y : ∀ m, Y m) (z : Y i) (z' : Y k) :
    c k i • β k (y k) (o i (y i) - o i z) = c k i • β k z' (o i (y i) - o i z) := by
  -- a change of the numbers of the layer `l` in what layer `m` reads
  have hs : ∀ (y : ∀ m, Y m) (l : ι) (x : Y l) (m : ι),
      ∑ j, c m j • o j (Function.update y l x j)
        = ∑ j, c m j • o j (y j) - c m l • (o l (y l) - o l x) := by
    intro y l x m
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← Finset.sum_sub_distrib,
      Finset.sum_eq_single l]
    · rw [Function.update_self, ← smul_sub]
    · intro j _ hj
      rw [Function.update_of_ne hj, sub_self]
    · exact fun hl => absurd (Finset.mem_univ l) hl
  -- the mixed difference of the terms
  let τ : (∀ m, Y m) → ι → G := fun y m => α m (y m) + β m (y m) (a m + ∑ j, c m j • o j (y j))
  have h1 : ∑ m, (τ y m - τ (Function.update y i z) m - τ (Function.update y k z') m
      + τ (Function.update (Function.update y i z) k z') m) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    show ∑ m, τ _ m - ∑ m, τ _ m - ∑ m, τ _ m + ∑ m, τ _ m = 0
    rw [h, h, h, h]
    abel
  rw [Finset.sum_eq_single k] at h1
  · simp only [τ, Function.update_self, Function.update_of_ne hik.symm, hs, hkk, zero_smul,
      sub_zero] at h1
    have h2 : β k (y k) (c k i • (o i (y i) - o i z))
        - β k z' (c k i • (o i (y i) - o i z)) = 0 := by
      rw [← h1]
      simp only [map_add, map_sub]
      abel
    rw [map_smul, map_smul] at h2
    exact sub_eq_zero.1 h2
  · intro m _ hmk
    by_cases hmi : m = i
    · subst hmi
      simp only [τ, Function.update_of_ne hmk, Function.update_self, hs, hii, hic, zero_smul,
        sub_zero]
      abel
    · simp only [τ, Function.update_of_ne hmk, Function.update_of_ne hmi,
        Function.update_of_ne hik.symm, hs, map_add, map_sub]
      abel
  · exact fun hk => absurd (Finset.mem_univ k) hk

section Connections

variable [DecidableEq T] {κ : Fin L → LayerSpec T d} {sym : Fin L → ℕ} {t : T} {e₀ : d → ℝ}
  {q : LayerWts κ} (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k)) {χ : HiddenNorm L}

/-- **Equation (14) for free numbers** in all layers, for all states `u` and all numbers `y`.
Layer `m` reads through `χ m.castSucc`, also in the outputs `o_m` that later layers read. -/
private def FreeEq_dk (χ : HiddenNorm L) (η : Dirs_dk κ χ) : Prop :=
  ∀ (u : Matrix T d ℝ) (y : Nums_dk F),
    ∑ m, (((F m).P₀ ((χ m.castSucc).map u, y m) + (F m).P₁ ((χ m.castSucc).map u, y m)) (η.1 m)
      + ((F m).V₀ ((χ m.castSucc).map u, y m) + (F m).V₁ ((χ m.castSucc).map u, y m))
        (dchi_dk (χ m.castSucc) u (connExtend (η.2.1 : ConnIdx L → ℝ) m.castSucc 0 • u
          + ∑ j : Fin L, connExtend (η.2.1 : ConnIdx L → ℝ) m.castSucc j.succ
            • (F j).o ((χ j.castSucc).map u, y j)))) = u * (η.2.2 : Matrix d d ℝ)

/-- Helper: the solutions of the equation at free numbers for the states of an open set satisfy it
for all states, by analyticity. -/
private theorem freeEq_of_mem_dk (hχ : χ.Pos) {B : Set (Matrix T d ℝ)} (hB : IsOpen B)
    (hBne : B.Nonempty) {η : Dirs_dk κ χ}
    (hη : η ∈ (⨅ p : (B ×ˢ (Set.univ : Set (Nums_dk F)) : Set (Matrix T d ℝ × Nums_dk F)),
      LinearMap.ker (phi₀_dk F χ p + ∑ k, phi_dk F χ k p) : Submodule ℝ (Dirs_dk κ χ))) :
    FreeEq_dk F χ η := by
  intro u y
  obtain ⟨u₀, hu₀⟩ := hBne
  -- the equation at the fixed numbers `y` is analytic in the state
  let f : Matrix T d ℝ × Nums_dk F → Matrix T d ℝ := fun p =>
    phi₀_dk F χ p η + ∑ k, phi_dk F χ k p η
  have hf : AnalyticOnNhd ℝ f Set.univ := fun p hp =>
    (analytic_phi₀_dk F hχ η p hp).fun_add
      (Finset.analyticOnNhd_fun_sum _ (fun k _ => analytic_phi_dk F hχ k η) p hp)
  have hfy : AnalyticOnNhd ℝ (fun u => f (u, y)) Set.univ := fun u _ =>
    (hf (u, y) (Set.mem_univ _)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have h0 : f (u, y) = 0 := by
    refine eq_zero_of_open_dk hfy hB hu₀ (fun u' hu' => ?_) u
    have h1 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hη ⟨(u', y), hu', trivial⟩)
    rwa [LinearMap.add_apply, LinearMap.sum_apply] at h1
  -- the terms of the layers
  have h2 : f (u, y) = ∑ m, (term_dk F χ m (F m).P₀ (F m).V₀ (u, y) η
      + term_dk F χ m (F m).P₁ (F m).V₁ (u, y) η) - u * (η.2.2 : Matrix d d ℝ) := by
    show phi₀_dk F χ (u, y) η + ∑ k, phi_dk F χ k (u, y) η = _
    rw [phi₀_dk, LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_add_distrib]
    exact sub_add_eq_add_sub _ _ _
  rw [h2, sub_eq_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h3 : freeRead_dk F χ m (u, y) η.2.1 = dchi_dk (χ m.castSucc) u
      (connExtend (η.2.1 : ConnIdx L → ℝ) m.castSucc 0 • u
        + ∑ j : Fin L, connExtend (η.2.1 : ConnIdx L → ℝ) m.castSucc j.succ
          • (F j).o ((χ j.castSucc).map u, y j)) := by
    show dchi_dk (χ m.castSucc) u _ = _
    rw [connRead_eq_dk]
    rfl
  show _ = (F m).P₀ _ (η.1 m) + (F m).V₀ _ (freeRead_dk F χ m (u, y) η.2.1)
    + ((F m).P₁ _ (η.1 m) + (F m).V₁ _ (freeRead_dk F χ m (u, y) η.2.1))
  rw [h3, LinearMap.add_apply, LinearMap.add_apply]
  exact add_add_add_comm _ _ _ _

/-- The linear map `M ↦ M_t B`: row `t` times the matrix `B`. -/
private def rowB_dk {r : Type} (B : Matrix d r ℝ) (t : T) : Matrix T d ℝ →ₗ[ℝ] (r → ℝ) where
  toFun M := M t ᵥ* B
  map_add' _ _ := Matrix.add_vecMul _ _ _
  map_smul' c M := Matrix.smul_vecMul c (M t) B

/-- The matrix with the row `r` at the token `t` and zero rows elsewhere. -/
private def rowEmb_dk (t : T) : (d → ℝ) →ₗ[ℝ] Matrix T d ℝ :=
  LinearMap.single ℝ (fun _ : T => d → ℝ) t

omit [Fintype T] [Fintype d] in
/-- Helper: the row `t` of `rowEmb_dk t r` is `r`. -/
private theorem rowEmb_self_dk (t : T) (r : d → ℝ) : (rowEmb_dk t r : Matrix T d ℝ) t = r :=
  Pi.single_eq_same (M := fun _ : T => d → ℝ) t r

omit [Fintype T] [Fintype d] in
/-- Helper: the other rows of `rowEmb_dk t r` vanish. -/
private theorem rowEmb_ne_dk {t t' : T} (h : t' ≠ t) (r : d → ℝ) :
    (rowEmb_dk t r : Matrix T d ℝ) t' = 0 :=
  Pi.single_eq_of_ne (M := fun _ : T => d → ℝ) h r

/-- Helper: `r ↦ (Dχ(u)[p])_t`, where `p` has only the row `p_t = r`, takes all values. -/
private theorem exists_dchi_row_dk {χ : Normalization} (hχ : χ.Pos) (u : Matrix T d ℝ) (t : T)
    (r : d → ℝ) : ∃ r', dchi_dk χ u (rowEmb_dk t r') t = r := by
  let l : (d → ℝ) →ₗ[ℝ] (d → ℝ) :=
    { toFun := fun r' => dchi_dk χ u (rowEmb_dk t r') t
      map_add' := fun a b => by rw [map_add, map_add]; rfl
      map_smul' := fun c a => by rw [map_smul, map_smul]; rfl }
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun r' hr' => ?_
    have h1 : dchi_dk χ u (rowEmb_dk t r') = 0 := by
      refine funext fun t' => ?_
      by_cases h : t' = t
      · subst h
        exact hr'
      · have h2 := dchi_row_dk hχ (u := u) (u' := u) (p := rowEmb_dk t r') (p' := 0) (t := t') rfl
          (rowEmb_ne_dk h r')
        rw [h2, map_zero]
    have h3 := dchi_injective_dk hχ u (h1.trans (map_zero _).symm)
    rw [← rowEmb_self_dk t r', h3]
    rfl
  exact LinearMap.injective_iff_surjective.1 hl r

/-- **The step "All `ξ_kj` vanish"** of the proof of Lemma 12, for two layers `i < k` with
the normalizations `χᵢ` and `χₖ`. If the mixed difference of (14) holds without the factor `ξ_ki`,
then `r B = 0` for all rows `r`, against `B ≠ 0`. -/
private theorem conn_absurd_dk {χᵢ χₖ : Normalization} (hχᵢ : χᵢ.Pos) (hχₖ : χₖ.Pos) (i k : Fin L)
    (h : ∀ (u : Matrix T d ℝ) (y y' : ∀ t', (F i).Y t') (w w' : ∀ t', (F k).Y t'),
      ((F k).V₀ (χₖ.map u, w) + (F k).V₁ (χₖ.map u, w))
          (dchi_dk χₖ u ((F i).o (χᵢ.map u, y) - (F i).o (χᵢ.map u, y')))
        = ((F k).V₀ (χₖ.map u, w') + (F k).V₁ (χₖ.map u, w'))
          (dchi_dk χₖ u ((F i).o (χᵢ.map u, y) - (F i).o (χᵢ.map u, y')))) : False := by
  -- the differences of the outputs of layer `i` at numbers that differ at the token `t` only
  let Δ : (y : ∀ t', (F i).Y t') → (F i).Y t → Matrix T d ℝ → Matrix T d ℝ := fun y z v =>
    (F i).o (v, Function.update y t z) - (F i).o (v, y)
  have hΔa : ∀ y z, AnalyticOnNhd ℝ (Δ y z) Set.univ := fun y z v _ =>
    (((F i).analytic_o _ (Set.mem_univ _)).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl).fun_sub
      (((F i).analytic_o _ (Set.mem_univ _)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl)
  have hΔ0 : ∀ y z v t', t' ≠ t → Δ y z v t' = 0 := fun y z v t' ht' => by
    show (F i).o (v, Function.update y t z) t' - (F i).o (v, y) t' = 0
    rw [(F i).local_o v y t z t' ht', sub_self]
  have hBa : ∀ {f : Matrix T d ℝ → Matrix T d ℝ}, AnalyticOnNhd ℝ f Set.univ →
      AnalyticOnNhd ℝ (fun u => rowB_dk (F k).B t (f u)) Set.univ := fun hf u hu =>
    ((LinearMap.toContinuousLinearMap (rowB_dk (F k).B t)).analyticAt _).comp_of_eq (hf u hu) rfl
  -- an analytic function that is not zero everywhere is not zero at all values of a normalization
  have hg : ∀ (l : Fin L) {χ : Normalization}, χ.Pos → ∃ u, (F l).g (χ.map u) ≠ 0 := by
    intro l χ hχ
    by_contra hcon
    obtain ⟨v, hv⟩ := (F l).g_ne_zero
    exact hv (eq_zero_of_map_dk hχ (F l).analytic_g (fun u => not_not.1 (not_exists.1 hcon u)) v)
  -- Lemma 10: the row `p_t` of `p = Dχₖ(u)[Δ(χᵢ(u))]` satisfies `p_t B = 0`, first for almost
  -- all states
  have h1 : ∀ y z u, rowB_dk (F k).B t (dchi_dk χₖ u (Δ y z (χᵢ.map u))) = 0 := by
    intro y z
    obtain ⟨u₁, hu₁⟩ := hg k hχₖ
    have hgc : Continuous fun u : Matrix T d ℝ => (F k).g (χₖ.map u) :=
      (continuousOn_univ.1 (F k).analytic_g.continuousOn).comp
        (continuousOn_univ.1 (analytic_map_dk hχₖ).continuousOn)
    refine eq_zero_of_ne_zero_dk (hBa (analyticOnNhd_apply_dk (analytic_dchi_dk hχₖ)
      fun u hu => ((hΔa y z) _ (Set.mem_univ _)).comp_of_eq (analytic_map_dk hχᵢ u hu) rfl))
      hgc hu₁ fun u hu => ?_
    refine (F k).sees (χₖ.map u) hu _ (fun t' ht' => ?_) fun w w' =>
      congrFun (h u (Function.update y t z) y w w') t
    have h2 := dchi_row_dk hχₖ (u := u) (u' := u) (p := Δ y z (χᵢ.map u)) (p' := 0) (t := t') rfl
      (hΔ0 y z _ t' ht')
    rw [h2, map_zero]
    rfl
  -- a state where Lemma 11 holds for the layer `i`
  obtain ⟨u₀, hu₀⟩ := hg i hχᵢ
  -- the other rows of the input `χᵢ(u)` of the layer `i` are arbitrary, by analyticity;
  -- the state in `Dχₖ` stays `u₀`
  have h2 : ∀ y z (v' : Matrix T d ℝ), v' t = χᵢ.map u₀ t →
      rowB_dk (F k).B t (dchi_dk χₖ u₀ (Δ y z v')) = 0 := by
    intro y z v' hv'
    let ρ : Matrix T d ℝ → Matrix T d ℝ := fun s => s.updateRow t (χᵢ.map u₀ t)
    have hρ : AnalyticOnNhd ℝ ρ Set.univ := by
      refine AnalyticOnNhd.pi fun t' => ?_
      by_cases ht' : t' = t
      · have e : (fun s => ρ s t') = fun _ => χᵢ.map u₀ t := funext fun s => by
          rw [ht']; exact Matrix.updateRow_self
        rw [e]
        exact analyticOnNhd_const
      · have e : (fun s => ρ s t') = fun s : Matrix T d ℝ => s t' := funext fun s =>
          Matrix.updateRow_ne ht'
        rw [e]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t').analyticOnNhd _
    have h3 := eq_zero_of_map_dk hχᵢ (f := fun s => rowB_dk (F k).B t (dchi_dk χₖ u₀ (Δ y z (ρ s))))
      (hBa fun s hs => ((LinearMap.toContinuousLinearMap (dchi_dk χₖ u₀)).analyticAt _).comp_of_eq
        ((hΔa y z _ (Set.mem_univ _)).comp_of_eq (hρ s hs) rfl) rfl) (fun u => ?_) v'
    · have e : ρ v' = v' := by
        show v'.updateRow t (χᵢ.map u₀ t) = v'
        rw [← hv']
        exact Matrix.updateRow_eq_self v' t
      simpa only [e] using h3
    · -- `χᵢ(u)` with the row `χᵢ(u₀)_t` is a value of `χᵢ`, at a state with the row `(u₀)_t`
      let u' : Matrix T d ℝ := u.updateRow t (u₀ t)
      have hu't : u' t = u₀ t := Matrix.updateRow_self
      have e : ρ (χᵢ.map u) = χᵢ.map u' := by
        refine funext fun t' => ?_
        by_cases ht' : t' = t
        · subst ht'
          exact (Matrix.updateRow_self).trans (map_row_dk χᵢ hu't.symm)
        · exact (Matrix.updateRow_ne ht').trans
            (map_row_dk χᵢ (Matrix.updateRow_ne ht').symm)
      show rowB_dk (F k).B t (dchi_dk χₖ u₀ (Δ y z (ρ (χᵢ.map u)))) = 0
      rw [e, ← h1 y z u']
      exact congrArg (· ᵥ* (F k).B) (dchi_row_dk hχₖ hu't.symm rfl)
  -- Lemma 11: the differences span all rows
  let l : (d → ℝ) →ₗ[ℝ] ((F k).rB → ℝ) :=
    rowB_dk (F k).B t ∘ₗ dchi_dk χₖ u₀ ∘ₗ rowEmb_dk t
  have h3 : LinearMap.ker l = ⊤ := by
    refine top_le_iff.1 (((F i).reaches (χᵢ.map u₀) hu₀).symm.trans_le (Submodule.span_le.2 ?_))
    rintro _ ⟨v', hv', y, z, rfl⟩
    refine LinearMap.mem_ker.2 ((h2 y z v' hv').symm.trans ?_).symm
    exact congrArg (· ᵥ* (F k).B) (dchi_row_dk hχₖ rfl (rowEmb_self_dk t _).symm)
  -- so `B = 0`
  have h4 : (F k).B = 0 := by
    classical
    refine funext fun j => ?_
    obtain ⟨r', hr'⟩ := exists_dchi_row_dk hχₖ u₀ t (Pi.single j (1 : ℝ))
    have h5 : l r' = 0 := LinearMap.mem_ker.1 (h3 ▸ Submodule.mem_top)
    have h6 : dchi_dk χₖ u₀ (rowEmb_dk t r') t ᵥ* (F k).B = 0 := h5
    rw [hr', Matrix.single_one_vecMul] at h6
    exact h6
  exact (F k).B_ne_zero h4

/-- **All `ξ_kj` vanish.** -/
private theorem conn_eq_zero_dk (hχ : χ.Pos) {η : Dirs_dk κ χ} (hη : FreeEq_dk F χ η)
    (k i : Fin L) : connExtend (η.2.1 : ConnIdx L → ℝ) k.castSucc i.succ = 0 := by
  classical
  -- `ξ_kj = 0` unless `j < k`
  have h0 : ∀ m j : Fin L, m ≤ j →
      connExtend (η.2.1 : ConnIdx L → ℝ) m.castSucc j.succ = 0 := fun m j hmj =>
    dite_eq_right (not_le.2 (Fin.castSucc_lt_succ_iff.2 hmj))
  by_cases hik : i < k
  swap
  · exact h0 k i (not_lt.1 hik)
  by_contra hne
  refine conn_absurd_dk F (hχ i.castSucc) (hχ k.castSucc) i k fun u y y' w w' => ?_
  have h1 := mixed_dk (Y := fun m => ∀ t', (F m).Y t')
    (fun m y => ((F m).P₀ ((χ m.castSucc).map u, y) + (F m).P₁ ((χ m.castSucc).map u, y)) (η.1 m))
    (fun m y => ((F m).V₀ ((χ m.castSucc).map u, y) + (F m).V₁ ((χ m.castSucc).map u, y))
      ∘ₗ dchi_dk (χ m.castSucc) u)
    (fun m => connExtend (η.2.1 : ConnIdx L → ℝ) m.castSucc 0 • u)
    (fun m j => connExtend (η.2.1 : ConnIdx L → ℝ) m.castSucc j.succ)
    (fun j y => (F j).o ((χ j.castSucc).map u, y)) (hη u) hik.ne (h0 i i le_rfl) (h0 i k hik.le)
    (h0 k k le_rfl) (Function.update (Function.update 0 i y) k w) y' w'
  simp only [Function.update_self, Function.update_of_ne hik.ne] at h1
  exact smul_right_injective _ hne h1

end Connections

/-! ### All `ξ_k` vanish, and the count -/

/-- Helper: if a sum of terms, one for each layer, does not depend on the numbers `y`, no term
depends on its numbers. -/
private theorem separate_dk {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*} {G : Type*}
    [AddCommGroup G] (f : ∀ m, Y m → G) {R : G} (h : ∀ y : ∀ m, Y m, ∑ m, f m (y m) = R)
    (y : ∀ m, Y m) (k : ι) (w w' : Y k) : f k w = f k w' := by
  have h1 : ∀ x : Y k, f k x + ∑ m ∈ Finset.univ.erase k, f m (y m) = R := by
    intro x
    rw [← h (Function.update y k x), ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Function.update_self]
    refine congrArg (f k x + ·) (Finset.sum_congr rfl fun m hm => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  exact add_right_cancel ((h1 w).trans (h1 w').symm)

/-- Helper: the direction `(1 - ‖v_t‖² / d) v_t` is analytic in `v`. -/
private theorem analytic_radialDir_dk :
    AnalyticOnNhd ℝ (radialDir : Matrix T d ℝ → Matrix T d ℝ) Set.univ := by
  have h1 : ∀ (t : T) (j : d), AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => v t j) Set.univ :=
    fun t j => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t)).analyticOnNhd _
  refine AnalyticOnNhd.pi fun t => AnalyticOnNhd.pi fun j => ?_
  have h2 : AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => v t ⬝ᵥ v t) Set.univ :=
    Finset.analyticOnNhd_fun_sum _ fun i _ => (h1 t i).mul (h1 t i)
  have h3 : AnalyticOnNhd ℝ (fun v : Matrix T d ℝ =>
      (1 - (v t ⬝ᵥ v t) / (Fintype.card d : ℝ)) * v t j) Set.univ := fun v hv =>
    (analyticAt_const.fun_sub (h2 v hv).div_const).fun_mul (h1 t j v hv)
  exact h3

/-- Helper: the entries of the connections in the places `j ≤ k`. -/
private theorem connExtend_of_le_dk (C : ConnIdx L → ℝ) {k j : Fin (L + 1)} (h : j ≤ k) :
    connExtend C k j = C ⟨(k, j), h⟩ := dite_eq_left h

section Count

variable [DecidableEq T] {κ : Fin L → LayerSpec T d} {sym : Fin L → ℕ} {t : T} {e₀ : d → ℝ}
  {q : LayerWts κ} (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k)) {χ : HiddenNorm L}

/-- Helper: with `ξ_kj = 0` for `j ≥ 1`, the term of layer `k` in the equation at free numbers does
not depend on the numbers of this layer. -/
private theorem term_const_dk (hχ : χ.Pos) {η : Dirs_dk κ χ} (hη : FreeEq_dk F χ η) (k : Fin L)
    (u : Matrix T d ℝ) (w w' : ∀ t', (F k).Y t') :
    ((F k).P₀ ((χ k.castSucc).map u, w) + (F k).P₁ ((χ k.castSucc).map u, w)) (η.1 k)
        + connExtend (η.2.1 : ConnIdx L → ℝ) k.castSucc 0
          • ((F k).V₀ ((χ k.castSucc).map u, w) + (F k).V₁ ((χ k.castSucc).map u, w))
            (dchi_dk (χ k.castSucc) u u)
      = ((F k).P₀ ((χ k.castSucc).map u, w') + (F k).P₁ ((χ k.castSucc).map u, w')) (η.1 k)
        + connExtend (η.2.1 : ConnIdx L → ℝ) k.castSucc 0
          • ((F k).V₀ ((χ k.castSucc).map u, w') + (F k).V₁ ((χ k.castSucc).map u, w'))
            (dchi_dk (χ k.castSucc) u u) := by
  refine separate_dk (Y := fun m => ∀ t', (F m).Y t')
    (fun m y => ((F m).P₀ ((χ m.castSucc).map u, y) + (F m).P₁ ((χ m.castSucc).map u, y)) (η.1 m)
      + connExtend (η.2.1 : ConnIdx L → ℝ) m.castSucc 0
        • ((F m).V₀ ((χ m.castSucc).map u, y) + (F m).V₁ ((χ m.castSucc).map u, y))
          (dchi_dk (χ m.castSucc) u u))
    (R := u * (η.2.2 : Matrix d d ℝ)) (fun y => ?_) 0 k w w'
  rw [← hη u y]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [conn_eq_zero_dk F hχ hη, zero_smul, Finset.sum_const_zero, add_zero, map_smul]

/-- **All `ξ_k` vanish.** Without normalization this is a condition on the directions. -/
private theorem conn_zero_eq_zero_dk (hχ : χ.Pos) {η : Dirs_dk κ χ} (hη : FreeEq_dk F χ η)
    (k : Fin L) : connExtend (η.2.1 : ConnIdx L → ℝ) k.castSucc 0 = 0 := by
  by_cases hN : χ = .none
  · rw [connExtend_of_le_dk _ (Fin.zero_le k.castSucc)]
    exact η.2.1.2.2 hN k.castSucc
  · have hNk : χ k.castSucc ≠ .none := mt (χ.get_eq_none_iff _).1 hN
    refine (F k).radial (η.1 k) _ fun v y y' => ?_
    -- both sides are analytic in `v`, and they agree at the values of the normalization of
    -- layer `k`
    have ha : ∀ y : ∀ t', (F k).Y t', AnalyticOnNhd ℝ (fun v : Matrix T d ℝ =>
        ((F k).P₀ (v, y) + (F k).P₁ (v, y)) (η.1 k)
          + connExtend (η.2.1 : ConnIdx L → ℝ) k.castSucc 0
            • ((F k).V₀ (v, y) + (F k).V₁ (v, y)) (radialDir v)) Set.univ := by
      intro y
      have hy : AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => (v, y)) Set.univ := fun v _ =>
        analyticAt_id.prod analyticAt_const
      have h1 : AnalyticOnNhd ℝ (fun v : Matrix T d ℝ =>
          ((F k).P₀ (v, y) + (F k).P₁ (v, y)) (η.1 k)) Set.univ := fun v hv =>
        (((F k).analytic_P₀ (η.1 k) _ (Set.mem_univ _)).comp_of_eq (hy v hv) rfl).fun_add
          (((F k).analytic_P₁ (η.1 k) _ (Set.mem_univ _)).comp_of_eq (hy v hv) rfl)
      have h2 : AnalyticOnNhd ℝ (fun v : Matrix T d ℝ =>
          ((F k).V₀ (v, y) + (F k).V₁ (v, y)) (radialDir v)) Set.univ :=
        analyticOnNhd_apply_dk (A := fun v => (F k).V₀ (v, y) + (F k).V₁ (v, y))
          (fun e v hv =>
            (((F k).analytic_V₀ e _ (Set.mem_univ _)).comp_of_eq (hy v hv) rfl).fun_add
              (((F k).analytic_V₁ e _ (Set.mem_univ _)).comp_of_eq (hy v hv) rfl))
          analytic_radialDir_dk
      exact fun v hv => (h1 v hv).fun_add (h2 v hv).fun_const_smul
    refine sub_eq_zero.1 (eq_zero_of_map_dk (hχ k.castSucc)
      (fun v hv => (ha y v hv).fun_sub (ha y' v hv)) (fun u => sub_eq_zero.2 ?_) v)
    have h3 := term_const_dk F hχ hη k u y y'
    rwa [dchi_self_dk (hχ k.castSucc) hNk] at h3

/-- The directions of layer `k` that move its output, at free numbers, by something that does not
depend on the numbers. -/
private def flat_dk (k : Fin L) : Submodule ℝ (κ k).Wt where
  carrier := {η | ∀ v y y', ((F k).P₀ (v, y) + (F k).P₁ (v, y)) η
    = ((F k).P₀ (v, y') + (F k).P₁ (v, y')) η}
  zero_mem' := fun v y y' => by rw [map_zero, map_zero]
  add_mem' := fun h h' v y y' => by rw [map_add, map_add, h v y y', h' v y y']
  smul_mem' := fun c η h v y y' => by rw [map_smul, map_smul, h v y y']

/-- Helper: the components of a solution at the layers are flat. -/
private theorem mem_flat_dk (hχ : χ.Pos) {η : Dirs_dk κ χ} (hη : FreeEq_dk F χ η) (k : Fin L) :
    η.1 k ∈ flat_dk F k := by
  intro v y y'
  have ha : ∀ y : ∀ t', (F k).Y t', AnalyticOnNhd ℝ (fun v : Matrix T d ℝ =>
      ((F k).P₀ (v, y) + (F k).P₁ (v, y)) (η.1 k)) Set.univ := fun y v _ =>
    (((F k).analytic_P₀ (η.1 k) _ (Set.mem_univ _)).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl).fun_add
      (((F k).analytic_P₁ (η.1 k) _ (Set.mem_univ _)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl)
  refine sub_eq_zero.1 (eq_zero_of_map_dk (hχ k.castSucc)
    (fun v hv => (ha y v hv).fun_sub (ha y' v hv)) (fun u => sub_eq_zero.2 ?_) v)
  have h1 := term_const_dk F hχ hη k u y y'
  rwa [conn_zero_eq_zero_dk F hχ hη k, zero_smul, zero_smul, add_zero, add_zero] at h1

/-- Helper: a solution at free numbers that does not move the layers is zero. -/
private theorem eq_zero_of_layers_dk (hχ : χ.Pos) {η : Dirs_dk κ χ} (hη : FreeEq_dk F χ η)
    (h0 : η.1 = 0) : η = 0 := by
  classical
  -- the connections do not move
  have h1 : ∀ k j : Fin (L + 1), connExtend (η.2.1 : ConnIdx L → ℝ) k j = 0 := by
    intro k j
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [connExtend_of_le_dk _ (Fin.le_last j)]
      exact η.2.1.2.1 j
    · exact Fin.cases (conn_zero_eq_zero_dk F hχ hη k) (conn_eq_zero_dk F hχ hη k) j
  have h2 : η.2.1 = 0 := by
    refine Subtype.ext (funext fun p => ?_)
    exact (connExtend_of_le_dk _ p.2).symm.trans (h1 _ _)
  -- so `u Ξ'' = 0` for all `u`
  have h3 : ∀ u : Matrix T d ℝ, u * (η.2.2 : Matrix d d ℝ) = 0 := by
    intro u
    rw [← hη u 0]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [h1, h0, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, map_zero]
  have h4 : η.2.2 = 0 := by
    refine Subtype.ext (funext fun i => ?_)
    have h5 := congrFun (h3 (rowEmb_dk t (Pi.single i (1 : ℝ)))) t
    rw [Matrix.mul_apply_eq_vecMul, rowEmb_self_dk, Matrix.single_one_vecMul] at h5
    exact h5
  exact Prod.ext h0 (Prod.ext h2 h4)

/-- **The count for free numbers:** the solutions of (14) at free numbers form a space of dimension
at most the sum of the layer symmetries. -/
private theorem finrank_free_le_dk (hχ : χ.Pos) {B : Set (Matrix T d ℝ)} (hB : IsOpen B)
    (hBne : B.Nonempty) :
    Module.finrank ℝ (⨅ p : (B ×ˢ (Set.univ : Set (Nums_dk F)) :
      Set (Matrix T d ℝ × Nums_dk F)), LinearMap.ker (phi₀_dk F χ p + ∑ k, phi_dk F χ k p) :
        Submodule ℝ (Dirs_dk κ χ)) ≤ ∑ k, sym k := by
  let K : Submodule ℝ (Dirs_dk κ χ) := ⨅ p : (B ×ˢ (Set.univ : Set (Nums_dk F)) :
      Set (Matrix T d ℝ × Nums_dk F)), LinearMap.ker (phi₀_dk F χ p + ∑ k, phi_dk F χ k p)
  have hK : ∀ η : K, FreeEq_dk F χ (η : Dirs_dk κ χ) := fun η =>
    freeEq_of_mem_dk F hχ hB hBne η.2
  -- the components at the layers, an injective map into the flat directions of the layers
  let l : K →ₗ[ℝ] (∀ k, flat_dk F k) :=
    { toFun := fun η k => ⟨(η : Dirs_dk κ χ).1 k, mem_flat_dk F hχ (hK η) k⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hl : Function.Injective l := by
    intro η η' h
    have h1 : ((η - η' : K) : Dirs_dk κ χ).1 = 0 :=
      funext fun k => sub_eq_zero.2 (congrArg Subtype.val (congrFun h k))
    exact Subtype.ext (sub_eq_zero.1 (eq_zero_of_layers_dk F hχ (hK (η - η')) h1))
  calc Module.finrank ℝ K ≤ Module.finrank ℝ (∀ k, flat_dk F k) :=
      LinearMap.finrank_le_finrank_of_injective hl
    _ = ∑ k, Module.finrank ℝ (flat_dk F k) := Module.finrank_pi_fintype ℝ
    _ ≤ ∑ k, sym k := Finset.sum_le_sum fun k _ =>
      (F k).finrank_flat_le (flat_dk F k) fun _ h => h

end Count

end Helpers

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] {L : ℕ}

/-- **Lemma 12 after the step "Small writes":** there are weights of the layers at which the
solutions of equation (14) form a space of dimension at most the sum of the layer symmetries. -/
theorem exists_finrank_layerSolutions_le (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ))) :
    ∃ w : LayerWts κ, Module.finrank ℝ
      (layerSolutions (χ (Fin.last L)) (densePsi κ χ w)) ≤ ∑ ℓ, sym ℓ := by
  -- free forms of all layers for one row `e₀ ≠ 0`
  obtain ⟨i⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have he₀ : (fun _ : d => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h i)
  choose q hq using fun ℓ => hfree ℓ _ he₀
  let F := fun k => (hq k).some
  -- the numbers of all layers are free at the states of an open set `B`
  obtain ⟨B, hB, hBne, hBfree⟩ := exists_open_free_dk F hχ
  -- the count at free numbers, and Lemma 6
  obtain ⟨lam, -, hle⟩ := exists_scales_layerSolutions_dk F hχ hB hBfree
    (finrank_free_le_dk F hχ hB hBne)
  exact ⟨_, hle⟩

end HyperLatent
