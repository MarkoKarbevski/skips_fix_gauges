import HyperLatent.Manifold.Kernel
import HyperLatent.General.Ends
import HyperLatent.Networks.Families
import SkipsLean.EqualRows.FreeUnits
import SkipsLean.EqualRows.GenericUnits

/-!
# From free numbers to weights in mHC (Theorem 5, the step "Free variables")

Paper, Appendix D, proof of Theorem 5: "By Lemma 6 it suffices to show this for independent `u`,
`w_k`, `a_k` and `b_k`, for all `k`. For the gates we use group (c) with the columns of `φ̄^pre_k`
and `φ̄^post_k` […]. The rows `v_k = N(ā_k u)` satisfy the assumptions of the lemma, since
`ā_k > 0`."

* `gateNums`, `exists_freeOn_gateNums`: the gates of a layer at the scale `λ` are free numbers for
  some matrices `φ̄^pre`, `φ̄^post`.
* `exists_finrank_layerSolutions_mhc_le`: there are weights at which the solutions of `Ψ = 0` in the
  space of the directions that are left form a space of dimension at most the layer symmetries.

Every RMSNorm has its own constant: the layer `k` reads through `N` with the constant
`ε k.castSucc`, and its gates read the state through `N` with the constant `εg k`. So the matrices
`φ̄^pre`, `φ̄^post` are chosen for every layer, and the states at which the gates of all layers are
free form the intersection of the open sets of the single layers.

The steps: `Ψ` is analytic in a parameter (`AnalyticData_sca.psi`) and affine in the scales of the
layers (`psiFree_eq_sca`); at the scales `1` and at independent numbers its common kernel has at
most the dimension of the layer symmetries (`finrank_ker_psiFree_sca`). The scales of the layers are
chosen first, with the gates as further variables (`exists_scales_layers_sca`), then the scales of
the gates (`exists_scales_gates_sca`).
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [Fintype d] {n L : ℕ}

/-! ### The gates are free numbers -/

/-- Helper: **free numbers stay free when variables are forgotten:** let the states of `N` be the
values `π(x')` at states `x'` of the open set `N'`, let the numbers `w_λ(x')` be free at the states
in `N'`, and let `w_λ(π(x')) = e(w_λ(x'))` with a linear map `e` that is onto. Then the numbers
`w_λ(x)` are free at the states in `N`. -/
private theorem FreeOn.map_sca {X X' Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {N' : Set X'} {wf' : ℝ → X' → Y'}
    (h : FreeOn N' wf') (hN' : IsOpen N') {N : Set X} {wf : ℝ → X → Y} (π : X' →L[ℝ] X)
    (hπ : ∀ x ∈ N, ∃ x' ∈ N', π x' = x) (e : Y' →L[ℝ] Y) (he : Function.Surjective e)
    (hw : ∀ lam, ∀ x' ∈ N', e (wf' lam x') = wf lam (π x')) : FreeOn N wf := by
  rintro m O hO hON S ψ hψ hz a ha ⟨x, y⟩ hp
  choose y' hy' using fun i => he (y i)
  choose x' hx' hx using fun i => hπ (x i) (hON x hp.1 i)
  let l : (Fin m → X') →L[ℝ] (Fin m → X) := ContinuousLinearMap.pi fun i =>
    π.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => X') i)
  let l' : (Fin m → X') × (Fin m → Y') →L[ℝ] (Fin m → X) × (Fin m → Y) :=
    (l.comp (ContinuousLinearMap.fst ℝ _ _)).prod ((ContinuousLinearMap.pi fun i => e.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Y') i)).comp
        (ContinuousLinearMap.snd ℝ _ _))
  -- the tuples of states of `N'` over the tuples of `O`
  let O' : Set (Fin m → X') := {h' | (∀ i, h' i ∈ N') ∧ l h' ∈ O}
  have hO' : IsOpen O' := by
    have h1 : IsOpen {h' : Fin m → X' | ∀ i, h' i ∈ N'} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => hN'.preimage (continuous_apply i)
    exact h1.inter (hO.preimage l.continuous)
  have h1 := h m O' hO' (fun h' hh i => hh.1 i) S (fun b p => ψ b (l' p))
    (fun b hb p hp => (hψ b hb (l' p) ⟨hp.1.2, trivial⟩).comp_of_eq (l'.analyticAt p) rfl)
    (fun h' hh => (hz (l h') hh.2).mono fun lam hlam => ?_) a ha (x', y')
    ⟨⟨hx', (funext hx : l x' = x) ▸ hp.1⟩, trivial⟩
  · have h2 : l' (x', y') = (x, y) := Prod.ext (funext hx) (funext hy')
    rwa [h2] at h1
  · have h2 : ∀ b, ψ b (l' (h', fun i => wf' lam (h' i)))
        = ψ b (l h', fun i => wf lam (l h' i)) := fun b =>
      congrArg (ψ b) (Prod.ext rfl (funext fun i => hw lam (h' i) (hh.1 i)))
    simp only [h2]
    exact hlam

/-- Helper: positive real numbers that are linearly independent over `ℚ`. -/
private theorem exists_pos_independent_sca (hid : Type) [Fintype hid] :
    ∃ r : hid → ℝ, (∀ j, 0 < r j) ∧ LinearIndependent ℚ r := by
  have hop : IsOpen {c : Unit → hid → ℝ | ∀ j, 0 < c () j} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
      ((continuous_apply j).comp (continuous_apply ()))
  obtain ⟨c, hc, hpos⟩ := (MeasureTheory.Measure.dense_of_ae
    (Skips.ae_linearIndependent_columns (d := Unit) (hid := hid) (by simp))).exists_mem_open hop
    ⟨fun _ _ => 1, fun _ => one_pos⟩
  let l : (Unit → ℝ) →ₗ[ℚ] ℝ := LinearMap.proj ()
  exact ⟨fun j => c () j, hpos, LinearIndependent.map' hc l
    (LinearMap.ker_eq_bot.2 fun x y h => funext fun _ => h)⟩

omit [Fintype d] in
/-- Helper: the states whose rows have a scalar product above `δ` with a fixed row, for some of the
coordinates, form an open set. -/
private theorem isOpen_reads_sca {ι : Type} [Fintype ι] [Fintype d] (k : ι → d) (e : ι → ℝ)
    (δ : ℝ) : IsOpen {x : Matrix T d ℝ | ∀ t, δ < (fun i => x t (k i)) ⬝ᵥ e} := by
  simp only [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun t => isOpen_lt continuous_const ?_
  refine continuous_finsetSum _ fun i _ => ?_
  have h : Continuous fun x : Matrix T d ℝ => x t (k i) := by fun_prop
  exact h.mul continuous_const

/-- Helper: the sigmoids `σ(λ r_j x_t e₀^⊤)`, for all tokens `t`, are free numbers at the states `x`
with `x_t e₀^⊤ > δ` for all `t`, if the positive numbers `r_j` are linearly independent over `ℚ`.
The authors' library has this for at least two coordinates and one token: add one of each. -/
private theorem freeOn_sigmoid_sca {hid : Type} [Fintype hid] [Nonempty hid] {r : hid → ℝ}
    (hr : ∀ j, 0 < r j) (hli : LinearIndependent ℚ r) {e₀ : d → ℝ} (he₀ : e₀ ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) : FreeOn {x : Matrix T d ℝ | ∀ t, δ < x t ⬝ᵥ e₀}
      fun lam x => (fun t j => Real.sigmoid (lam * (r j * (x t ⬝ᵥ e₀))) : T → hid → ℝ) := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 he₀
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min r
  have hee : 0 < e₀ ⬝ᵥ e₀ := (Finset.sum_nonneg fun i _ => mul_self_nonneg (e₀ i)).lt_of_ne'
    fun h => he₀ (dotProduct_self_eq_zero.1 h)
  -- the columns `(0; r_j e₀)` of the larger layer
  let c : Matrix (Option d) hid ℝ := Matrix.of fun i j => r j * i.elim 0 e₀
  have hc : LinearIndependent ℚ fun j : hid => fun i : Option d => c i j := by
    let l : (Option d → ℝ) →ₗ[ℚ] ℝ :=
      { toFun := fun x => x (some i₀) * (e₀ i₀)⁻¹
        map_add' := fun x y => add_mul _ _ _
        map_smul' := fun a x => smul_mul_assoc a (x (some i₀)) _ }
    refine LinearIndependent.of_comp l ?_
    have h1 : (l ∘ fun j : hid => fun i : Option d => c i j) = r := funext fun j => by
      show r j * e₀ i₀ * (e₀ i₀)⁻¹ = r j
      exact mul_inv_cancel_right₀ hi₀ _
    rwa [h1]
  have hread : ∀ (x : Matrix (Option T) (Option d) ℝ) t j,
      (x * c) t j = r j * ((fun i => x t (some i)) ⬝ᵥ e₀) := by
    intro x t j
    rw [Matrix.mul_apply, Fintype.sum_option, dotProduct, Finset.mul_sum]
    show x t none * (r j * 0) + ∑ i, x t (some i) * (r j * e₀ i) = _
    rw [mul_zero, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the states of the larger layer
  let N' : Set (Matrix (Option T) (Option d) ℝ) :=
    {x | ∀ t, δ < (fun i => x t (some i)) ⬝ᵥ e₀}
  have hN' : IsOpen N' := isOpen_reads_sca some e₀ δ
  have : Nontrivial (Matrix (Option T) (Option d) ℝ) :=
    inferInstanceAs (Nontrivial (Option T → Option d → ℝ))
  have hcard : 2 ≤ Fintype.card (Option d) := by
    have : 0 < Fintype.card d := Fintype.card_pos_iff.2 ⟨i₀⟩
    rw [Fintype.card_option]
    omega
  have hfree := freeOn_of_freeFamily (N := N') isOpen_univ Set.univ_nonempty fun B hB hBN =>
    Skips.freeFamily_sigmoid false hcard c hc B hB
      (fun x hx t h0 => by
        have h1 : δ < (fun i => x t (some i)) ⬝ᵥ e₀ := hBN hx t
        have h2 : (fun i => x t (some i)) = 0 := funext fun i => congrFun h0 (some i)
        rw [h2, zero_dotProduct] at h1
        exact absurd h1 (not_lt.2 hδ.le))
      (r j₀ * δ) (mul_pos (hr j₀) hδ)
      (fun x hx t j => (mul_le_mul (hj₀ j) (hBN hx t).le hδ.le (hr j).le).trans_eq
        (hread x t j).symm) Set.univ isOpen_univ isPreconnected_univ trivial
  -- forget the token and the coordinate that were added
  let π : Matrix (Option T) (Option d) ℝ →ₗ[ℝ] Matrix T d ℝ :=
    { toFun := fun x => Matrix.of fun t i => x (some t) (some i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e : Matrix (Option T) hid ℝ →ₗ[ℝ] T → hid → ℝ :=
    { toFun := fun y t j => y (some t) j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine hfree.map_sca hN' (LinearMap.toContinuousLinearMap π) (fun x hx => ?_)
    (LinearMap.toContinuousLinearMap e) (fun y => ⟨fun t => t.elim 0 y, rfl⟩)
    fun lam x _ => funext fun t => funext fun j => ?_
  · refine ⟨Matrix.of fun t i => i.elim 0 fun i =>
      t.elim (2 * δ / (e₀ ⬝ᵥ e₀) * e₀ i) fun t => x t i, fun t => ?_, rfl⟩
    cases t with
    | some t => exact hx t
    | none =>
      show δ < ((2 * δ / (e₀ ⬝ᵥ e₀)) • e₀) ⬝ᵥ e₀
      rw [smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hee.ne']
      linarith
  · show (1 + Real.exp (-(lam * (x * c) (some t) j)))⁻¹ = _
    rw [hread]
    rfl

/-- The gates `a = σ(v (λ p))` and `b = 2 σ(v (λ q))` of all tokens, at the scale `λ`. -/
noncomputable def gateNums (p q : Matrix d (Fin n) ℝ) (lam : ℝ) (v : Matrix T d ℝ) :
    (T → Fin n → ℝ) × (T → Fin n → ℝ) :=
  (fun t i => Real.sigmoid ((v * (lam • p)) t i), fun t i => 2 * Real.sigmoid ((v * (lam • q)) t i))

/-- **Lemma 6 (Free variables) for the gates, group (c):** there are matrices `p`, `q` for which the
gates are free near the states whose rows are positive multiples of `e₀`. -/
theorem exists_freeOn_gateNums {e₀ : d → ℝ} (he₀ : e₀ ≠ 0) (n : ℕ) :
    ∃ p q : Matrix d (Fin n) ℝ, ∀ c : T → ℝ, (∀ t, 0 < c t) →
      ∃ N ∈ 𝓝 (Matrix.of fun t => c t • e₀ : Matrix T d ℝ), FreeOn N (gateNums p q) := by
  -- one stream more, so that there are gates
  obtain ⟨r, hr, hli⟩ := exists_pos_independent_sca (Fin (n + 1) ⊕ Fin (n + 1))
  have hee : 0 < e₀ ⬝ᵥ e₀ := (Finset.sum_nonneg fun i _ => mul_self_nonneg (e₀ i)).lt_of_ne'
    fun h => he₀ (dotProduct_self_eq_zero.1 h)
  refine ⟨Matrix.of fun i j => r (.inl j.castSucc) * e₀ i,
    Matrix.of fun i j => r (.inr j.castSucc) * e₀ i, fun c hc => ?_⟩
  -- a lower bound for the numbers `c_t ‖e₀‖²`
  obtain ⟨δ, hδ, hδc⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ t, δ < c t * (e₀ ⬝ᵥ e₀) := by
    rcases isEmpty_or_nonempty T with hT | hT
    · exact ⟨1, one_pos, fun t => isEmptyElim t⟩
    · obtain ⟨t₀, ht₀⟩ := Finite.exists_min c
      refine ⟨c t₀ * (e₀ ⬝ᵥ e₀) / 2, half_pos (mul_pos (hc t₀) hee), fun t => ?_⟩
      exact (half_lt_self (mul_pos (hc t₀) hee)).trans_le
        (mul_le_mul_of_nonneg_right (ht₀ t) hee.le)
  have hopen : IsOpen {x : Matrix T d ℝ | ∀ t, δ < x t ⬝ᵥ e₀} := isOpen_reads_sca id e₀ δ
  refine ⟨{x | ∀ t, δ < x t ⬝ᵥ e₀}, hopen.mem_nhds fun t => ?_, ?_⟩
  · show δ < (c t • e₀) ⬝ᵥ e₀
    rw [smul_dotProduct]
    exact hδc t
  · -- the gates `b` are twice the sigmoids
    let e : (T → Fin (n + 1) ⊕ Fin (n + 1) → ℝ) →ₗ[ℝ] (T → Fin n → ℝ) × (T → Fin n → ℝ) :=
      { toFun := fun y => (fun t i => y t (.inl i.castSucc), fun t i => 2 * y t (.inr i.castSucc))
        map_add' := fun x y => Prod.ext rfl (funext fun t => funext fun i => mul_add _ _ _)
        map_smul' := fun a x => Prod.ext rfl (funext fun t => funext fun i =>
          mul_left_comm _ _ _) }
    have hread : ∀ (x : Matrix T d ℝ) (s : Fin n → ℝ) (lam : ℝ) t i,
        (x * (lam • (Matrix.of fun i j => s j * e₀ i : Matrix d (Fin n) ℝ))) t i
          = lam * (s i * (x t ⬝ᵥ e₀)) := by
      intro x s lam t i
      rw [Matrix.mul_apply, dotProduct, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      show x t j * (lam * (s i * e₀ j)) = _
      ring
    refine (freeOn_sigmoid_sca hr hli he₀ hδ).map_sca hopen (ContinuousLinearMap.id ℝ _)
      (fun x hx => ⟨x, hx, rfl⟩) (LinearMap.toContinuousLinearMap e) (fun y => ?_)
      fun lam x _ => ?_
    · refine ⟨fun t => Sum.elim (Fin.lastCases 0 (y.1 t)) (Fin.lastCases 0 fun i => y.2 t i / 2),
        Prod.ext (funext fun t => funext fun i => ?_) (funext fun t => funext fun i => ?_)⟩
      · show Fin.lastCases (motive := fun _ => ℝ) 0 (y.1 t) i.castSucc = _
        rw [Fin.lastCases_castSucc]
      · show 2 * Fin.lastCases (motive := fun _ => ℝ) 0 (fun i => y.2 t i / 2) i.castSucc = _
        rw [Fin.lastCases_castSucc]
        ring
    · refine Prod.ext (funext fun t => funext fun i => ?_) (funext fun t => funext fun i => ?_)
      · exact congrArg Real.sigmoid (hread x (fun j => r (.inl j.castSucc)) lam t i).symm
      · exact congrArg (2 * Real.sigmoid ·) (hread x (fun j => r (.inr j.castSucc)) lam t i).symm

/-! ### The first-order quantities are analytic -/

section Analytic

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Helper: linear maps `A(z)` that are analytic at every vector, applied to an analytic vector
`r(z)`. -/
private theorem analyticAt_apply_sca {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] {A : Z → E →ₗ[ℝ] F} {z₀ : Z}
    (hA : ∀ e, AnalyticAt ℝ (fun z => A z e) z₀) {r : Z → E} (hr : AnalyticAt ℝ r z₀) :
    AnalyticAt ℝ (fun z => A z (r z)) z₀ := by
  let b := Module.finBasis ℝ E
  -- the expansion of `r(z)` in a basis
  have h1 : (fun z => A z (r z)) = fun z => ∑ i, b.repr (r z) i • A z (b i) := by
    funext z
    conv_lhs => rw [← b.sum_repr (r z)]
    simp only [map_sum, map_smul]
  rw [h1]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have h2 : AnalyticAt ℝ (fun z => b.repr (r z) i) z₀ :=
    ((LinearMap.toContinuousLinearMap (b.coord i)).analyticAt _).comp_of_eq hr rfl
  exact h2.fun_smul (hA (b i))

/-- Helper: the derivative of an analytic map is analytic, at an analytic point and direction. -/
private theorem analyticAt_fderiv_sca {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [CompleteSpace F] {f : E → F}
    (hf : AnalyticOnNhd ℝ f Set.univ) {r s : Z → E} {z₀ : Z} (hr : AnalyticAt ℝ r z₀)
    (hs : AnalyticAt ℝ s z₀) : AnalyticAt ℝ (fun z => fderiv ℝ f (r z) (s z)) z₀ :=
  analyticAt_apply_sca (A := fun z => (fderiv ℝ f (r z)).toLinearMap)
    (fun e => ((ContinuousLinearMap.apply ℝ F e).analyticAt _).comp_of_eq
      ((hf.fderiv _ (Set.mem_univ _)).comp_of_eq hr rfl) rfl) hs

/-- Helper: a matrix is analytic if its entries are. -/
private theorem analyticAt_matrix_sca {p q : Type*} [Fintype p] [Fintype q] {f : Z → Matrix p q ℝ}
    {z₀ : Z} (h : ∀ i j, AnalyticAt ℝ (fun z => f z i j) z₀) : AnalyticAt ℝ f z₀ :=
  AnalyticAt.pi fun i => AnalyticAt.pi fun j => h i j

/-- Helper: the entries of an analytic matrix are analytic. -/
private theorem analyticAt_entry_sca {p q : Type*} [Fintype p] [Fintype q] {f : Z → Matrix p q ℝ}
    {z₀ : Z} (h : AnalyticAt ℝ f z₀) (i : p) (j : q) : AnalyticAt ℝ (fun z => f z i j) z₀ :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h i) j

/-- Helper: `√` is analytic at a positive number. -/
private theorem analyticAt_sqrt_sca {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (Real.exp ∘ fun y => Real.log y * (1 / 2)) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  show Real.exp (Real.log y * (1 / 2)) = Real.sqrt y
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

omit [Fintype T] in
/-- Helper: the factor `ς(u_t)^{-1/2}` is analytic. -/
private theorem analyticAt_rmsFactor_sca {ε : ℝ} (hε : 0 < ε) {u : Z → Matrix T d ℝ} {z₀ : Z}
    (hu : ∀ t j, AnalyticAt ℝ (fun z => u z t j) z₀) (t : T) :
    AnalyticAt ℝ (fun z => rmsFactor ε (u z) t) z₀ := by
  have h0 : 0 < (u z₀ t ⬝ᵥ u z₀ t) / (Fintype.card d : ℝ) + ε :=
    add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
      (Nat.cast_nonneg _)) hε
  have h1 : AnalyticAt ℝ (fun z => (∑ j, u z t j * u z t j) / (Fintype.card d : ℝ) + ε) z₀ :=
    ((Finset.analyticAt_fun_sum _ fun j _ => (hu t j).fun_mul (hu t j)).div_const).fun_add
      analyticAt_const
  have h2 := (analyticAt_sqrt_sca h0).comp_of_eq h1 rfl
  exact h2.fun_inv (Real.sqrt_pos.2 h0).ne'

/-- Helper: the entries of a product of matrices are analytic. -/
private theorem analyticAt_mul_sca {p q r : Type*} [Fintype q] {f : Z → Matrix p q ℝ}
    {g : Z → Matrix q r ℝ} {z₀ : Z} (hf : ∀ i j, AnalyticAt ℝ (fun z => f z i j) z₀)
    (hg : ∀ i j, AnalyticAt ℝ (fun z => g z i j) z₀) (i : p) (j : r) :
    AnalyticAt ℝ (fun z => (f z * g z) i j) z₀ := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hf i k).fun_mul (hg k j)

/-- Helper: the entries of `N(u)` are analytic. -/
private theorem analyticAt_rmsNorm_sca {ε : ℝ} (hε : 0 < ε) {u : Z → Matrix T d ℝ} {z₀ : Z}
    (hu : ∀ t j, AnalyticAt ℝ (fun z => u z t j) z₀) (t : T) (j : d) :
    AnalyticAt ℝ (fun z => Skips.rmsNorm ε (u z) t j) z₀ :=
  analyticAt_entry_sca ((Skips.analyticOnNhd_rmsNorm hε _ (Set.mem_univ _)).comp_of_eq
    (analyticAt_matrix_sca hu) rfl) t j

/-- Helper: the change of the numbers of a gate is analytic. -/
private theorem analyticAt_gateDir_sca {c : Type} {ε : ℝ} (hε : 0 < ε) {u : Z → Matrix T d ℝ}
    {Δ : Z → Fin n → Matrix T d ℝ} {z₀ : Z} (hu : ∀ t j, AnalyticAt ℝ (fun z => u z t j) z₀)
    (hΔ : ∀ i t j, AnalyticAt ℝ (fun z => Δ z i t j) z₀) (φd : Matrix (Fin n × d) c ℝ)
    (βd : c → ℝ) (t : T) (e : c) :
    AnalyticAt ℝ (fun z => FirstOrder.gateDir ε (u z) (Δ z) φd βd t e) z₀ := by
  have h1 := analyticAt_mul_sca (g := fun _ => blockSum φd) (analyticAt_rmsNorm_sca hε hu)
    (fun _ _ => analyticAt_const) t e
  have h2 := analyticAt_mul_sca (f := fun z => stackRows (Δ z)) (g := fun _ => blockDiff φd)
    (fun t p => hΔ p.1 t p.2) (fun _ _ => analyticAt_const) t e
  exact (h1.fun_add analyticAt_const).fun_add ((analyticAt_rmsFactor_sca hε hu t).fun_mul h2)

variable {κ : Fin L → LayerSpec T d}

/-- **First-order quantities `D(z)` and states `u(z)` that depend analytically on a parameter `z`,**
near `z₀`: the entries of the state, of the gates, the logits and the outputs are analytic, and so
are the derivatives of the layers at every fixed direction. -/
private structure AnalyticData_sca (D : Z → FirstOrder κ n) (u : Z → Matrix T d ℝ) (z₀ : Z) :
    Prop where
  u : ∀ t j, AnalyticAt ℝ (fun z => u z t j) z₀
  a : ∀ k t i, AnalyticAt ℝ (fun z => (D z).a k t i) z₀
  b : ∀ k t i, AnalyticAt ℝ (fun z => (D z).b k t i) z₀
  Ω : ∀ k t r m, AnalyticAt ℝ (fun z => (D z).Ω k t r m) z₀
  o : ∀ k t j, AnalyticAt ℝ (fun z => (D z).o k t j) z₀
  P : ∀ k η, AnalyticAt ℝ (fun z => (D z).P k η) z₀
  V : ∀ k p, AnalyticAt ℝ (fun z => (D z).V k p) z₀

namespace AnalyticData_sca

variable {D : Z → FirstOrder κ n} {u : Z → Matrix T d ℝ} {z₀ : Z} (h : AnalyticData_sca D u z₀)
include h

/-- Helper: the mixing matrices `𝒮(Ω_k)` are analytic. -/
private theorem mix (k : Fin L) (t : T) (i m : Fin n) :
    AnalyticAt ℝ (fun z => sinkhorn ((D z).Ω k t) i m) z₀ :=
  analyticAt_entry_sca ((analyticOnNhd_sinkhorn _ (Set.mem_univ _)).comp_of_eq
    (analyticAt_matrix_sca (h.Ω k t)) rfl) i m

/-- Helper: `Δ_ℓ` is analytic. -/
private theorem delta (ℓ : Fin (L + 1)) :
    ∀ i t j, AnalyticAt ℝ (fun z => (D z).delta ℓ i t j) z₀ := by
  induction ℓ using Fin.induction with
  | zero => exact fun i t j => analyticAt_const
  | succ k ih =>
    intro i t j
    have h1 : AnalyticAt ℝ (fun z => ∑ m, sinkhorn ((D z).Ω k t) i m
        * (D z).delta k.castSucc m t j + (D z).b k t i * (D z).o k t j) z₀ :=
      (Finset.analyticAt_fun_sum _ fun m _ => (h.mix k t i m).fun_mul (ih m t j)).fun_add
        ((h.b k t i).fun_mul (h.o k t j))
    exact h1

variable {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) (ζ : Fin L → GateIn n d)
include hεg

/-- Helper: `Ȧ_k` is analytic. -/
private theorem mixDir (k : Fin L) (t : T) (i m : Fin n) :
    AnalyticAt ℝ (fun z => (D z).mixDir εg (u z) ζ k t i m) z₀ := by
  have h1 : ∀ r m, AnalyticAt ℝ (fun z => (Matrix.of fun r m => FirstOrder.gateDir (εg k) (u z)
      ((D z).delta k.castSucc) (ζ k).2.2.1 (fun e => (ζ k).2.2.2.1 e.1 e.2) t (r, m) :
      Matrix (Fin n) (Fin n) ℝ) r m) z₀ := fun r m =>
    analyticAt_gateDir_sca (hεg k) h.u (h.delta k.castSucc) (ζ k).2.2.1
      (fun e => (ζ k).2.2.2.1 e.1 e.2) t (r, m)
  exact analyticAt_entry_sca (analyticAt_fderiv_sca analyticOnNhd_sinkhorn
    (analyticAt_matrix_sca (h.Ω k t)) (analyticAt_matrix_sca h1)) i m

/-- Helper: `Γ_ℓ` is analytic. -/
private theorem gamma (ℓ : Fin (L + 1)) :
    ∀ i t j, AnalyticAt ℝ (fun z => (D z).gamma εg (u z) ζ ℓ i t j) z₀ := by
  induction ℓ using Fin.induction with
  | zero => exact fun i t j => analyticAt_const
  | succ k ih =>
    intro i t j
    have h1 : AnalyticAt ℝ (fun z => ∑ m, sinkhorn ((D z).Ω k t) i m
        * (D z).gamma εg (u z) ζ k.castSucc m t j
        + ∑ m, (D z).mixDir εg (u z) ζ k t i m * (D z).delta k.castSucc m t j) z₀ :=
      (Finset.analyticAt_fun_sum _ fun m _ => (h.mix k t i m).fun_mul (ih m t j)).fun_add
        (Finset.analyticAt_fun_sum _ fun m _ =>
          (h.mixDir hεg ζ k t i m).fun_mul (h.delta _ m t j))
    exact h1

/-- Helper: the change `ȧ_k` is analytic. -/
private theorem readDir (k : Fin L) (t : T) (i : Fin n) :
    AnalyticAt ℝ (fun z => (D z).readDir εg (u z) ζ k t i) z₀ :=
  ((h.a k t i).fun_mul (analyticAt_const.fun_sub (h.a k t i))).fun_mul
    (analyticAt_gateDir_sca (hεg k) h.u (h.delta _) _ _ t i)

/-- Helper: the change `ḃ_k` is analytic. -/
private theorem writeDir (k : Fin L) (t : T) (i : Fin n) :
    AnalyticAt ℝ (fun z => (D z).writeDir εg (u z) ζ k t i) z₀ :=
  ((h.b k t i).fun_mul (analyticAt_const.fun_sub (h.b k t i).div_const)).fun_mul
    (analyticAt_gateDir_sca (hεg k) h.u (h.delta _) _ _ t i)

/-- Helper: the change of what the layer `k` reads is analytic. -/
private theorem inputDir (k : Fin L) (t : T) (j : d) :
    AnalyticAt ℝ (fun z => (D z).inputDir εg (u z) ζ k t j) z₀ := by
  have h1 : AnalyticAt ℝ (fun z => (∑ i, (D z).readDir εg (u z) ζ k t i) * u z t j) z₀ :=
    (Finset.analyticAt_fun_sum _ fun i _ => h.readDir hεg ζ k t i).fun_mul (h.u t j)
  have h2 : AnalyticAt ℝ (fun z => ∑ i, (D z).a k t i
      * (D z).gamma εg (u z) ζ k.castSucc i t j) z₀ :=
    Finset.analyticAt_fun_sum _ fun i _ => (h.a k t i).fun_mul (h.gamma hεg ζ _ i t j)
  exact h1.fun_add h2

omit hεg in
/-- Helper: the combination `ā_k u` that the layer `k` reads is analytic. -/
private theorem scaled (k : Fin L) :
    AnalyticAt ℝ (fun z => scaleRows (fun t => ∑ i, (D z).a k t i) (u z)) z₀ := by
  refine analyticAt_matrix_sca fun t j => ?_
  have h1 : AnalyticAt ℝ (fun z => (∑ i, (D z).a k t i) * u z t j) z₀ :=
    (Finset.analyticAt_fun_sum _ fun i _ => h.a k t i).fun_mul (h.u t j)
  exact h1

/-- **`Ψ` is analytic in the parameter,** at every direction. -/
private theorem psi {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (η : LayerWts κ × (Fin L → GateIn n d)) :
    AnalyticAt ℝ (fun z => (D z).psi (.rms ε) εg (u z) η) z₀ := by
  have key : ∀ k t j, AnalyticAt ℝ (fun z => (D z).psiLayer (.rms ε) εg (u z) k η t j) z₀ := by
    intro k t j
    have h1 : AnalyticAt ℝ (fun z => fderiv ℝ
        (Skips.rmsNorm (ε k.castSucc) : Matrix T d ℝ → Matrix T d ℝ)
        (scaleRows (fun t => ∑ i, (D z).a k t i) (u z)) ((D z).inputDir εg (u z) η.2 k)) z₀ :=
      analyticAt_fderiv_sca (Skips.analyticOnNhd_rmsNorm (hε k.castSucc)) (h.scaled k)
        (analyticAt_matrix_sca (h.inputDir hεg η.2 k))
    have h2 := analyticAt_entry_sca ((h.P k (η.1 k)).fun_add (analyticAt_apply_sca (h.V k) h1)) t j
    have h3 : AnalyticAt ℝ (fun z => ∑ i, (D z).b k t i) z₀ :=
      Finset.analyticAt_fun_sum _ fun i _ => h.b k t i
    have h4 : AnalyticAt ℝ (fun z => ∑ i, (D z).writeDir εg (u z) η.2 k t i) z₀ :=
      Finset.analyticAt_fun_sum _ fun i _ => h.writeDir hεg η.2 k t i
    exact (h3.fun_mul h2).fun_add (h4.fun_mul (h.o k t j))
  have h1 : AnalyticAt ℝ (fun z => ∑ k, (D z).psiLayer (.rms ε) εg (u z) k η) z₀ :=
    Finset.analyticAt_fun_sum _ fun k _ => analyticAt_matrix_sca (key k)
  exact h1

end AnalyticData_sca

end Analytic

/-! ### `Ψ` at free numbers -/

/-- Helper: an analytic function on a normed space that vanishes on a nonempty open set vanishes. -/
private theorem eq_zero_of_open_sca {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : AnalyticOnNhd ℝ f Set.univ)
    {O : Set E} (hO : IsOpen O) {x₀ : E} (hx₀ : x₀ ∈ O) (h : ∀ x ∈ O, f x = 0) (x : E) : f x = 0 :=
  hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ x₀)
    (Filter.eventually_of_mem (hO.mem_nhds hx₀) h) (Set.mem_univ x)

section FreeNumbers

variable [DecidableEq T] {κ : Fin L → LayerSpec T d} {q : LayerWts κ} {t : T} {e₀ : d → ℝ}
  {sym : Fin L → ℕ} (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k))

omit [DecidableEq T] in
/-- Helper: the input `N(ā u)` of a layer is analytic in the gates and the state. -/
private theorem analyticAt_layerInput_sca {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ε : ℝ} (hε : 0 < ε) {a : Z → T → Fin n → ℝ} {u : Z → Matrix T d ℝ} {z₀ : Z}
    (ha : ∀ t i, AnalyticAt ℝ (fun z => a z t i) z₀)
    (hu : ∀ t j, AnalyticAt ℝ (fun z => u z t j) z₀) :
    AnalyticAt ℝ (fun z => layerInput (.rms ε) (a z) (u z)) z₀ := by
  have h1 : AnalyticAt ℝ (fun z => scaleRows (fun t => ∑ i, a z t i) (u z)) z₀ := by
    refine analyticAt_matrix_sca fun t j => ?_
    have h2 : AnalyticAt ℝ (fun z => (∑ i, a z t i) * u z t j) z₀ :=
      (Finset.analyticAt_fun_sum _ fun i _ => ha t i).fun_mul (hu t j)
    exact h2
  exact (Skips.analyticOnNhd_rmsNorm hε _ (Set.mem_univ _)).comp_of_eq h1 rfl

/-- Helper: the first-order quantities at free numbers are analytic in the state and the numbers. -/
private theorem analyticData_free_sca {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) (lam : Fin L → ℝ)
    {u : Z → Matrix T d ℝ} {y : Z → FreeNums F n} {z₀ : Z}
    (hu : AnalyticAt ℝ u z₀) (hy : ∀ k, AnalyticAt ℝ (fun z => y z k) z₀) :
    AnalyticData_sca (fun z => freeData F (.rms ε) εg φ lam (u z) (y z)) u z₀ := by
  have ha : ∀ k t i, AnalyticAt ℝ (fun z => (y z k).1.1 t i) z₀ := fun k =>
    analyticAt_entry_sca (analyticAt_fst.comp_of_eq (analyticAt_fst.comp_of_eq (hy k) rfl) rfl)
  have hb : ∀ k t i, AnalyticAt ℝ (fun z => (y z k).1.2 t i) z₀ := fun k =>
    analyticAt_entry_sca (analyticAt_snd.comp_of_eq (analyticAt_fst.comp_of_eq (hy k) rfl) rfl)
  have hu' := analyticAt_entry_sca hu
  -- the input and the numbers of the layer `k`
  have hv : ∀ k, AnalyticAt ℝ
      (fun z => (layerInput (.rms (ε k.castSucc)) (y z k).1.1 (u z), (y z k).2)) z₀ := fun k =>
    (analyticAt_layerInput_sca (hε k.castSucc) (ha k) hu').prod
      (analyticAt_snd.comp_of_eq (hy k) rfl)
  refine ⟨hu', ha, hb, fun k t r m => ?_, fun k => ?_, fun k η => ?_, fun k p => ?_⟩
  · exact analyticAt_mul_sca (g := fun _ => φ k) (analyticAt_rmsNorm_sca (hεg k) hu')
      (fun _ _ => analyticAt_const) t (r, m)
  · exact analyticAt_entry_sca (((F k).analytic_o _ (Set.mem_univ _)).comp_of_eq (hv k) rfl)
  · have h0 := ((F k).analytic_P₀ η _ (Set.mem_univ _)).comp_of_eq (hv k) rfl
    have h1 := ((F k).analytic_P₁ η _ (Set.mem_univ _)).comp_of_eq (hv k) rfl
    exact h0.fun_add (h1.fun_const_smul (c := lam k))
  · have h0 := ((F k).analytic_V₀ p _ (Set.mem_univ _)).comp_of_eq (hv k) rfl
    have h1 := ((F k).analytic_V₁ p _ (Set.mem_univ _)).comp_of_eq (hv k) rfl
    exact h0.fun_add (h1.fun_const_smul (c := lam k))

/-- The map `Ψ(u)` at free numbers and at the scales `lam`, on the directions that are left. -/
private noncomputable def psiFree_sca (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ)
    (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) (lam : Fin L → ℝ) (u : Matrix T d ℝ)
    (y : FreeNums F n) :
    (LayerWts κ × ∀ ℓ : Fin L, layerGateDirs n d ℓ) →ₗ[ℝ] Matrix T d ℝ :=
  (freeData F (.rms ε) εg φ lam u y).psi (.rms ε) εg u ∘ₗ gateIncl κ n

/-- Helper: `Ψ` at free numbers is analytic in the state and the numbers. -/
private theorem analyticAt_psiFree_sca {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) (lam : Fin L → ℝ)
    {u : Z → Matrix T d ℝ} {y : Z → FreeNums F n} {z₀ : Z}
    (hu : AnalyticAt ℝ u z₀) (hy : ∀ k, AnalyticAt ℝ (fun z => y z k) z₀)
    (η : LayerWts κ × ∀ ℓ : Fin L, layerGateDirs n d ℓ) :
    AnalyticAt ℝ (fun z => psiFree_sca F ε εg φ lam (u z) (y z) η) z₀ :=
  (analyticData_free_sca F hε hεg φ lam hu hy).psi hεg hε (gateIncl κ n η)

/-- Helper: **`Ψ` is affine in the scales:** the term `Ψ_k` contains the scale `λ_k` in the factor
`P₀ + λ_k P₁` and `V₀ + λ_k V₁`, and `Δ` and `Γ` contain no scales. -/
private theorem psiFree_eq_sca (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ)
    (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) (lam : Fin L → ℝ) (u : Matrix T d ℝ)
    (y : FreeNums F n) :
    psiFree_sca F ε εg φ lam u y = psiFree_sca F ε εg φ 0 u y
      + ∑ k, lam k • (psiFree_sca F ε εg φ (Pi.single k 1) u y - psiFree_sca F ε εg φ 0 u y) := by
  refine LinearMap.ext fun η' => ?_
  obtain ⟨η, hη⟩ : ∃ η, gateIncl κ n η' = η := ⟨_, rfl⟩
  -- the factor of the scale of the layer `k`
  let B : Fin L → Matrix T d ℝ := fun k => Matrix.of fun t j => (∑ i, (y k).1.2 t i)
    * ((F k).P₁ (layerInput (.rms (ε k.castSucc)) (y k).1.1 u, (y k).2) (η.1 k)
      + (F k).V₁ (layerInput (.rms (ε k.castSucc)) (y k).1.1 u, (y k).2)
        (fderiv ℝ (Normalization.rms (ε k.castSucc)).map (scaleRows (fun t => ∑ i, (y k).1.1 t i) u)
          ((freeData F (.rms ε) εg φ 0 u y).inputDir εg u η.2 k))) t j
  have h1 : ∀ (lam : Fin L → ℝ) k, (freeData F (.rms ε) εg φ lam u y).psiLayer (.rms ε) εg u k η
      = (freeData F (.rms ε) εg φ 0 u y).psiLayer (.rms ε) εg u k η + lam k • B k := by
    intro lam k
    ext t j
    have h2 : (freeData F (.rms ε) εg φ lam u y).inputDir εg u η.2 k
        = (freeData F (.rms ε) εg φ 0 u y).inputDir εg u η.2 k := rfl
    have h3 : (freeData F (.rms ε) εg φ lam u y).writeDir εg u η.2 k
        = (freeData F (.rms ε) εg φ 0 u y).writeDir εg u η.2 k := rfl
    simp only [FirstOrder.psiLayer, h2, h3, B]
    simp only [freeData, HiddenNorm.get, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring
  have h4 : ∀ lam, psiFree_sca F ε εg φ lam u y η'
      = psiFree_sca F ε εg φ 0 u y η' + ∑ k, lam k • B k := by
    intro lam
    show ∑ k, (freeData F (.rms ε) εg φ lam u y).psiLayer (.rms ε) εg u k (gateIncl κ n η')
      = ∑ k, (freeData F (.rms ε) εg φ 0 u y).psiLayer (.rms ε) εg u k (gateIncl κ n η') + _
    rw [hη, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => h1 lam k
  have h5 : ∀ k, ∑ j, (Pi.single k 1 : Fin L → ℝ) j • B j = B k := by
    intro k
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
      (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, one_smul]
  rw [h4, LinearMap.add_apply, LinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [LinearMap.smul_apply, LinearMap.sub_apply, h4 (Pi.single k 1), h5, add_sub_cancel_left]

/-- **The common kernel of `Ψ` at free numbers,** over any nonempty open set of states and numbers:
its dimension is at most the sum of the layer symmetries. By analyticity `Ψ` vanishes everywhere,
so no connection parameter moves, and every layer moves along its symmetries only. -/
private theorem finrank_ker_psiFree_sca (hn : 1 ≤ n) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ}
    (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    {f : d → ℝ} (hf : f ≠ 0) {η η' : Fin n → ℝ} (hη : ∑ r, η r = 0) (hη' : ∑ m, η' m = 0)
    (h3 : 3 ≤ n → (∀ r, η r ≠ 0) ∧ ∑ r, (η r)⁻¹ ≠ 0 ∧ Function.Injective η')
    {U : Set (Matrix T d ℝ × FreeNums F n)} (hU : IsOpen U) (hUne : U.Nonempty) :
    Module.finrank ℝ (⨅ p : U, LinearMap.ker (psiFree_sca F ε εg (fun _ => resPoint f η η') 1
      (p : Matrix T d ℝ × FreeNums F n).1 (p : Matrix T d ℝ × FreeNums F n).2) :
        Submodule ℝ (LayerWts κ × ∀ ℓ : Fin L, layerGateDirs n d ℓ)) ≤ ∑ k, sym k := by
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℝ (LayerWts κ × ∀ ℓ : Fin L, layerGateDirs n d ℓ),
    K = ⨅ p : U, LinearMap.ker (psiFree_sca F ε εg (fun _ => resPoint f η η') 1
      (p : Matrix T d ℝ × FreeNums F n).1 (p : Matrix T d ℝ × FreeNums F n).2) := ⟨_, rfl⟩
  rw [← hK]
  -- `Ψ` vanishes at all states and numbers
  have h1 : ∀ x ∈ K, ∀ u y, psiFree_sca F ε εg (fun _ => resPoint f η η') 1 u y x = 0 := by
    intro x hx u y
    have h2 : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × FreeNums F n =>
        psiFree_sca F ε εg (fun _ => resPoint f η η') 1 p.1 p.2 x) Set.univ := fun p _ =>
      analyticAt_psiFree_sca F hε hεg _ 1 (u := fun p : Matrix T d ℝ × FreeNums F n => p.1)
        (y := fun p => p.2) analyticAt_fst (fun k => analyticAt_pi_iff.1 analyticAt_snd k) x
    obtain ⟨p₀, hp₀⟩ := hUne
    refine eq_zero_of_open_sca h2 hU hp₀ (fun p hp => ?_) (u, y)
    rw [hK] at hx
    exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx ⟨p, hp⟩)
  have h4 : ∀ x ∈ K, x.2 = 0 ∧ ∀ k v (y : ∀ t', (F k).Y t'),
      ((F k).P₀ (v, y) + (F k).P₁ (v, y)) (x.1 k) = 0 := fun x hx =>
    eq_zero_of_psi_freeData F hn hε hεg hf hη hη' h3 x.1 x.2 (h1 x hx)
  -- the directions of the layer `k` that do not move it
  let W : ∀ k, Submodule ℝ (κ k).Wt := fun k =>
    ⨅ p : Matrix T d ℝ × ∀ t', (F k).Y t', LinearMap.ker ((F k).P₀ p + (F k).P₁ p)
  have hW : ∀ k, Module.finrank ℝ (W k) ≤ sym k := fun k => by
    refine (F k).finrank_flat_le (W k) fun η hη v y y' => ?_
    have h5 := fun p => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hη p)
    rw [h5, h5]
  let l : K →ₗ[ℝ] ∀ k, W k := LinearMap.pi fun k =>
    ((LinearMap.proj k ∘ₗ LinearMap.fst ℝ (LayerWts κ) _) ∘ₗ K.subtype).codRestrict (W k)
      fun x => (Submodule.mem_iInf _).2 fun p => LinearMap.mem_ker.2 ((h4 x x.2).2 k p.1 p.2)
  have hl : Function.Injective l := (injective_iff_map_eq_zero _).2 fun x hx => by
    refine Subtype.ext (Prod.ext (funext fun k => ?_) (h4 x x.2).1)
    exact congrArg Subtype.val (congrFun hx k)
  calc Module.finrank ℝ K ≤ Module.finrank ℝ (∀ k, W k) :=
        LinearMap.finrank_le_finrank_of_injective hl
    _ = ∑ k, Module.finrank ℝ (W k) := Module.finrank_pi_fintype ℝ
    _ ≤ ∑ k, sym k := Finset.sum_le_sum fun k _ => hW k

end FreeNumbers

/-! ### The numbers of the layers and the gates as functions of the state -/

/-- Helper: **a local inverse of `N`:** near a value `N(h)` there is an analytic map `M` with
`M(N(h)) = h` and `N(M(v)) = v`, by the inverse function theorem. -/
private theorem exists_inverse_rms_sca {ε : ℝ} (hε : 0 < ε) (h : Matrix T d ℝ) :
    ∃ M : Matrix T d ℝ → Matrix T d ℝ, AnalyticAt ℝ M (Skips.rmsNorm ε h) ∧
      M (Skips.rmsNorm ε h) = h ∧ ∀ᶠ v in 𝓝 (Skips.rmsNorm ε h), Skips.rmsNorm ε (M v) = v := by
  classical
  have hN := Skips.analyticOnNhd_rmsNorm (T := T) (d := d) hε h (Set.mem_univ _)
  let e : Matrix T d ℝ ≃L[ℝ] Matrix T d ℝ := (LinearEquiv.ofInjectiveEndo
    (fderiv ℝ (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) h).toLinearMap
    (Skips.injective_fderiv_rmsNorm hε h)).toContinuousLinearEquiv
  have he : (e : Matrix T d ℝ →L[ℝ] Matrix T d ℝ)
      = fderiv ℝ (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) h :=
    ContinuousLinearMap.ext fun _ => rfl
  have hc : ContDiffAt ℝ ⊤ (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) h := hN.contDiffAt
  have hd : HasFDerivAt (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ)
      (e : Matrix T d ℝ →L[ℝ] Matrix T d ℝ) h := by
    rw [he]
    exact hN.differentiableAt.hasFDerivAt
  exact ⟨hc.localInverse hd (by decide), (hc.to_localInverse hd (by decide)).analyticAt,
    hc.localInverse_apply_image hd (by decide),
    (hc.hasStrictFDerivAt hd (by decide)).eventually_right_inverse⟩

/-- Helper: **the states `N(α(z) u)` that the layers read,** with positive factors `α(z)_t` of the
rows that depend on further variables `z`: numbers that are free at the states in `N₀` are free in
`(u, z)`. -/
private theorem FreeOn.comp_rms_sca {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ε : ℝ} (hε : 0 < ε) {N₀ : Set (Matrix T d ℝ)}
    {wf : ℝ → Matrix T d ℝ → Y} (h : FreeOn N₀ wf) (α : Z → T → ℝ) :
    FreeOn {p : Matrix T d ℝ × Z | (∀ t, 0 < α p.2 t) ∧
      Skips.rmsNorm ε (scaleRows (α p.2) p.1) ∈ N₀}
      fun lam p => wf lam (Skips.rmsNorm ε (scaleRows (α p.2) p.1)) := by
  refine h.comp (fun p => Skips.rmsNorm ε (scaleRows (α p.2) p.1)) (fun p hp => hp.2)
    fun p hp => ?_
  have hα : ∀ t, α p.2 t ≠ 0 := fun t => (hp.1 t).ne'
  -- the local inverse is `v ↦ α⁻¹ M(v)`, with the local inverse `M` of `N`
  obtain ⟨M, hMa, hM1, hM2⟩ := exists_inverse_rms_sca hε (scaleRows (α p.2) p.1)
  refine ⟨fun v => scaleRows (fun t => (α p.2 t)⁻¹) (M v), analyticAt_matrix_sca fun t j => ?_,
    funext fun t => ?_, hM2.mono fun v hv => ?_⟩
  · have h1 : AnalyticAt ℝ (fun v => (α p.2 t)⁻¹ * M v t j)
        (Skips.rmsNorm ε (scaleRows (α p.2) p.1)) :=
      analyticAt_const.fun_mul (analyticAt_entry_sca hMa t j)
    exact h1
  · show (α p.2 t)⁻¹ • M (Skips.rmsNorm ε (scaleRows (α p.2) p.1)) t = p.1 t
    rw [hM1]
    show (α p.2 t)⁻¹ • α p.2 t • p.1 t = p.1 t
    rw [smul_smul, inv_mul_cancel₀ (hα t), one_smul]
  · have h1 : scaleRows (α p.2) (scaleRows (fun t => (α p.2 t)⁻¹) (M v)) = M v :=
      funext fun t => by
        show α p.2 t • (α p.2 t)⁻¹ • M v t = M v t
        rw [smul_smul, mul_inv_cancel₀ (hα t), one_smul]
    show Skips.rmsNorm ε (scaleRows (α p.2) (scaleRows (fun t => (α p.2 t)⁻¹) (M v))) = v
    rw [h1, hv]

omit [Fintype T] in
/-- Helper: the rows of `N(c e₀)`, with `c > 0`, are a positive multiple of `e₀`. -/
private theorem exists_rms_const_sca {ε : ℝ} (hε : 0 < ε) (e₀ : d → ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ Skips.rmsNorm ε (Matrix.of fun _ => c • e₀ : Matrix T d ℝ)
      = Matrix.of fun _ => c' • e₀ := by
  have h0 : 0 < ((c • e₀) ⬝ᵥ (c • e₀)) / (Fintype.card d : ℝ) + ε :=
    add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
      (Nat.cast_nonneg _)) hε
  refine ⟨_, mul_pos (inv_pos.2 (Real.sqrt_pos.2 h0)) hc, funext fun t => ?_⟩
  exact smul_smul (Real.sqrt (((c • e₀) ⬝ᵥ (c • e₀)) / (Fintype.card d : ℝ) + ε))⁻¹ c e₀

/-- Helper: **the gates of a layer are free numbers of the state** near the state with all rows
`e₀`, for some matrices `p`, `q`; `εg` is the constant of the layer. -/
private theorem exists_open_gates_sca {εg : ℝ} (hεg : 0 < εg) {e₀ : d → ℝ} (he₀ : e₀ ≠ 0) (n : ℕ) :
    ∃ p q : Matrix d (Fin n) ℝ, ∃ B : Set (Matrix T d ℝ), IsOpen B ∧
      (Matrix.of fun _ => e₀ : Matrix T d ℝ) ∈ B ∧
      FreeOn B fun lam u => gateNums p q lam (Skips.rmsNorm εg u) := by
  obtain ⟨p, q, hpq⟩ := exists_freeOn_gateNums (T := T) he₀ n
  obtain ⟨c, hc, hce⟩ := exists_rms_const_sca (T := T) hεg e₀ one_pos
  obtain ⟨N₀, hN₀, hfree⟩ := hpq (fun _ => c) fun _ => hc
  have hcont : Continuous (Skips.rmsNorm εg : Matrix T d ℝ → Matrix T d ℝ) :=
    continuousOn_univ.1 (Skips.analyticOnNhd_rmsNorm hεg).continuousOn
  have hone : ∀ u : Matrix T d ℝ, scaleRows (fun _ => (1 : ℝ)) u = u := fun u =>
    funext fun t => one_smul ℝ (u t)
  have hB : IsOpen ((Skips.rmsNorm εg : Matrix T d ℝ → Matrix T d ℝ) ⁻¹' interior N₀) :=
    isOpen_interior.preimage hcont
  refine ⟨p, q, _, hB, ?_, ?_⟩
  · show Skips.rmsNorm εg (Matrix.of fun _ => e₀ : Matrix T d ℝ) ∈ interior N₀
    rw [one_smul] at hce
    rw [hce]
    exact mem_interior_iff_mem_nhds.2 hN₀
  · -- the factors `α = 1`, without further variables
    have h1 := FreeOn.comp_rms_sca (Z := Unit) hεg (hfree.mono interior_subset)
      fun _ _ => (1 : ℝ)
    simp only [hone] at h1
    have h2 := hB.preimage (ContinuousLinearMap.fst ℝ (Matrix T d ℝ) Unit).continuous
    have h3 : {p : Matrix T d ℝ × Unit | (∀ _ : T, (0 : ℝ) < 1)
        ∧ Skips.rmsNorm εg p.1 ∈ interior N₀}
        = ContinuousLinearMap.fst ℝ (Matrix T d ℝ) Unit ⁻¹'
          ((Skips.rmsNorm εg : Matrix T d ℝ → Matrix T d ℝ) ⁻¹' interior N₀) :=
      Set.ext fun p => ⟨fun hp => hp.2, fun hp => ⟨fun _ => one_pos, hp⟩⟩
    rw [h3] at h1
    exact h1.map_sca h2 (ContinuousLinearMap.fst ℝ (Matrix T d ℝ) Unit)
      (fun u hu => ⟨(u, 0), hu, rfl⟩) (ContinuousLinearMap.id ℝ _) (fun y => ⟨y, rfl⟩)
      fun _ _ _ => rfl

/-! ### The choice of the scales -/

section Scales

variable [DecidableEq T] {κ : Fin L → LayerSpec T d} {q : LayerWts κ} {t : T} {e₀ : d → ℝ}
  {sym : Fin L → ℕ} (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k))

/-- The gates of all layers. -/
private abbrev Gates_sca (T : Type) (n L : ℕ) : Type :=
  Fin L → (T → Fin n → ℝ) × (T → Fin n → ℝ)

/-- The free numbers with the gates `ab` and with the numbers that the layers have at the scales
`lam`, when all streams are `u`. -/
private noncomputable def layerNums_sca (ε : Fin (L + 1) → ℝ) (lam : Fin L → ℝ) (u : Matrix T d ℝ)
    (ab : Gates_sca T n L) : FreeNums F n :=
  fun k => (ab k, (F k).num (lam k) (layerInput (.rms (ε k.castSucc)) (ab k).1 u))

/-- Helper: the numbers of a layer at a scale are analytic in the state and the gates. -/
private theorem analyticAt_num_sca {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (k : Fin L) {lam : ℝ}
    (hlam : 0 < lam) (p : Matrix T d ℝ × Gates_sca T n L) :
    AnalyticAt ℝ (fun p : Matrix T d ℝ × Gates_sca T n L =>
      (F k).num lam (layerInput (.rms (ε k.castSucc)) (p.2 k).1 p.1)) p := by
  have h1 : AnalyticAt ℝ (fun p : Matrix T d ℝ × Gates_sca T n L => (p.2 k).1) p :=
    analyticAt_fst.comp_of_eq (analyticAt_pi_iff.1 analyticAt_snd k) rfl
  exact ((F k).analytic_num lam hlam _ (Set.mem_univ _)).comp_of_eq
    (analyticAt_layerInput_sca (hε k.castSucc) (analyticAt_entry_sca h1)
      (analyticAt_entry_sca analyticAt_fst))
    rfl

/-- **The scales of the layers,** with the gates as further variables. The numbers of the layer `k`
are free near the state with all rows `e₀` and the gates `1`, as `ā_k > 0` there. -/
private theorem exists_scales_layers_sca (hn : 1 ≤ n) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ}
    (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    {f : d → ℝ} (hf : f ≠ 0) {η η' : Fin n → ℝ} (hη : ∑ r, η r = 0) (hη' : ∑ m, η' m = 0)
    (h3 : 3 ≤ n → (∀ r, η r ≠ 0) ∧ ∑ r, (η r)⁻¹ ≠ 0 ∧ Function.Injective η')
    {B : Set (Matrix T d ℝ)} (hB : IsOpen B) (hB₀ : (Matrix.of fun _ => e₀ : Matrix T d ℝ) ∈ B) :
    ∃ lam : Fin L → ℝ, (∀ k, 0 < lam k) ∧ Module.finrank ℝ
      (⨅ p : (B ×ˢ (Set.univ : Set (Gates_sca T n L)) : Set (Matrix T d ℝ × Gates_sca T n L)),
        LinearMap.ker (psiFree_sca F ε εg (fun _ => resPoint f η η') lam
          (p : Matrix T d ℝ × Gates_sca T n L).1 (layerNums_sca F ε lam
            (p : Matrix T d ℝ × Gates_sca T n L).1 (p : Matrix T d ℝ × Gates_sca T n L).2)) :
        Submodule ℝ (LayerWts κ × ∀ ℓ : Fin L, layerGateDirs n d ℓ)) ≤ ∑ k, sym k := by
  -- the numbers of the layer `k` are free near the input `N(n e₀)`, with its own RMSNorm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  choose c hc hce using fun k : Fin L =>
    exists_rms_const_sca (T := T) (hε k.castSucc) e₀ hn'
  choose N hN hfree using fun k => (F k).free (fun _ => c k) fun _ => hc k
  let BA : Set (Matrix T d ℝ × Gates_sca T n L) := {p | p.1 ∈ B ∧ ∀ k,
    (∀ t, 0 < ∑ i, (p.2 k).1 t i) ∧ layerInput (.rms (ε k.castSucc)) (p.2 k).1 p.1 ∈ interior (N k)}
  have ha : ∀ k (p : Matrix T d ℝ × Gates_sca T n L),
      AnalyticAt ℝ (fun p : Matrix T d ℝ × Gates_sca T n L => (p.2 k).1) p := fun k p =>
    analyticAt_fst.comp_of_eq (analyticAt_pi_iff.1 analyticAt_snd k) rfl
  have hBA : IsOpen BA := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    have h0 : AnalyticAt ℝ (fun p : Matrix T d ℝ × Gates_sca T n L => p.1) p := analyticAt_fst
    refine (h0.continuousAt.eventually (hB.mem_nhds hp.1)).and
      (eventually_all.2 fun k => (eventually_all.2 fun t => ?_).and ?_)
    · have h1 : AnalyticAt ℝ (fun p : Matrix T d ℝ × Gates_sca T n L => ∑ i, (p.2 k).1 t i) p :=
        Finset.analyticAt_fun_sum _ fun i _ => analyticAt_entry_sca (ha k p) t i
      exact h1.continuousAt.eventually (lt_mem_nhds ((hp.2 k).1 t))
    · exact (analyticAt_layerInput_sca (hε k.castSucc) (analyticAt_entry_sca (ha k p))
        (analyticAt_entry_sca analyticAt_fst)).continuousAt.eventually
        (isOpen_interior.mem_nhds (hp.2 k).2)
  have hBA₀ : ((Matrix.of fun _ => e₀, fun _ => (fun _ _ => 1, fun _ _ => 1)) :
      Matrix T d ℝ × Gates_sca T n L) ∈ BA := by
    have h1 : ∑ _i : Fin n, (1 : ℝ) = n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    refine ⟨hB₀, fun k => ⟨fun _ => ?_, ?_⟩⟩
    · show 0 < ∑ _i : Fin n, (1 : ℝ)
      rwa [h1]
    · show Skips.rmsNorm (ε k.castSucc)
        (Matrix.of fun _ => (∑ _i : Fin n, (1 : ℝ)) • e₀ : Matrix T d ℝ) ∈ _
      rw [h1, hce k]
      exact mem_interior_iff_mem_nhds.2 (hN k)
  have hfree' : ∀ k, FreeOn BA fun lam (p : Matrix T d ℝ × Gates_sca T n L) =>
      (F k).num lam (layerInput (.rms (ε k.castSucc)) (p.2 k).1 p.1) := fun k =>
    (((hfree k).mono interior_subset).comp_rms_sca (Z := Gates_sca T n L) (hε k.castSucc)
      fun ab t => ∑ i, (ab k).1 t i).mono fun p hp => hp.2 k
  -- the state and all numbers, with the gates as numbers
  let y : (Matrix T d ℝ × Gates_sca T n L) × (∀ k t', (F k).Y t') → FreeNums F n :=
    fun p k => (p.1.2 k, p.2 k)
  have hy : ∀ k p, AnalyticAt ℝ (fun p => y p k) p := fun k p =>
    AnalyticAt.prod (analyticAt_pi_iff.1 (analyticAt_snd.comp_of_eq analyticAt_fst rfl) k)
      (analyticAt_pi_iff.1 analyticAt_snd k)
  have hΦ : ∀ lam x p, AnalyticAt ℝ (fun p : (Matrix T d ℝ × Gates_sca T n L) ×
      (∀ k t', (F k).Y t') => psiFree_sca F ε εg (fun _ => resPoint f η η') lam p.1.1 (y p) x) p :=
    fun lam x p => analyticAt_psiFree_sca F hε hεg _ lam
      (u := fun p : (Matrix T d ℝ × Gates_sca T n L) × (∀ k t', (F k).Y t') => p.1.1)
      (analyticAt_fst.comp_of_eq analyticAt_fst rfl) (fun k => hy k p) x
  have key := exists_scales_linearMap (Yk := fun k => ∀ t', (F k).Y t')
    (V := LayerWts κ × ∀ ℓ : Fin L, layerGateDirs n d ℓ) (E := Matrix T d ℝ) hBA
    (fun k lam p => (F k).num lam (layerInput (.rms (ε k.castSucc)) (p.2 k).1 p.1)) hfree'
    (fun k lam hlam p _ => analyticAt_num_sca F hε k hlam p)
    (fun p => psiFree_sca F ε εg (fun _ => resPoint f η η') 0 p.1.1 (y p))
    (fun k p => psiFree_sca F ε εg (fun _ => resPoint f η η') (Pi.single k 1) p.1.1 (y p)
      - psiFree_sca F ε εg (fun _ => resPoint f η η') 0 p.1.1 (y p))
    (fun x p _ => hΦ 0 x p) (fun k x p _ => (hΦ _ x p).fun_sub (hΦ 0 x p)) (∑ k, sym k) ?_
  · -- at the numbers of the layers
    obtain ⟨lam, hpos, hle⟩ := key
    refine ⟨lam, hpos, (Submodule.finrank_mono (le_iInf fun h => ?_)).trans hle⟩
    refine (iInf_le _ ⟨(h : Matrix T d ℝ × Gates_sca T n L), h.2.1, trivial⟩).trans (le_of_eq ?_)
    exact congrArg LinearMap.ker (psiFree_eq_sca F ε εg _ lam _ _)
  · -- all scales `1`, all numbers independent
    let l : Matrix T d ℝ × FreeNums F n → Matrix T d ℝ × Gates_sca T n L :=
      fun p => (p.1, fun k => (p.2 k).1)
    have hl : Continuous l := by
      refine continuous_fst.prodMk (continuous_pi fun k => ?_)
      exact continuous_fst.comp ((continuous_apply k).comp continuous_snd)
    refine (Submodule.finrank_mono (le_iInf fun p => ?_)).trans
      (finrank_ker_psiFree_sca F hn hε hεg hf hη hη' h3 (U := l ⁻¹' BA) (hBA.preimage hl)
        ⟨(Matrix.of fun _ => e₀, fun _ => ((fun _ _ => 1, fun _ _ => 1), 0)), hBA₀⟩)
    refine (iInf_le _ ⟨(l p, fun k => ((p : Matrix T d ℝ × FreeNums F n).2 k).2), p.2,
      trivial⟩).trans (le_of_eq (congrArg LinearMap.ker ?_))
    have h1 := psiFree_eq_sca F ε εg (fun _ => resPoint f η η') 1
      (p : Matrix T d ℝ × FreeNums F n).1 (p : Matrix T d ℝ × FreeNums F n).2
    simp only [Pi.one_apply, one_smul] at h1
    exact h1.symm

end Scales

/-- Helper: the gates at a scale are analytic in the state. -/
private theorem analyticAt_gateNums_sca {εg : ℝ} (hεg : 0 < εg) (p q : Matrix d (Fin n) ℝ)
    (lam : ℝ) (u : Matrix T d ℝ) :
    AnalyticAt ℝ (fun u : Matrix T d ℝ => gateNums p q lam (Skips.rmsNorm εg u)) u := by
  have h1 : ∀ (r : Matrix d (Fin n) ℝ) t i, AnalyticAt ℝ (fun u : Matrix T d ℝ =>
      Real.sigmoid ((Skips.rmsNorm εg u * (lam • r)) t i)) u := fun r t i =>
    (analyticAt_mul_sca (f := fun u : Matrix T d ℝ => Skips.rmsNorm εg u) (g := fun _ => lam • r)
      (analyticAt_rmsNorm_sca hεg (analyticAt_entry_sca analyticAt_id))
      (fun _ _ => analyticAt_const) t i).sigmoid'
  exact (AnalyticAt.pi fun t => AnalyticAt.pi fun i => h1 p t i).prod
    (AnalyticAt.pi fun t => AnalyticAt.pi fun i => analyticAt_const.fun_mul (h1 q t i))

/-- **The scales of the gates:** if the gates of every layer `k`, with its constant `εg k` and its
matrices `p k`, `q k`, are free numbers of the states in the open set `B`, there are scales at which
linear maps that are analytic in the state and in the gates have a common kernel of at most the
dimension that they have for independent gates. -/
private theorem exists_scales_gates_sca {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) {p q : Fin L → Matrix d (Fin n) ℝ}
    {B : Set (Matrix T d ℝ)} (hB : IsOpen B)
    (hfree : ∀ k, FreeOn B fun lam u => gateNums (p k) (q k) lam (Skips.rmsNorm (εg k) u))
    (Φ : Matrix T d ℝ × Gates_sca T n L → V →ₗ[ℝ] E) (hΦ : ∀ x p, AnalyticAt ℝ (fun p => Φ p x) p)
    {r : ℕ} (hr : Module.finrank ℝ (⨅ p : (B ×ˢ (Set.univ : Set (Gates_sca T n L)) :
      Set (Matrix T d ℝ × Gates_sca T n L)), LinearMap.ker (Φ p) : Submodule ℝ V) ≤ r) :
    ∃ lam : Fin L → ℝ, (∀ k, 0 < lam k) ∧ Module.finrank ℝ (⨅ u : B, LinearMap.ker
      (Φ ((u : Matrix T d ℝ), fun k =>
        gateNums (p k) (q k) (lam k) (Skips.rmsNorm (εg k) (u : Matrix T d ℝ)))) :
        Submodule ℝ V) ≤ r := by
  have key := exists_scales_linearMap (ι := Fin L)
    (Yk := fun _ => (T → Fin n → ℝ) × (T → Fin n → ℝ)) (V := V) (E := E) hB
    (fun k lam u => gateNums (p k) (q k) lam (Skips.rmsNorm (εg k) u)) hfree
    (fun k lam _ u _ => analyticAt_gateNums_sca (hεg k) (p k) (q k) lam u) Φ (fun _ _ => 0)
    (fun x p _ => hΦ x p) (fun _ _ _ _ => analyticAt_const) r
    ((Submodule.finrank_mono (le_iInf fun p => (iInf_le _ p).trans (le_of_eq ?_))).trans hr)
  · obtain ⟨lam, hpos, hle⟩ := key
    refine ⟨lam, hpos, (Submodule.finrank_mono (le_iInf fun u => (iInf_le _ u).trans
      (le_of_eq ?_))).trans hle⟩
    simp only [smul_zero, Finset.sum_const_zero, add_zero]
  · simp only [Finset.sum_const_zero, add_zero]

omit [Fintype T] in
/-- Helper: `Ψ` depends on the first-order quantities only through the values of `P_k` at the
components of the direction. -/
private theorem psi_congr_sca {κ : Fin L → LayerSpec T d} {D D' : FirstOrder κ n}
    (ha : D.a = D'.a) (hb : D.b = D'.b) (hΩ : D.Ω = D'.Ω) (ho : D.o = D'.o) (hV : D.V = D'.V)
    {w w' : LayerWts κ} (hP : ∀ k, D.P k (w k) = D'.P k (w' k)) (χ : HiddenNorm L)
    (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d) :
    D.psi χ εg u (w, ζ) = D'.psi χ εg u (w', ζ) := by
  obtain ⟨a, b, Ω, o, P, V⟩ := D
  obtain ⟨a', b', Ω', o', P', V'⟩ := D'
  dsimp only at ha hb hΩ ho hV hP
  subst ha hb hΩ ho hV
  have h1 : ∀ k, FirstOrder.psiLayer ⟨a, b, Ω, o, P, V⟩ χ εg u k (w, ζ)
      = FirstOrder.psiLayer ⟨a, b, Ω, o, P', V⟩ χ εg u k (w', ζ) := fun k => by
    simp only [FirstOrder.psiLayer, hP k]
    rfl
  have h2 : ∑ k, FirstOrder.psiLayer ⟨a, b, Ω, o, P, V⟩ χ εg u k (w, ζ)
      = ∑ k, FirstOrder.psiLayer ⟨a, b, Ω, o, P', V⟩ χ εg u k (w', ζ) :=
    Finset.sum_congr rfl fun k _ => h1 k
  exact h2

/-- **`Ψ(u)` at the weights with the scales** `lam` of the layers and `mu` of the gates, along a
direction with the same scales, is `Ψ` at free numbers, taken at the numbers of the layers and the
gates. -/
private theorem psi_trueData_sca [DecidableEq T] {κ : Fin L → LayerSpec T d} {q : LayerWts κ}
    {t : T} {e₀ : d → ℝ} {sym : Fin L → ℕ} (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k))
    (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ) (φ : Fin L → Matrix d (Fin n × Fin n) ℝ)
    (p p' : Fin L → Matrix d (Fin n) ℝ)
    {lam : Fin L → ℝ} (hlam : ∀ k, 0 < lam k) (mu : Fin L → ℝ) (u : Matrix T d ℝ)
    (w : LayerWts κ) (ζ : ∀ ℓ : Fin L, layerGateDirs n d ℓ) :
    (trueData κ (.rms ε) εg (fun k => (F k).scale (lam k) (q k))
        (fun k => (mu k • p k, mu k • p' k, φ k)) u).psi (.rms ε) εg u
        (gateIncl κ n (fun k => (F k).scale (lam k) (w k), ζ))
      = psiFree_sca F ε εg φ lam u (layerNums_sca F ε lam u fun k =>
          gateNums (p k) (p' k) (mu k) (Skips.rmsNorm (εg k) u)) (w, ζ) := by
  -- the input of the layer `k` at the gates
  let v : Fin L → Matrix T d ℝ := fun k =>
    layerInput (.rms (ε k.castSucc)) (gateNums (p k) (p' k) (mu k) (Skips.rmsNorm (εg k) u)).1 u
  have ho : ∀ k, (κ k).out ((F k).scale (lam k) (q k)) (v k)
      = (F k).o (v k, (F k).num (lam k) (v k)) := fun k => (F k).out_eq (lam k) (hlam k) _
  have hV : ∀ k, (fderiv ℝ ((κ k).out ((F k).scale (lam k) (q k))) (v k)).toLinearMap
      = (F k).V₀ (v k, (F k).num (lam k) (v k))
        + lam k • (F k).V₁ (v k, (F k).num (lam k) (v k)) := fun k =>
    LinearMap.ext fun x => (F k).fderiv_input (lam k) (hlam k) _ x
  have hP : ∀ k, (fderiv ℝ (fun q' => (κ k).out q' (v k))
        ((F k).scale (lam k) (q k))).toLinearMap ((F k).scale (lam k) (w k))
      = ((F k).P₀ (v k, (F k).num (lam k) (v k))
        + lam k • (F k).P₁ (v k, (F k).num (lam k) (v k))) (w k) := fun k =>
    (F k).fderiv_weights (lam k) (hlam k) _ (w k)
  have key := psi_congr_sca (D := trueData κ (.rms ε) εg (fun k => (F k).scale (lam k) (q k))
      (fun k => (mu k • p k, mu k • p' k, φ k)) u)
    (D' := freeData F (.rms ε) εg φ lam u (layerNums_sca F ε lam u fun k =>
      gateNums (p k) (p' k) (mu k) (Skips.rmsNorm (εg k) u)))
    (w := fun k => (F k).scale (lam k) (w k)) (w' := w) rfl rfl rfl (funext ho) (funext hV) hP
    (.rms ε) εg u fun ℓ => (ζ ℓ : GateIn n d)
  exact key

/-! ### The theorem -/

/-- **The solutions of `Ψ = 0` at some weights:** if every layer has a free form at some weights,
for the same token `t`, there are weights of the layers and connection parameters at which the
solutions of `Ψ(u) = 0` for all `u`, among the directions that are left, form a space of dimension
at most the sum of the layer symmetries. Every hidden state has its own constant `ε ℓ` of
RMSNorm, and the gates of the layer `ℓ` have the constant `εg ℓ`. -/
theorem exists_finrank_layerSolutions_mhc_le [DecidableEq T] (κ : Fin L → LayerSpec T d)
    (sym : Fin L → ℕ) (hn : 1 ≤ n) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ}
    (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hd : 1 ≤ Fintype.card d) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ))) :
    ∃ (w : LayerWts κ) (g : Fin L → GateBar n d), Module.finrank ℝ
      (layerSolutions (.rms (ε (Fin.last L))) fun u =>
        (trueData κ (.rms ε) εg w g u).psi (.rms ε) εg u ∘ₗ gateIncl κ n) ≤ ∑ ℓ, sym ℓ := by
  obtain ⟨j₀⟩ : Nonempty d := Fintype.card_pos_iff.1 hd
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : d → ℝ, e₀ ≠ 0 := ⟨fun _ => 1, fun h => one_ne_zero (congrFun h j₀)⟩
  choose q hq using fun ℓ => hfree ℓ e₀ he₀
  let F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k) := fun k => (hq k).some
  obtain ⟨η, η', hη, hη', h3⟩ := exists_eta n
  -- the gates of the layer `k` are free on an open set `Bk k`, those of all layers on the
  -- intersection; all these sets contain the state with the rows `e₀`
  choose p p' Bk hBk hBk₀ hgates using fun k => exists_open_gates_sca (T := T) (hεg k) he₀ n
  have hB : IsOpen (⋂ k, Bk k) := isOpen_iInter_of_finite hBk
  have hB₀ : (Matrix.of fun _ => e₀ : Matrix T d ℝ) ∈ ⋂ k, Bk k := Set.mem_iInter.2 hBk₀
  -- the scales of the layers, then the scales of the gates
  obtain ⟨lam, hlam, hle⟩ := exists_scales_layers_sca F hn hε hεg he₀ hη hη' h3 hB hB₀
  obtain ⟨mu, -, hle'⟩ := exists_scales_gates_sca (V := LayerWts κ × ∀ ℓ : Fin L,
    layerGateDirs n d ℓ) (E := Matrix T d ℝ) hεg hB
    (fun k => (hgates k).mono (Set.iInter_subset Bk k))
    (fun x => psiFree_sca F ε εg (fun _ => resPoint e₀ η η') lam x.1
      (layerNums_sca F ε lam x.1 x.2))
    (fun η x => analyticAt_psiFree_sca F hε hεg _ lam
      (u := fun x : Matrix T d ℝ × Gates_sca T n L => x.1) analyticAt_fst
      (fun k => (analyticAt_pi_iff.1 analyticAt_snd k).prod
        (analyticAt_num_sca F hε k (hlam k) x)) η) hle
  refine ⟨fun k => (F k).scale (lam k) (q k),
    fun k => (mu k • p k, mu k • p' k, resPoint e₀ η η'), ?_⟩
  -- the directions with the scales of the layers are all directions
  let S₁ : LayerWts κ →ₗ[ℝ] LayerWts κ :=
    LinearMap.pi fun k => (F k).scale (lam k) ∘ₗ LinearMap.proj k
  have hS₁ : Function.Surjective S₁ := LinearMap.injective_iff_surjective.1 fun w w' h =>
    funext fun k => (F k).scale_injective (lam k) (hlam k) (congrFun h k)
  let S : (LayerWts κ × ∀ ℓ : Fin L, layerGateDirs n d ℓ) →ₗ[ℝ]
    LayerWts κ × ∀ ℓ : Fin L, layerGateDirs n d ℓ := S₁.prodMap LinearMap.id
  refine ((Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le S _)).trans hle'
  rintro ⟨w, ζ⟩ ⟨Ξ, hΞ, h⟩
  obtain ⟨w', rfl⟩ := hS₁ w
  refine ⟨(w', ζ), (Submodule.mem_iInf _).2 fun u => LinearMap.mem_ker.2 ?_, rfl⟩
  have h1 := h u
  rw [hΞ fun h0 => Normalization.noConfusion h0, Matrix.mul_zero] at h1
  exact (psi_trueData_sca F ε εg _ p p' hlam mu u w' ζ).symm.trans h1

end HyperLatent
