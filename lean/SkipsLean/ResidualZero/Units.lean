import SkipsLean.EqualRows.FreeFamily
import SkipsLean.EqualRows.FreeUnits
import SkipsLean.EqualRows.DataMlp

/-!
# Hidden units on the sphere

Weights of hidden units for which a direction that moves the output at every row `v` of the sphere
`‖v‖² = d` by a multiple of `v` is a direction of the symmetries of the units. The direction may
also move a matrix `M` that multiplies `v`: this is what an attention block contributes when all
tokens are equal. The read columns are `λ c_j` with a large `λ`. Near a row with `v c_j > 0` the
outputs of `tanh`, the sigmoids of SiLU and the values of `Φ` and `φ` are then free variables
(`EqualRows/FreeUnits.lean`, on one token), and an identity between polynomials in them separates
the hidden units.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

variable {d : Type*} [Fintype d] [DecidableEq d]

/-! ### Analyticity -/

/-- Helper: a family of linear maps on a finite-dimensional space is analytic if its values at each
vector are. -/
private theorem analyticOnNhd_clm_rz3 {Z V E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set Z} {F : Z → V →L[ℝ] E}
    (hF : ∀ ψ, AnalyticOnNhd ℝ (fun p => F p ψ) s) : AnalyticOnNhd ℝ F s := by
  -- `F p` is the sum of the `(coordinate i) • F p (b i)` over a basis `b`
  let b := Module.finBasis ℝ V
  let co : ∀ _ : Fin (Module.finrank ℝ V), V →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  have h1 : F = fun p => ∑ i, ContinuousLinearMap.smulRightL ℝ V E (co i) (F p (b i)) := by
    funext p
    ext ψ
    rw [_root_.sum_apply]
    conv_lhs => rw [← b.sum_repr ψ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  rw [h1]
  exact Finset.analyticOnNhd_fun_sum _ fun i _ p hp =>
    ((ContinuousLinearMap.smulRightL ℝ V E (co i)).analyticAt _).comp (hF (b i) p hp)

/-! ### Rows that are multiples of `v` -/

/-- Helper: the numbers `x_i v_k - x_k v_i`; they are `0` if `x` is a multiple of `v`. -/
private def mnL_rz3 (v : d → ℝ) : (d → ℝ) →ₗ[ℝ] d → d → ℝ where
  toFun x i k := x i * v k - x k * v i
  map_add' x y := by
    funext i k
    show (x i + y i) * v k - (x k + y k) * v i = (x i * v k - x k * v i) + (y i * v k - y k * v i)
    ring
  map_smul' r x := by
    funext i k
    show (r * x i) * v k - (r * x k) * v i = r * (x i * v k - x k * v i)
    ring

omit [Fintype d] [DecidableEq d] in
private theorem mnL_apply_rz3 (v x : d → ℝ) (i k : d) :
    mnL_rz3 v x i k = x i * v k - x k * v i := rfl

omit [Fintype d] [DecidableEq d] in
private theorem mnL_smul_self_rz3 (v : d → ℝ) (m : ℝ) : mnL_rz3 v (m • v) = 0 := by
  funext i k
  show (m * v i) * v k - (m * v k) * v i = 0
  ring

omit [DecidableEq d] in
/-- Helper: an analytic function that vanishes at the rows `N_0(h)` of an open set of `h` vanishes
on the whole sphere (`{x ≠ 0}` is connected, as `d ≥ 2`). -/
private theorem ext_sph_rz3 (hd : 2 ≤ Fintype.card d) {g : (d → ℝ) → ℝ}
    (hg : AnalyticOnNhd ℝ g Set.univ) {B : Set (Matrix Unit d ℝ)} (hB : IsOpen B)
    (hBn : B.Nonempty) (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (h : ∀ h ∈ B, g (chi0 true h ()) = 0)
    {v : d → ℝ} (hv : v ⬝ᵥ v = Fintype.card d) : g v = 0 := by
  have hdn : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hc : IsPreconnected ({0}ᶜ : Set (d → ℝ)) := by
    refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
    rw [rank_fun']
    exact_mod_cast hd
  have hv0 : v ≠ 0 := fun h => by
    rw [h, zero_dotProduct] at hv
    exact Fintype.card_ne_zero (Nat.cast_eq_zero.1 hv.symm)
  -- the hidden state with the row `x`
  let l : (d → ℝ) →L[ℝ] Matrix Unit d ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun x => Matrix.of fun _ => x, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  have h1 : AnalyticOnNhd ℝ (fun x => g (chi0 true (l x) ())) ({0}ᶜ : Set (d → ℝ)) := by
    intro x hx
    have h2 : AnalyticAt ℝ (fun x => chi0 true (l x)) x :=
      AnalyticAt.comp (g := chi0 true) (analyticAt_chi0_b7 true (l x) fun _ => hx) (l.analyticAt x)
    have h3 : AnalyticAt ℝ (fun x => chi0 true (l x) ()) x := analyticAt_pi_iff.1 h2 ()
    exact AnalyticAt.comp (g := g) (hg _ (Set.mem_univ _)) h3
  obtain ⟨h₀, hh₀⟩ := hBn
  have e₀ : l (h₀ ()) = h₀ := by ext t i; rfl
  have h2 := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (hB0 _ hh₀ ())
    (by
      have h3 : l ⁻¹' B ∈ nhds (h₀ ()) :=
        (hB.preimage l.continuous).mem_nhds (by show l (h₀ ()) ∈ B; rw [e₀]; exact hh₀)
      filter_upwards [h3] with y hy using h _ hy)
    (show v ∈ ({0}ᶜ : Set _) from hv0)
  have h3 : g (chi0 true (rowsEq Unit v) ()) = 0 := h2
  rw [chi0_rowsEq_b7 true hv] at h3
  exact h3

/-! ### The common part of the two theorems -/

section Core

variable {U : Type} [Fintype U] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Helper: the output `t C(v) ψ + ∑_j (D_j A_j(v) ψ + S_j B_j(v) ψ)`. -/
private def out_rz3 (C : (d → ℝ) → V →ₗ[ℝ] (d → ℝ)) (A B : U → (d → ℝ) → V →ₗ[ℝ] (d → ℝ))
    (v : d → ℝ) (t : ℝ) (D S : U → ℝ) : V →ₗ[ℝ] (d → ℝ) :=
  t • C v + ∑ j, (D j • A j v + S j • B j v)

omit [Fintype d] [DecidableEq d] in
private theorem out_apply_rz3 (C : (d → ℝ) → V →ₗ[ℝ] (d → ℝ))
    (A B : U → (d → ℝ) → V →ₗ[ℝ] (d → ℝ)) (v : d → ℝ) (t : ℝ) (D S : U → ℝ) (ψ : V) :
    out_rz3 C A B v t D S ψ = t • C v ψ + ∑ j, (D j • A j v ψ + S j • B j v ψ) := by
  simp [out_rz3, LinearMap.sum_apply]

omit [DecidableEq d] in
/-- **The common part:** the output of the units along the direction `ψ` is
`C(v) ψ + ∑_j (σ'(λ v c_j) A_j(v) ψ + σ(λ v c_j) B_j(v) ψ)`, where
`σ(λ m) = S₀ + λ m S₁` and `σ'(λ m) = D₀ + λ m D₁` with functions of a free family `w_λ`. If the
free variables separate the hidden units (`hsep`), then for some `λ` the output is a multiple of
`v` at all `v` of the sphere only if all `A_j(v) ψ` and `B_j(v) ψ` are. -/
private theorem core_rz3 (hd : 2 ≤ Fintype.card d) [FiniteDimensional ℝ V] {σ σ' : ℝ → ℝ}
    (c : Matrix d U ℝ) (hc : ∀ j, 0 < ((1 : d → ℝ) ᵥ* c) j)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (wf : ℝ → Matrix Unit U ℝ → Y)
    (hfree : ∀ B : Set (Matrix Unit d ℝ), IsOpen B → (∀ h ∈ B, ∀ t, h t ≠ 0) → ∀ δ : ℝ, 0 < δ →
      (∀ h ∈ B, ∀ t j, δ ≤ (chi0 true h * c) t j) →
        FreeFamily B Set.univ fun lam h => wf lam (chi0 true h * c))
    (D₀ D₁ S₀ S₁ : U → Y → ℝ) (hD₀ : ∀ j, AnalyticOnNhd ℝ (D₀ j) Set.univ)
    (hD₁ : ∀ j, AnalyticOnNhd ℝ (D₁ j) Set.univ) (hS₀ : ∀ j, AnalyticOnNhd ℝ (S₀ j) Set.univ)
    (hS₁ : ∀ j, AnalyticOnNhd ℝ (S₁ j) Set.univ)
    (hσ : ∀ lam m j, σ (lam * m () j) = S₀ j (wf lam m) + lam * (m () j * S₁ j (wf lam m)))
    (hσ' : ∀ lam m j, σ' (lam * m () j) = D₀ j (wf lam m) + lam * (m () j * D₁ j (wf lam m)))
    (hsep : ∀ m : U → ℝ, (∀ j, 0 < m j) → ∀ (κ : ℝ) (α β : U → ℝ),
      (∀ y, κ + ∑ j, ((D₀ j y + m j * D₁ j y) * α j + (S₀ j y + m j * S₁ j y) * β j) = 0) →
        ∀ j, α j = 0 ∧ β j = 0)
    (C : (d → ℝ) → V →ₗ[ℝ] (d → ℝ)) (A B : U → (d → ℝ) → V →ₗ[ℝ] (d → ℝ))
    (hC : ∀ ψ i, AnalyticOnNhd ℝ (fun v => C v ψ i) Set.univ)
    (hA : ∀ j ψ i, AnalyticOnNhd ℝ (fun v => A j v ψ i) Set.univ)
    (hB : ∀ j ψ i, AnalyticOnNhd ℝ (fun v => B j v ψ i) Set.univ) :
    ∃ lam : ℝ, ∀ ψ : V, (∀ v : d → ℝ, v ⬝ᵥ v = Fintype.card d → ∃ m : ℝ,
        C v ψ + ∑ j, (σ' (lam * (v ᵥ* c) j) • A j v ψ + σ (lam * (v ᵥ* c) j) • B j v ψ) = m • v) →
      ∀ v : d → ℝ, v ⬝ᵥ v = Fintype.card d → ∀ j i k,
        A j v ψ i * v k = A j v ψ k * v i ∧ B j v ψ i * v k = B j v ψ k * v i := by
  classical
  have hdn : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hv1 : (1 : d → ℝ) ⬝ᵥ 1 = Fintype.card d := by simp
  have hχ1 : chi0 true (rowsEq Unit (1 : d → ℝ)) = rowsEq Unit 1 := chi0_rowsEq_b7 true hv1
  -- an open set `Ω` of hidden states around the row `1`, at which `n c_j ≥ δ > 0`
  obtain ⟨δ, hδ, hδc⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j, δ < ((1 : d → ℝ) ᵥ* c) j := by
    have h1 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ j, δ < ((1 : d → ℝ) ᵥ* c) j :=
      Filter.eventually_all.2 fun j => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hc j))
    obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  have hN1 : ∀ᶠ h in nhds (rowsEq Unit (1 : d → ℝ)), ∀ t, h t ≠ 0 :=
    Filter.eventually_all.2 fun t =>
      (continuous_apply t).continuousAt.eventually_ne (y := (0 : d → ℝ)) one_ne_zero
  have hN2 : ∀ᶠ h in nhds (rowsEq Unit (1 : d → ℝ)), ∀ t j, δ ≤ (chi0 true h * c) t j := by
    refine Filter.eventually_all.2 fun t => Filter.eventually_all.2 fun j => ?_
    have h1 : Continuous fun n : Matrix Unit d ℝ => (n * c) t j := by
      show Continuous fun n : Matrix Unit d ℝ => ∑ i, n t i * c i j
      fun_prop
    have h2 : ContinuousAt (fun h => (chi0 true h * c) t j) (rowsEq Unit (1 : d → ℝ)) :=
      ContinuousAt.comp (f := chi0 true) (g := fun n : Matrix Unit d ℝ => (n * c) t j)
        h1.continuousAt (analyticAt_chi0_b7 true _ fun _ => one_ne_zero).continuousAt
    have h3 : δ < (chi0 true (rowsEq Unit (1 : d → ℝ)) * c) t j := by rw [hχ1]; exact hδc j
    exact (h2.eventually (lt_mem_nhds h3)).mono fun h hh => hh.le
  obtain ⟨ρ, hρ, hΩ⟩ := Metric.eventually_nhds_iff_ball.1 (hN1.and hN2)
  obtain ⟨Ω, hΩo, hΩn, hΩ0, hΩδ⟩ : ∃ Ω : Set (Matrix Unit d ℝ), IsOpen Ω ∧ Ω.Nonempty ∧
      (∀ h ∈ Ω, ∀ t, h t ≠ 0) ∧ ∀ h ∈ Ω, ∀ t j, δ ≤ (chi0 true h * c) t j :=
    ⟨_, Metric.isOpen_ball, ⟨_, Metric.mem_ball_self hρ⟩, fun h hh => (hΩ h hh).1,
      fun h hh => (hΩ h hh).2⟩
  -- the condition as a linear map with values in the numbers `x_i v_k - x_k v_i`
  let Φ : ℤ → Matrix Unit d ℝ × Y → V →L[ℝ] (d → d → ℝ) := fun a p =>
    LinearMap.toContinuousLinearMap (mnL_rz3 (chi0 true p.1 ()) ∘ₗ
      if a = 0 then out_rz3 C A B (chi0 true p.1 ()) 1 (fun j => D₀ j p.2) (fun j => S₀ j p.2)
      else out_rz3 C A B (chi0 true p.1 ()) 0 (fun j => (chi0 true p.1 * c) () j * D₁ j p.2)
        (fun j => (chi0 true p.1 * c) () j * S₁ j p.2))
  have hΦ0 : ∀ p ψ, Φ 0 p ψ = mnL_rz3 (chi0 true p.1 ())
      (out_rz3 C A B (chi0 true p.1 ()) 1 (fun j => D₀ j p.2) (fun j => S₀ j p.2) ψ) :=
    fun p ψ => rfl
  have hΦ1 : ∀ p ψ, Φ 1 p ψ = mnL_rz3 (chi0 true p.1 ())
      (out_rz3 C A B (chi0 true p.1 ()) 0 (fun j => (chi0 true p.1 * c) () j * D₁ j p.2)
        (fun j => (chi0 true p.1 * c) () j * S₁ j p.2) ψ) := fun p ψ => rfl
  have hΦs : ∀ (lam : ℝ) p ψ, (∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • Φ a p) ψ
      = mnL_rz3 (chi0 true p.1 ()) (C (chi0 true p.1 ()) ψ + ∑ j,
        ((D₀ j p.2 + lam * ((chi0 true p.1 * c) () j * D₁ j p.2)) • A j (chi0 true p.1 ()) ψ
          + (S₀ j p.2 + lam * ((chi0 true p.1 * c) () j * S₁ j p.2))
            • B j (chi0 true p.1 ()) ψ)) := by
    intro lam p ψ
    rw [Finset.sum_insert (by decide), Finset.sum_singleton, zpow_zero, zpow_one, one_smul,
      _root_.add_apply, _root_.smul_apply, hΦ0, hΦ1, ← map_smul, ← map_add, out_apply_rz3,
      out_apply_rz3]
    congr 1
    rw [one_smul, zero_smul, zero_add, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    module
  -- it is analytic in the hidden state and the free variables
  have hχa : AnalyticOnNhd ℝ (fun p : Matrix Unit d ℝ × Y => chi0 true p.1)
      (Ω ×ˢ (Set.univ : Set Y)) := fun p hp =>
    AnalyticAt.comp (g := chi0 true) (analyticAt_chi0_b7 true p.1 (hΩ0 _ hp.1)) analyticAt_fst
  have hχr : AnalyticOnNhd ℝ (fun p : Matrix Unit d ℝ × Y => chi0 true p.1 ())
      (Ω ×ˢ (Set.univ : Set Y)) := fun p hp => analyticAt_pi_iff.1 (hχa p hp) ()
  have hχi : ∀ i, AnalyticOnNhd ℝ (fun p : Matrix Unit d ℝ × Y => chi0 true p.1 () i)
      (Ω ×ˢ (Set.univ : Set Y)) := fun i p hp => analyticAt_pi_iff.1 (hχr p hp) i
  have hm : ∀ j, AnalyticOnNhd ℝ (fun p : Matrix Unit d ℝ × Y => (chi0 true p.1 * c) () j)
      (Ω ×ˢ (Set.univ : Set Y)) := fun j =>
    analyticOnNhd_entry_b7 (analyticOnNhd_mul_b7 hχa analyticOnNhd_const) () j
  have hv : ∀ {f : (d → ℝ) → ℝ}, AnalyticOnNhd ℝ f Set.univ →
      AnalyticOnNhd ℝ (fun p : Matrix Unit d ℝ × Y => f (chi0 true p.1 ()))
        (Ω ×ˢ (Set.univ : Set Y)) := fun hf => hf.comp hχr (Set.mapsTo_univ _ _)
  have hy : ∀ {f : Y → ℝ}, AnalyticOnNhd ℝ f Set.univ →
      AnalyticOnNhd ℝ (fun p : Matrix Unit d ℝ × Y => f p.2) (Ω ×ˢ (Set.univ : Set Y)) :=
    fun hf => hf.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have houta : ∀ (t : ℝ) (D S : U → Matrix Unit d ℝ × Y → ℝ),
      (∀ j, AnalyticOnNhd ℝ (D j) (Ω ×ˢ (Set.univ : Set Y))) →
      (∀ j, AnalyticOnNhd ℝ (S j) (Ω ×ˢ (Set.univ : Set Y))) → ∀ ψ,
      AnalyticOnNhd ℝ (fun p => mnL_rz3 (chi0 true p.1 ()) (out_rz3 C A B (chi0 true p.1 ()) t
        (fun j => D j p) (fun j => S j p) ψ)) (Ω ×ˢ (Set.univ : Set Y)) := by
    intro t D S hD hS ψ
    have h1 : ∀ i, AnalyticOnNhd ℝ (fun p => out_rz3 C A B (chi0 true p.1 ()) t
        (fun j => D j p) (fun j => S j p) ψ i) (Ω ×ˢ (Set.univ : Set Y)) := by
      intro i
      have h2 : (fun p => out_rz3 C A B (chi0 true p.1 ()) t (fun j => D j p) (fun j => S j p) ψ i)
          = fun p => t * C (chi0 true p.1 ()) ψ i + ∑ j, (D j p * A j (chi0 true p.1 ()) ψ i
            + S j p * B j (chi0 true p.1 ()) ψ i) := by
        funext p
        rw [out_apply_rz3, Pi.add_apply, Finset.sum_apply]
        rfl
      rw [h2]
      exact (analyticOnNhd_const.mul (hv (hC ψ i))).add (Finset.analyticOnNhd_fun_sum _ fun j _ =>
        ((hD j).mul (hv (hA j ψ i))).add ((hS j).mul (hv (hB j ψ i))))
    exact fun p hp => analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun k =>
      ((h1 i p hp).fun_mul (hχi k p hp)).fun_sub ((h1 k p hp).fun_mul (hχi i p hp))
  have hΦa : ∀ a ∈ ({0, 1} : Finset ℤ), AnalyticOnNhd ℝ (Φ a) (Ω ×ˢ (Set.univ : Set Y)) := by
    intro a ha
    refine analyticOnNhd_clm_rz3 fun ψ => ?_
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact houta 1 (fun j p => D₀ j p.2) (fun j p => S₀ j p.2) (fun j => hy (hD₀ j))
        (fun j => hy (hS₀ j)) ψ
    · rw [Finset.mem_singleton.1 ha]
      exact houta 0 (fun j p => (chi0 true p.1 * c) () j * D₁ j p.2)
        (fun j p => (chi0 true p.1 * c) () j * S₁ j p.2) (fun j => (hm j).mul (hy (hD₁ j)))
        (fun j => (hm j).mul (hy (hS₁ j))) ψ
  -- the directions for which all parts are multiples of `v`
  let N : Submodule ℝ V := ⨅ v : {v : d → ℝ // v ⬝ᵥ v = Fintype.card d},
    LinearMap.ker (mnL_rz3 v.1 ∘ₗ C v.1) ⊓ ⨅ j, (LinearMap.ker (mnL_rz3 v.1 ∘ₗ A j v.1)
      ⊓ LinearMap.ker (mnL_rz3 v.1 ∘ₗ B j v.1))
  have hNmem : ∀ ψ, ψ ∈ N ↔ ∀ v : d → ℝ, v ⬝ᵥ v = Fintype.card d →
      mnL_rz3 v (C v ψ) = 0 ∧ ∀ j, mnL_rz3 v (A j v ψ) = 0 ∧ mnL_rz3 v (B j v ψ) = 0 := by
    intro ψ
    simp only [N, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.comp_apply,
      Subtype.forall]
  -- a direction of `N` satisfies the condition for all values of the free variables
  have hNout : ∀ ψ ∈ N, ∀ v : d → ℝ, v ⬝ᵥ v = Fintype.card d → ∀ D S : U → ℝ,
      mnL_rz3 v (C v ψ + ∑ j, (D j • A j v ψ + S j • B j v ψ)) = 0 := by
    intro ψ hψ v hv D S
    obtain ⟨h1, h2⟩ := (hNmem ψ).1 hψ v hv
    rw [map_add, h1, map_sum, zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_add, map_smul, map_smul, (h2 j).1, (h2 j).2, smul_zero, smul_zero, add_zero]
  -- `N_0(h)` lies on the sphere
  have hsph : ∀ h ∈ Ω, chi0 true h () ⬝ᵥ chi0 true h () = Fintype.card d := by
    intro h hh
    have h0 := hΩ0 h hh ()
    have h1 : 0 < h () ⬝ᵥ h () := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun e => ?_
      exact h0 (dotProduct_self_eq_zero.1 e.symm)
    have h2 : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
    show rmsRow 0 (h ()) ⬝ᵥ rmsRow 0 (h ()) = _
    rw [rmsRow, smul_dotProduct, dotProduct_smul, add_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, Real.mul_self_sqrt (by positivity)]
    field_simp
  -- with free variables, at `λ = 1`, only the directions of `N` satisfy the condition
  have hker : (⨅ p : (Ω ×ˢ Set.univ : Set (Matrix Unit d ℝ × Y)),
      LinearMap.ker (∑ a ∈ ({0, 1} : Finset ℤ), (1 : ℝ) ^ a • Φ a p).toLinearMap :
        Submodule ℝ V) ≤ N := by
    intro ψ hψ
    -- at the hidden states of `Ω` the coefficients of all the free variables vanish
    have h1 : ∀ h ∈ Ω, ∀ i k, (∀ j, mnL_rz3 (chi0 true h ()) (A j (chi0 true h ()) ψ) i k = 0 ∧
        mnL_rz3 (chi0 true h ()) (B j (chi0 true h ()) ψ) i k = 0) ∧
        mnL_rz3 (chi0 true h ()) (C (chi0 true h ()) ψ) i k = 0 := by
      intro h hh i k
      have h2 : ∀ y : Y, mnL_rz3 (chi0 true h ()) (C (chi0 true h ()) ψ) i k + ∑ j,
          ((D₀ j y + (chi0 true h * c) () j * D₁ j y)
              * mnL_rz3 (chi0 true h ()) (A j (chi0 true h ()) ψ) i k
            + (S₀ j y + (chi0 true h * c) () j * S₁ j y)
              * mnL_rz3 (chi0 true h ()) (B j (chi0 true h ()) ψ) i k) = 0 := by
        intro y
        have h3 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hψ ⟨(h, y), hh, Set.mem_univ y⟩)
        have h4 := congrFun (congrFun ((hΦs 1 (h, y) ψ).symm.trans h3) i) k
        rw [map_add, map_sum] at h4
        simp only [map_add, map_smul, one_mul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply] at h4
        exact h4
      have h5 := hsep _ (fun j => hδ.trans_le (hΩδ h hh () j)) _ _ _ h2
      refine ⟨h5, ?_⟩
      have h6 := h2 0
      rw [Finset.sum_eq_zero fun j _ => by rw [(h5 j).1, (h5 j).2, mul_zero, mul_zero, add_zero],
        add_zero] at h6
      exact h6
    -- so they vanish on the whole sphere
    have h7 : ∀ F : (d → ℝ) → V →ₗ[ℝ] (d → ℝ), (∀ ψ i, AnalyticOnNhd ℝ (fun v => F v ψ i) Set.univ)
        → ∀ i k, AnalyticOnNhd ℝ (fun v => mnL_rz3 v (F v ψ) i k) Set.univ := by
      intro F hF i k
      have hpr : ∀ i, AnalyticOnNhd ℝ (fun v : d → ℝ => v i) Set.univ := fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) i).analyticOnNhd _
      exact ((hF ψ i).mul (hpr k)).sub ((hF ψ k).mul (hpr i))
    refine (hNmem ψ).2 fun v hv => ⟨?_, fun j => ⟨?_, ?_⟩⟩
    · funext i k
      exact ext_sph_rz3 hd (h7 C hC i k) hΩo hΩn hΩ0 (fun h hh => (h1 h hh i k).2) hv
    · funext i k
      exact ext_sph_rz3 hd (h7 (A j) (hA j) i k) hΩo hΩn hΩ0 (fun h hh => ((h1 h hh i k).1 j).1) hv
    · funext i k
      exact ext_sph_rz3 hd (h7 (B j) (hB j) i k) hΩo hΩn hΩ0 (fun h hh => ((h1 h hh i k).1 j).2) hv
  -- so for some `λ` the directions with `w = w_λ` have at most the dimension of `N`
  obtain ⟨h₀, hh₀⟩ := hΩn
  obtain ⟨lam, hlam, -⟩ := ((hfree Ω hΩo hΩ0 δ hδ hΩδ).exists_finrank_iInf_ker_le {0, 1} Φ hΦa
    (Module.finrank ℝ N) 1 one_pos (Submodule.finrank_mono hker) {0} (fun _ _ => 1)
    (fun _ _ => analyticOnNhd_const) 1 one_pos (h₀, 0) ⟨hh₀, Set.mem_univ _⟩ (by simp)).exists
  refine ⟨lam, fun ψ hψ => ?_⟩
  -- they contain `N`, so they are `N`
  have hle : N ≤ (⨅ h : Ω, LinearMap.ker (∑ a ∈ ({0, 1} : Finset ℤ),
      lam ^ a • Φ a (h, wf lam (chi0 true h * c))).toLinearMap : Submodule ℝ V) := by
    refine le_iInf fun h ψ hψ => LinearMap.mem_ker.2 ?_
    exact (hΦs lam _ ψ).trans (hNout ψ hψ _ (hsph h h.2) _ _)
  have heq := Submodule.eq_of_le_of_finrank_le hle hlam
  have hψN : ψ ∈ N := by
    rw [heq]
    refine (Submodule.mem_iInf _).2 fun h => LinearMap.mem_ker.2 ?_
    refine (hΦs lam _ ψ).trans ?_
    obtain ⟨m, h1⟩ := hψ _ (hsph h h.2)
    have h2 : ∀ j, (chi0 true h.1 () ᵥ* c) j = (chi0 true h.1 * c) () j := fun _ => rfl
    simp only [h2, hσ, hσ'] at h1
    rw [h1, mnL_smul_self_rz3]
  intro v hv j i k
  obtain ⟨h1, h2⟩ := ((hNmem ψ).1 hψN v hv).2 j
  exact ⟨sub_eq_zero.1 (congrFun (congrFun h1 i) k), sub_eq_zero.1 (congrFun (congrFun h2 i) k)⟩

end Core

/-! ### The three activations -/

section Activations

variable {U : Type} [Fintype U]

/-- Helper: if a sum of functions of separate variables is constant, each of them is constant. -/
private theorem eq_of_sum_const_rz3 {X : Type*} (F : U → X → ℝ) (κ : ℝ)
    (h : ∀ y : U → X, κ + ∑ j, F j (y j) = 0) (j : U) (s t : X) : F j s = F j t := by
  classical
  have h1 : ∀ x : X, κ + (F j x + ∑ l ∈ Finset.univ.erase j, F l s) = 0 := by
    intro x
    rw [← h (Function.update (fun _ => s) j x), ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Function.update_self]
    refine congrArg (fun r => κ + (F j x + r)) (Finset.sum_congr rfl fun l hl => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  linarith [h1 s, h1 t]

omit [DecidableEq d] in
/-- Helper: the entries of a matrix are analytic functions of the matrix. -/
private theorem analytic_entry_rz3 (j : U) :
    AnalyticOnNhd ℝ (fun y : Matrix Unit U ℝ => y () j) Set.univ :=
  analyticOnNhd_entry_b7 (f := fun y : Matrix Unit U ℝ => y) analyticOnNhd_id () j

/-- **The read columns for `tanh`, SiLU and GELU:** `λ (e_i + μ_j 1)` with a large `λ`. -/
private theorem exists_reads_rz3 (hd : 2 ≤ Fintype.card d) {σ : ℝ → ℝ}
    (hσ : σ = Real.tanh ∨ σ = silu ∨ σ = gelu) (U : Type) [Fintype U] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (C : (d → ℝ) → V →ₗ[ℝ] (d → ℝ)) (A B : U → (d → ℝ) → V →ₗ[ℝ] (d → ℝ))
    (hC : ∀ ψ i, AnalyticOnNhd ℝ (fun v => C v ψ i) Set.univ)
    (hA : ∀ j ψ i, AnalyticOnNhd ℝ (fun v => A j v ψ i) Set.univ)
    (hB : ∀ j ψ i, AnalyticOnNhd ℝ (fun v => B j v ψ i) Set.univ) :
    ∃ c : U → d → ℝ, ∀ ψ : V, (∀ v : d → ℝ, v ⬝ᵥ v = Fintype.card d → ∃ m : ℝ,
        C v ψ + ∑ j, (deriv σ (v ⬝ᵥ c j) • A j v ψ + σ (v ⬝ᵥ c j) • B j v ψ) = m • v) →
      ∀ v : d → ℝ, v ⬝ᵥ v = Fintype.card d → ∀ j i k,
        A j v ψ i * v k = A j v ψ k * v i ∧ B j v ψ i * v k = B j v ψ k * v i := by
  have hdn : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i₀⟩ := id hdn
  obtain ⟨μ, hμ0, hμ⟩ := exists_mu_b7 U
  let π : U → d := fun _ => i₀
  have hc : ∀ j, 0 < ((1 : d → ℝ) ᵥ* readCol_b7 π μ) j := fun j => by
    rw [vecMul_readCol_b7]
    have := hμ0 j
    simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    positivity
  -- it is enough to find `λ`
  suffices h : ∃ lam : ℝ, ∀ ψ : V, (∀ v : d → ℝ, v ⬝ᵥ v = Fintype.card d → ∃ m : ℝ,
        C v ψ + ∑ j, (deriv σ (lam * (v ᵥ* readCol_b7 π μ) j) • A j v ψ
          + σ (lam * (v ᵥ* readCol_b7 π μ) j) • B j v ψ) = m • v) →
      ∀ v : d → ℝ, v ⬝ᵥ v = Fintype.card d → ∀ j i k,
        A j v ψ i * v k = A j v ψ k * v i ∧ B j v ψ i * v k = B j v ψ k * v i by
    obtain ⟨lam, h⟩ := h
    refine ⟨fun j => lam • fun i => readCol_b7 π μ i j, fun ψ hψ => h ψ fun v hv => ?_⟩
    have e : ∀ j, v ⬝ᵥ (lam • fun i => readCol_b7 π μ i j) = lam * (v ᵥ* readCol_b7 π μ) j :=
      fun j => dotProduct_smul _ _ _
    simpa only [e] using hψ v hv
  have hc0 : ∀ _ : U, AnalyticOnNhd ℝ (fun _ : Matrix Unit U ℝ => (0 : ℝ)) Set.univ :=
    fun _ => analyticOnNhd_const
  rcases hσ with rfl | rfl | rfl
  · -- `tanh`, with the free variables `y = tanh`: `σ' = 1 - y²`
    refine core_rz3 hd _ hc
      (fun lam m => (Matrix.of fun t j => Real.tanh (lam * m t j) : Matrix Unit U ℝ))
      (fun Ω h1 h2 δ h3 h4 => freeFamily_tanh true hd _ (linearIndependent_readCol_b7 π hμ) Ω h1 h2
        δ h3 h4 _ isOpen_univ isPreconnected_univ (Set.mem_univ _))
      (fun j y => 1 - y () j ^ 2) (fun _ _ => 0) (fun j y => y () j) (fun _ _ => 0)
      (fun j => analyticOnNhd_const.sub ((analytic_entry_rz3 j).pow 2)) hc0
      analytic_entry_rz3 hc0 (fun lam m j => ?_) (fun lam m j => ?_) ?_ C A B hC hA hB
    · show Real.tanh (lam * m () j) = Real.tanh (lam * m () j) + lam * (m () j * 0)
      ring
    · rw [(hasDerivAt_tanh _).deriv]
      show _ = 1 - Real.tanh (lam * m () j) ^ 2 + lam * (m () j * 0)
      ring
    · intro m _ κ α β h j
      have h1 := eq_of_sum_const_rz3 (X := ℝ) (fun j s =>
        (1 - s ^ 2 + m j * 0) * α j + (s + m j * 0) * β j) κ (fun y => h (Matrix.of fun _ => y)) j
      have h2 := h1 1 0
      have h3 := h1 (-1) 0
      norm_num at h2 h3
      constructor <;> linarith
  · -- SiLU, with the free variables `y = sigmoid`: `σ = λ m y` and `σ' = y + λ m y (1 - y)`
    refine core_rz3 hd _ hc
      (fun lam m => (Matrix.of fun t j => (1 + Real.exp (-(lam * m t j)))⁻¹ : Matrix Unit U ℝ))
      (fun Ω h1 h2 δ h3 h4 => freeFamily_sigmoid true hd _ (linearIndependent_readCol_b7 π hμ) Ω h1
        h2 δ h3 h4 _ isOpen_univ isPreconnected_univ (Set.mem_univ _))
      (fun j y => y () j) (fun j y => y () j * (1 - y () j)) (fun _ _ => 0) (fun j y => y () j)
      analytic_entry_rz3 (fun j => (analytic_entry_rz3 j).mul
        (analyticOnNhd_const.sub (analytic_entry_rz3 j)))
      hc0 analytic_entry_rz3 (fun lam m j => ?_) (fun lam m j => ?_) ?_ C A B hC hA hB
    · show lam * m () j / (1 + Real.exp (-(lam * m () j)))
        = 0 + lam * (m () j * (1 + Real.exp (-(lam * m () j)))⁻¹)
      rw [div_eq_mul_inv, mul_assoc, zero_add]
    · rw [(hasDerivAt_silu _).deriv]
      show (1 + Real.exp (-(lam * m () j)) + lam * m () j * Real.exp (-(lam * m () j)))
          / (1 + Real.exp (-(lam * m () j))) ^ 2
        = (1 + Real.exp (-(lam * m () j)))⁻¹ + lam * (m () j * ((1 + Real.exp (-(lam * m () j)))⁻¹
          * (1 - (1 + Real.exp (-(lam * m () j)))⁻¹)))
      have h1 : 1 + Real.exp (-(lam * m () j)) ≠ 0 := by positivity
      generalize Real.exp (-(lam * m () j)) = x at h1 ⊢
      field_simp
      ring
    · intro m hm κ α β h j
      have h1 := eq_of_sum_const_rz3 (X := ℝ) (fun j s =>
        (s + m j * (s * (1 - s))) * α j + (0 + m j * s) * β j) κ
        (fun y => h (Matrix.of fun _ => y)) j
      have h2 := h1 1 0
      have h3 := h1 (-1) 0
      norm_num at h2 h3
      -- the values at `1` and `-1` add up to `-2 m α`
      have h4 : m j * α j = 0 := by linear_combination (-1 / 2) * h2 + (-1 / 2) * h3
      have h5 : α j = 0 := (mul_eq_zero.1 h4).resolve_left (hm j).ne'
      rw [h5, zero_add] at h2
      exact ⟨h5, by simpa [(hm j).ne'] using h2⟩
  · -- GELU, with the free variables `(P, f) = (Φ, φ)`: `σ = λ m P` and `σ' = P + λ m f`
    have hP : ∀ j, AnalyticOnNhd ℝ (fun y : Matrix Unit U ℝ × Matrix Unit U ℝ => y.1 () j)
        Set.univ := fun j => (analytic_entry_rz3 j).comp analyticOnNhd_fst (Set.mapsTo_univ _ _)
    have hf : ∀ j, AnalyticOnNhd ℝ (fun y : Matrix Unit U ℝ × Matrix Unit U ℝ => y.2 () j)
        Set.univ := fun j => (analytic_entry_rz3 j).comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
    refine core_rz3 hd _ hc
      (fun lam m => ((Matrix.of fun t j => gaussCdf (lam * m t j),
        Matrix.of fun t j => gaussPdf (lam * m t j)) : Matrix Unit U ℝ × Matrix Unit U ℝ))
      (fun Ω h1 h2 δ h3 h4 => freeFamily_gauss true hd _ (outer_readCol_b7 hd π hμ) Ω h1
        h2 δ h3 h4 _ isOpen_univ isPreconnected_univ (Set.mem_univ _))
      (fun j y => y.1 () j) (fun j y => y.2 () j) (fun _ _ => 0) (fun j y => y.1 () j)
      hP hf (fun _ => analyticOnNhd_const) hP (fun lam m j => ?_) (fun lam m j => ?_) ?_ C A B
      hC hA hB
    · show lam * m () j * gaussCdf (lam * m () j) = 0 + lam * (m () j * gaussCdf (lam * m () j))
      ring
    · rw [(hasDerivAt_gelu _).deriv]
      show _ = gaussCdf (lam * m () j) + lam * (m () j * gaussPdf (lam * m () j))
      ring
    · intro m hm κ α β h j
      have h1 := eq_of_sum_const_rz3 (X := ℝ × ℝ) (fun j s =>
        (s.1 + m j * s.2) * α j + (0 + m j * s.1) * β j) κ
        (fun y => h (Matrix.of fun _ j => (y j).1, Matrix.of fun _ j => (y j).2)) j
      have h2 := h1 (0, 1) (0, 0)
      have h3 := h1 (1, 0) (0, 0)
      norm_num at h2 h3
      have h5 : α j = 0 := h2.resolve_left (hm j).ne'
      rw [h5, zero_add] at h3
      exact ⟨h5, (mul_eq_zero.1 h3).resolve_left (hm j).ne'⟩

end Activations

/-! ### From the sphere to all rows -/

omit [DecidableEq d] in
/-- Helper: a positive multiple of a row `v ≠ 0` lies on the sphere. -/
private theorem exists_smul_sph_rz3 {v : d → ℝ} (hv : v ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ (r • v) ⬝ᵥ (r • v) = Fintype.card d := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 hv
  have : Nonempty d := ⟨j⟩
  have h1 : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun h => hv (dotProduct_self_eq_zero.1 h.symm)
  have h2 : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨Real.sqrt (Fintype.card d / (v ⬝ᵥ v)), (Real.sqrt_pos.2 (by positivity)).ne', ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt (by positivity)]
  field_simp

/-- Helper: the row `e_{i₀} + s e_k`, `k ≠ i₀`. -/
private theorem test_row_rz3 {i₀ k : d} (hk : k ≠ i₀) (s : ℝ) :
    (Pi.single i₀ 1 + Pi.single k s : d → ℝ) i₀ = 1 ∧
      (Pi.single i₀ 1 + Pi.single k s : d → ℝ) k = s ∧
      (Pi.single i₀ 1 + Pi.single k s : d → ℝ) ≠ 0 ∧
      ∀ γ : d → ℝ, (Pi.single i₀ 1 + Pi.single k s : d → ℝ) ⬝ᵥ γ = γ i₀ + s * γ k := by
  have h1 : (Pi.single i₀ 1 + Pi.single k s : d → ℝ) i₀ = 1 := by simp [Pi.single_eq_of_ne hk.symm]
  refine ⟨h1, by simp [Pi.single_eq_of_ne hk], fun h => ?_, fun γ => ?_⟩
  · rw [h] at h1
    exact zero_ne_one h1
  · rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul]

omit [DecidableEq d] in
/-- Helper: linear functions of `v` are analytic. -/
private theorem analytic_dot_rz3 (γ : d → ℝ) :
    AnalyticOnNhd ℝ (fun v : d → ℝ => v ⬝ᵥ γ) Set.univ :=
  Finset.analyticOnNhd_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) i).analyticOnNhd _).mul
      analyticOnNhd_const

/-! ### The theorems -/

/-- **`tanh` and GELU:** for any number of hidden units there are read columns `c_j` and write rows
`a_j` such that a direction `(γ, α, M)` which moves the output at every row `v` of the sphere by a
multiple of `v` has `γ = 0` and `α = 0`. -/
theorem exists_units_sphere (hd : 2 ≤ Fintype.card d) {σ : ℝ → ℝ} (hσ : σ = Real.tanh ∨ σ = gelu)
    (U : Type) [Fintype U] :
    ∃ c a : U → d → ℝ, ∀ (γ α : U → d → ℝ) (M : Matrix d d ℝ),
      (∀ v : d → ℝ, v ⬝ᵥ v = Fintype.card d → ∃ m : ℝ,
        v ᵥ* M + ∑ j, ((deriv σ (v ⬝ᵥ c j) * (v ⬝ᵥ γ j)) • a j + σ (v ⬝ᵥ c j) • α j) = m • v) →
      γ = 0 ∧ α = 0 := by
  classical
  obtain ⟨i₀, i₁, hi⟩ := Fintype.exists_pair_of_one_lt_card (α := d) (by omega)
  -- all write rows are `e_{i₀}`
  let a₀ : d → ℝ := Pi.single i₀ 1
  let V := (U → d → ℝ) × (U → d → ℝ) × Matrix d d ℝ
  obtain ⟨c, hc⟩ := exists_reads_rz3 hd (σ := σ) (hσ.imp_right Or.inr) U (V := V)
    (fun v => { toFun := fun ψ => v ᵥ* ψ.2.2
                map_add' := fun _ _ => Matrix.vecMul_add _ _ _
                map_smul' := fun _ _ => Matrix.vecMul_smul _ _ _ })
    (fun j v => { toFun := fun ψ => (v ⬝ᵥ ψ.1 j) • a₀
                  map_add' := fun p q => by
                    rw [← add_smul, ← dotProduct_add]; rfl
                  map_smul' := fun r p => by
                    rw [RingHom.id_apply, smul_smul, ← smul_eq_mul, ← dotProduct_smul]; rfl })
    (fun j _ => { toFun := fun ψ => ψ.2.1 j
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl })
    (fun ψ i => analytic_dot_rz3 fun l => ψ.2.2 l i)
    (fun j ψ i => (analytic_dot_rz3 (ψ.1 j)).mul analyticOnNhd_const)
    (fun j ψ i => analyticOnNhd_const)
  refine ⟨c, fun _ => a₀, fun γ α M h => ?_⟩
  have h1 := hc (γ, α, M) fun v hv => by
    obtain ⟨m, hm⟩ := h v hv
    refine ⟨m, Eq.trans ?_ hm⟩
    refine congrArg (fun x => v ᵥ* M + x) (Finset.sum_congr rfl fun j _ => ?_)
    show deriv σ (v ⬝ᵥ c j) • (v ⬝ᵥ γ j) • a₀ + _ = _
    rw [smul_smul]
    rfl
  -- the two conditions at all rows `v ≠ 0`
  have h2 : ∀ v : d → ℝ, v ≠ 0 → ∀ j i k, (v ⬝ᵥ γ j) * a₀ i * v k = (v ⬝ᵥ γ j) * a₀ k * v i ∧
      α j i * v k = α j k * v i := by
    intro v hv j i k
    obtain ⟨r, hr, hs⟩ := exists_smul_sph_rz3 hv
    obtain ⟨h3, h4⟩ := h1 _ hs j i k
    have h3' : ((r • v) ⬝ᵥ γ j) * a₀ i * (r * v k) = ((r • v) ⬝ᵥ γ j) * a₀ k * (r * v i) := h3
    have h4' : α j i * (r * v k) = α j k * (r * v i) := h4
    rw [smul_dotProduct, smul_eq_mul] at h3'
    refine ⟨mul_left_cancel₀ (mul_ne_zero hr hr) ?_, mul_left_cancel₀ hr ?_⟩
    · linear_combination h3'
    · linear_combination h4'
  have ha0 : a₀ i₀ = 1 := Pi.single_eq_same _ _
  have hak : ∀ k, k ≠ i₀ → a₀ k = 0 := fun k hk => Pi.single_eq_of_ne hk _
  -- `(v γ_j) e_{i₀}` is a multiple of `v = e_{i₀} ± e_k`
  have h3 : ∀ j k, k ≠ i₀ → γ j i₀ = 0 ∧ γ j k = 0 ∧ α j i₀ = 0 ∧ α j k = 0 := by
    intro j k hk
    obtain ⟨e1, e2, e3, e4⟩ := test_row_rz3 hk 1
    obtain ⟨f1, f2, f3, f4⟩ := test_row_rz3 hk (-1)
    obtain ⟨p1, p2⟩ := h2 _ e3 j i₀ k
    obtain ⟨q1, q2⟩ := h2 _ f3 j i₀ k
    rw [e4, e1, e2, ha0, hak k hk] at p1
    rw [f4, f1, f2, ha0, hak k hk] at q1
    rw [e1, e2] at p2
    rw [f1, f2] at q2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨funext fun j => funext fun k => ?_, funext fun j => funext fun k => ?_⟩
  · by_cases hk : k = i₀
    · rw [hk]; exact (h3 j i₁ hi.symm).1
    · exact (h3 j k hk).2.1
  · by_cases hk : k = i₀
    · rw [hk]; exact (h3 j i₁ hi.symm).2.2.1
    · exact (h3 j k hk).2.2.2

/-- **SwiGLU and GeGLU:** for any number of hidden units there are gate columns `c_j`, value columns
`e_j` and write rows `a_j`, none of them zero, such that a direction `(γ, η, α, M)` which moves the
output at every row `v` of the sphere by a multiple of `v` has `γ = 0` and moves the value and the
write of each hidden unit along the rescaling `(e_j, a_j) ↦ (s e_j, a_j / s)`. -/
theorem exists_gatedUnits_sphere (hd : 2 ≤ Fintype.card d) {σ : ℝ → ℝ} (hσ : σ = silu ∨ σ = gelu)
    (U : Type) [Fintype U] :
    ∃ c e a : U → d → ℝ, (∀ j, e j ≠ 0) ∧ (∀ j, a j ≠ 0) ∧
      ∀ (γ η α : U → d → ℝ) (M : Matrix d d ℝ),
      (∀ v : d → ℝ, v ⬝ᵥ v = Fintype.card d → ∃ m : ℝ,
        v ᵥ* M + ∑ j, ((deriv σ (v ⬝ᵥ c j) * (v ⬝ᵥ γ j) * (v ⬝ᵥ e j)
            + σ (v ⬝ᵥ c j) * (v ⬝ᵥ η j)) • a j + (σ (v ⬝ᵥ c j) * (v ⬝ᵥ e j)) • α j) = m • v) →
      γ = 0 ∧ ∀ j, ∃ κ : ℝ, η j = κ • e j ∧ α j = -κ • a j := by
  classical
  obtain ⟨i₀, i₁, hi⟩ := Fintype.exists_pair_of_one_lt_card (α := d) (by omega)
  -- all value columns and all write rows are `e_{i₀}`
  let a₀ : d → ℝ := Pi.single i₀ 1
  have ha₀ : a₀ ≠ 0 := by simp [a₀]
  let V := (U → d → ℝ) × (U → d → ℝ) × (U → d → ℝ) × Matrix d d ℝ
  obtain ⟨c, hc⟩ := exists_reads_rz3 hd (σ := σ) (Or.inr hσ) U (V := V)
    (fun v => { toFun := fun ψ => v ᵥ* ψ.2.2.2
                map_add' := fun _ _ => Matrix.vecMul_add _ _ _
                map_smul' := fun _ _ => Matrix.vecMul_smul _ _ _ })
    (fun j v => { toFun := fun ψ => ((v ⬝ᵥ ψ.1 j) * (v ⬝ᵥ a₀)) • a₀
                  map_add' := fun p q => by
                    rw [← add_smul, ← add_mul, ← dotProduct_add]; rfl
                  map_smul' := fun r p => by
                    rw [RingHom.id_apply, smul_smul, ← mul_assoc, ← smul_eq_mul (a := r),
                      ← dotProduct_smul]; rfl })
    (fun j v => { toFun := fun ψ => (v ⬝ᵥ ψ.2.1 j) • a₀ + (v ⬝ᵥ a₀) • ψ.2.2.1 j
                  map_add' := fun p q => by
                    have e1 : v ⬝ᵥ (p + q).2.1 j = v ⬝ᵥ p.2.1 j + v ⬝ᵥ q.2.1 j :=
                      dotProduct_add _ _ _
                    have e2 : (p + q).2.2.1 j = p.2.2.1 j + q.2.2.1 j := rfl
                    rw [e1, e2]
                    module
                  map_smul' := fun r p => by
                    have e1 : v ⬝ᵥ (r • p).2.1 j = r * (v ⬝ᵥ p.2.1 j) 
                      := dotProduct_smul r v (p.2.1 j)
                    have e2 : (r • p).2.2.1 j = r • p.2.2.1 j := rfl
                    rw [e1, e2, RingHom.id_apply]
                    module })
    (fun ψ i => analytic_dot_rz3 fun l => ψ.2.2.2 l i)
    (fun j ψ i => ((analytic_dot_rz3 (ψ.1 j)).mul (analytic_dot_rz3 a₀)).mul analyticOnNhd_const)
    (fun j ψ i => ((analytic_dot_rz3 (ψ.2.1 j)).mul analyticOnNhd_const).add
      ((analytic_dot_rz3 a₀).mul analyticOnNhd_const))
  refine ⟨c, fun _ => a₀, fun _ => a₀, fun _ => ha₀, fun _ => ha₀, fun γ η α M h => ?_⟩
  have h1 := hc (γ, η, α, M) fun v hv => by
    obtain ⟨m, hm⟩ := h v hv
    refine ⟨m, Eq.trans ?_ hm⟩
    refine congrArg (fun x => v ᵥ* M + x) (Finset.sum_congr rfl fun j _ => ?_)
    show deriv σ (v ⬝ᵥ c j) • ((v ⬝ᵥ γ j) * (v ⬝ᵥ a₀)) • a₀
      + σ (v ⬝ᵥ c j) • ((v ⬝ᵥ η j) • a₀ + (v ⬝ᵥ a₀) • α j) = _
    module
  have hdot : ∀ v : d → ℝ, v ⬝ᵥ a₀ = v i₀ := fun v => by simp [a₀]
  -- the two conditions at all rows `v ≠ 0`
  have h2 : ∀ v : d → ℝ, v ≠ 0 → ∀ j i k,
      (v ⬝ᵥ γ j) * v i₀ * a₀ i * v k = (v ⬝ᵥ γ j) * v i₀ * a₀ k * v i ∧
      ((v ⬝ᵥ η j) * a₀ i + v i₀ * α j i) * v k = ((v ⬝ᵥ η j) * a₀ k + v i₀ * α j k) * v i := by
    intro v hv j i k
    obtain ⟨r, hr, hs⟩ := exists_smul_sph_rz3 hv
    obtain ⟨h3, h4⟩ := h1 _ hs j i k
    have h3' : ((r • v) ⬝ᵥ γ j) * ((r • v) ⬝ᵥ a₀) * a₀ i * (r * v k)
      = ((r • v) ⬝ᵥ γ j) * ((r • v) ⬝ᵥ a₀) * a₀ k * (r * v i) := h3
    have h4' : (((r • v) ⬝ᵥ η j) * a₀ i + ((r • v) ⬝ᵥ a₀) * α j i) * (r * v k)
      = (((r • v) ⬝ᵥ η j) * a₀ k + ((r • v) ⬝ᵥ a₀) * α j k) * (r * v i) := h4
    simp only [smul_dotProduct, smul_eq_mul, hdot, Pi.smul_apply] at h3' h4'
    refine ⟨mul_left_cancel₀ (mul_ne_zero hr (mul_ne_zero hr hr)) ?_,
      mul_left_cancel₀ (mul_ne_zero hr hr) ?_⟩
    · linear_combination h3'
    · linear_combination h4'
  have ha0 : a₀ i₀ = 1 := Pi.single_eq_same _ _
  have hak : ∀ k, k ≠ i₀ → a₀ k = 0 := fun k hk => Pi.single_eq_of_ne hk _
  -- the conditions at `v = e_{i₀} + s e_k` for `s = 1, -1, 0`
  have h3 : ∀ j k, k ≠ i₀ → γ j i₀ = 0 ∧ γ j k = 0 ∧ η j k = 0 ∧ α j k = 0 ∧
      α j i₀ = -η j i₀ := by
    intro j k hk
    have h4 : ∀ s : ℝ, (γ j i₀ + s * γ j k) * s = 0 ∧
        (η j i₀ + s * η j k + α j i₀) * s = α j k := by
      intro s
      obtain ⟨e1, e2, e3, e4⟩ := test_row_rz3 hk s
      obtain ⟨p1, p2⟩ := h2 _ e3 j i₀ k
      rw [e4, e1, e2, ha0, hak k hk] at p1
      rw [e4, e1, e2, ha0, hak k hk] at p2
      constructor <;> linarith
    obtain ⟨p1, p2⟩ := h4 1
    obtain ⟨q1, q2⟩ := h4 (-1)
    obtain ⟨-, r2⟩ := h4 0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨funext fun j => funext fun k => ?_, fun j => ⟨η j i₀, funext fun k => ?_,
    funext fun k => ?_⟩⟩
  · by_cases hk : k = i₀
    · rw [hk]; exact (h3 j i₁ hi.symm).1
    · exact (h3 j k hk).2.1
  · show η j k = η j i₀ * a₀ k
    by_cases hk : k = i₀
    · rw [hk, ha0, mul_one]
    · rw [hak k hk, mul_zero]; exact (h3 j k hk).2.2.1
  · show α j k = -η j i₀ * a₀ k
    by_cases hk : k = i₀
    · rw [hk, ha0, mul_one]; exact (h3 j i₁ hi.symm).2.2.2.2
    · rw [hak k hk, mul_zero]; exact (h3 j k hk).2.2.2.1

end Skips
