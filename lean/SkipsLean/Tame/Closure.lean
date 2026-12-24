import SkipsLean.Tame.Khovanskii
import SkipsLean.Literature.OMinimal

/-!
# The closure of a null image of a Pfaffian map is null

`Literature/OMinimal.lean` defines the property `ClosureNullOfNull` of a set, the one property of
definable sets that the skips paper uses. Here it is proved for the image of
every map with Pfaffian entries, without an o-minimal structure: Khovanskii's bound gives the
bound on the systems of Lagrange that `volume_closure_range_eq_zero` asks for.
-/

namespace Skips

/-- A partial derivative of a Pfaffian function is Pfaffian. -/
private theorem isPfaffian_fderiv_kc {ι : Type*} [Fintype ι] [DecidableEq ι] {g : (ι → ℝ) → ℝ}
    (hg : IsPfaffian g) (j : ι) : IsPfaffian fun x => fderiv ℝ g x (Pi.single j 1) := by
  obtain ⟨q, c, P, rfl⟩ := hg
  exact ⟨q, c, c.pd j P, funext fun x => c.fderiv_fn P x j⟩

/-- The system of Lagrange of a map with Pfaffian entries has Pfaffian entries. -/
private theorem isPfaffian_lagrange_kc {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {G : (ι → ℝ) → κ → ℝ} (hG : ∀ k, IsPfaffian fun x => G x k) (s : ι ⊕ κ) :
    IsPfaffian fun u => lagrange G u s := by
  rcases s with j | k
  · -- the entry `x_j - ∑ λ_k ∂_j G_k(x)`
    have h1 : ∀ k, IsPfaffian fun u : ι ⊕ κ → ℝ => u (Sum.inr k) *
        fderiv ℝ (fun x => G x k) (fun i => u (Sum.inl i)) (Pi.single j 1) := fun k =>
      (IsPfaffian.coord (Sum.inr k)).mul ((isPfaffian_fderiv_kc (hG k) j).comp_reindex Sum.inl)
    have h2 := (IsPfaffian.coord (ι := ι ⊕ κ) (Sum.inl j)).add
      ((IsPfaffian.const (-1)).mul (IsPfaffian.sum Finset.univ fun k _ => h1 k))
    have h3 : (fun u => lagrange G u (Sum.inl j)) = fun u : ι ⊕ κ → ℝ => u (Sum.inl j) +
        -1 * ∑ k, u (Sum.inr k) *
          fderiv ℝ (fun x => G x k) (fun i => u (Sum.inl i)) (Pi.single j 1) := by
      funext u
      -- the entry `k` of the derivative of `G` is the derivative of the entry `k`
      have h4 : ∀ k, fderiv ℝ G (fun i => u (Sum.inl i)) (Pi.single j 1) k
          = fderiv ℝ (fun x => G x k) (fun i => u (Sum.inl i)) (Pi.single j 1) := by
        intro k
        have h5 : DifferentiableAt ℝ G fun i => u (Sum.inl i) := differentiableAt_pi.2 fun k =>
          ((hG k).analyticOnNhd _ (Set.mem_univ _)).differentiableAt
        exact (DFunLike.congr_fun (hasFDerivAt_pi'.1 h5.hasFDerivAt k).fderiv _).symm
      simp only [lagrange, Sum.elim_inl, h4]
      ring
    rw [h3]
    exact h2
  · exact (hG k).comp_reindex Sum.inl

/-- **A square system of Pfaffian functions has a bounded number of nondegenerate solutions,** with
one bound for all right-hand sides. -/
private theorem exists_bound_nondegZeros_kc {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ι → ℝ} (hf : ∀ i, IsPfaffian fun x => f x i) :
    ∃ N : ℕ, ∀ v, (nondegZeros f v).encard ≤ N := by
  obtain ⟨q, c, hc⟩ := IsPfaffian.exists_chain hf
  choose P hP using hc
  obtain ⟨N, hN⟩ := khovanskiiBound q ι c (∑ i, (P i).totalDegree)
  refine ⟨N, fun v => ?_⟩
  -- the constants `v i` belong to the polynomials, and do not raise the degree
  have h1 := hN (fun i => P i - MvPolynomial.C (v i)) fun i =>
    (MvPolynomial.totalDegree_sub_C_le _ _).trans
      (Finset.single_le_sum (f := fun i => (P i).totalDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
  have h2 : (fun x i => c.fn (P i - MvPolynomial.C (v i)) x) = fun x => f x - v := by
    funext x i
    have h3 : f x i = c.fn (P i) x := congrFun (hP i) x
    rw [Pi.sub_apply, h3]
    simp [PfaffianChain.fn]
  rw [h2] at h1
  refine (Set.encard_le_encard ?_).trans h1
  rintro x ⟨h3, h4⟩
  refine ⟨sub_eq_zero.2 h3, ?_⟩
  rw [fderiv_sub_const]
  exact h4

/-- **The image of a map with Pfaffian entries has the property `ClosureNullOfNull`.** -/
theorem closureNullOfNull_range_of_isPfaffian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ]
    {G : (ι → ℝ) → κ → ℝ} (hG : ∀ k, IsPfaffian fun x => G x k) :
    ClosureNullOfNull (Set.range G) := by
  classical
  intro r π h0
  -- the variables get the names `Fin n`; `G₂` is `π ∘ G` in these variables
  let e := Fintype.equivFin ι
  let G₂ : (Fin (Fintype.card ι) → ℝ) → Fin r → ℝ := fun x => π (G fun i => x (e i))
  have hrange : π '' Set.range G = Set.range G₂ := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨fun j => x (e.symm j), by simp [G₂]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
  -- the entries of `π ∘ G` are linear combinations of the entries of `G`
  have hG₂ : ∀ i, IsPfaffian fun x => G₂ x i := by
    intro i
    have h1 : (fun x => G₂ x i) = fun x => ∑ k, G (fun i => x (e i)) k *
        π (fun j => if k = j then 1 else 0) i := by
      funext x
      have h2 := congrFun (LinearMap.pi_apply_eq_sum_univ π.toLinearMap (G fun i => x (e i))) i
      rw [Finset.sum_apply] at h2
      exact h2
    rw [h1]
    exact IsPfaffian.sum _ fun k _ => ((hG k).comp_reindex e).mul (IsPfaffian.const _)
  have hG₂a : AnalyticOnNhd ℝ G₂ Set.univ :=
    analyticOnNhd_pi_iff.2 fun i => (hG₂ i).analyticOnNhd
  -- one bound for each of the finitely many sets `I` of coordinates
  have hI : ∀ I : Finset (Fin r), ∃ N : ℕ, ∀ v,
      (nondegZeros (lagrange fun x (i : I) => G₂ x i) v).encard ≤ N := fun I =>
    exists_bound_nondegZeros_kc (isPfaffian_lagrange_kc fun i : I => hG₂ i)
  choose N hN using hI
  rw [hrange] at h0 ⊢
  refine volume_closure_range_eq_zero hG₂a (∑ I, N I) (fun I v => (hN I v).trans ?_) h0
  exact_mod_cast Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ I)

end Skips
