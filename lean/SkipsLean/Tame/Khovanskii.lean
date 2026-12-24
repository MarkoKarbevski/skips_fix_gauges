import SkipsLean.Tame.PfaffianChain
import SkipsLean.Tame.PolynomialZeros
import SkipsLean.Tame.Rolle

/-!
# Khovanskii's bound for Pfaffian functions

For a Pfaffian chain on `ℝ^ι` and a degree `d`, one number bounds the nondegenerate solutions of
all square systems of polynomials of degree at most `d` in the variables and in the functions of
the chain. (A. G. Khovanskii gives an explicit number; it is not needed here.)

The proof is by induction on the length of the chain, for all numbers of variables at once.
Without functions in the chain the system is polynomial (`PolynomialZeros.lean`). For the last
function `y_q` of a chain of length `q + 1`, a new variable `t` takes its place: the system
`P_i(x, y_0, …, y_q) = 0` becomes `F_i(x, t) = P_i(x, y_0, …, y_{q-1}, t) = 0` together with
`h(x, t) = t - y_q(x) = 0`. At the zeros of `h` the derivative of `h` is the covector
`w = dt - ∑ D_{q,i}(x, y_0, …, y_{q-1}, t) dx_i`, which does not contain `y_q`. So `F`, `w`, the
system of Lagrange of `F` and the determinant `jacobianWith F w` belong to a chain of length `q`
on the space of the variables `(x, t)` or `(x, t, λ)`, with bounded degrees, and
`encard_nondegZeros_le_of_rolle` gives the bound.
-/

namespace Skips

/-- **The bound for the chains of length `q`:** for every such chain on any `ℝ^ι` and every degree
`d`, one number bounds the nondegenerate zeros of all square systems of polynomials of degree at
most `d` in the variables and in the functions of the chain. The number may depend on the chain. -/
def KhovanskiiBound (q : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (c : PfaffianChain ι q) (d : ℕ), ∃ N : ℕ,
    ∀ P : ι → MvPolynomial (ι ⊕ Fin q) ℝ, (∀ i, (P i).totalDegree ≤ d) →
      (nondegZeros (fun x i => c.fn (P i) x) 0).encard ≤ N

section Helpers

open MvPolynomial

/-- The names of the variables of a chain on `ℝ^ι` in a chain on `ℝ^ι'`: the variable `i` becomes
`e i`, and the function `y_j` becomes `τ j` (a variable or a function of the new chain). -/
private def nameMap_kh {ι ι' : Type*} {q q' : ℕ} (e : ι → ι') (τ : Fin q' → ι' ⊕ Fin q) :
    ι ⊕ Fin q' → ι' ⊕ Fin q :=
  Sum.elim (fun i => Sum.inl (e i)) τ

/-- The point `x ∘ e` depends linearly on `x`; the image of a basis vector. -/
private theorem fderiv_comp_reindex_kh {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] {g : (ι → ℝ) → ℝ} (e : ι → ι') (x : ι' → ℝ)
    (hg : DifferentiableAt ℝ g fun i => x (e i)) (v : ι' → ℝ) :
    fderiv ℝ (fun x' : ι' → ℝ => g fun i => x' (e i)) x v
      = fderiv ℝ g (fun i => x (e i)) fun i => v (e i) := by
  -- the linear map `x ↦ x ∘ e`
  let L : (ι' → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι' => ℝ) (e i)
  have h1 : HasFDerivAt (fun x' : ι' → ℝ => g (L x')) ((fderiv ℝ g (L x)).comp L) x :=
    HasFDerivAt.comp x hg.hasFDerivAt L.hasFDerivAt
  exact DFunLike.congr_fun h1.fderiv v

/-- **Pullback of a chain along a change of variables, with a part of its functions.** The new
chain on `ℝ^ι'` has the functions `x ↦ y_{m k}(x ∘ e)`. The functions of the old chain that occur in
the derivatives of `y_{m k}` must occur in the new chain, not later than `k`. -/
private noncomputable def pullChain_kh {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] {q q' : ℕ} (c : PfaffianChain ι q') (e : ι → ι') (m : Fin q → Fin q')
    (τ : Fin q' → ι' ⊕ Fin q)
    (hτ : ∀ k j, j ≤ m k → ∃ j', j' ≤ k ∧ m j' = j ∧ τ j = Sum.inr j') : PfaffianChain ι' q where
  y k x := c.y (m k) fun i => x (e i)
  D k b := ∑ i, if e i = b then rename (nameMap_kh e τ) (c.D (m k) i) else 0
  triangular k b := by
    classical
    refine Subalgebra.sum_mem _ fun i _ => ?_
    split_ifs with h
    · rw [mem_supported]
      intro s hs j hj
      -- a variable of the renamed polynomial is the new name of a variable of the old one
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hs)
      have h1 := mem_supported.1 (c.triangular (m k) i) hs'
      rcases s' with i' | j'
      · simp [nameMap_kh] at hj
      · obtain ⟨j'', h2, -, h4⟩ := hτ k j' (h1 j' rfl)
        have h5 : τ j' = Sum.inr j := hj
        rw [h4] at h5
        exact Sum.inr.inj h5 ▸ h2
    · exact Subalgebra.zero_mem _
  analytic k x _ := by
    let L : (ι' → ℝ) →L[ℝ] (ι → ℝ) :=
      ContinuousLinearMap.pi fun i =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι' => ℝ) (e i)
    have h1 : AnalyticAt ℝ (fun x' : ι' → ℝ => c.y (m k) (L x')) x :=
      AnalyticAt.comp (c.analytic (m k) (L x) (Set.mem_univ _)) (L.analyticAt x)
    exact h1
  deriv_eq k x b := by
    rw [fderiv_comp_reindex_kh e x (c.analytic (m k) _ (Set.mem_univ _)).differentiableAt]
    -- the basis vector `b`, after the change of variables, is a sum of basis vectors
    have h1 : (fun i => (Pi.single b (1 : ℝ) : ι' → ℝ) (e i))
        = ∑ i, if e i = b then (Pi.single i (1 : ℝ) : ι → ℝ) else 0 := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · by_cases h : e i = b
        · simp [h]
        · simp [h]
      · intro i' _ hi'
        by_cases h : e i' = b
        · simp [h, hi'.symm]
        · simp [h]
      · simp
    rw [h1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [c.deriv_eq, eval_rename]
      -- the two evaluations agree on the variables that occur
      refine eval₂Hom_congr' rfl (fun s hs _ => ?_) rfl
      have h2 := mem_supported.1 (c.triangular (m k) i) hs
      rcases s with i' | j
      · rfl
      · obtain ⟨j', -, h4, h5⟩ := hτ k j (h2 j rfl)
        simp [nameMap_kh, h5, h4]
    · simp

/-- The values of polynomials in the pullback of a chain, at points where every function of the old
chain has the value of its new name. -/
private theorem pullChain_fn_kh {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] {q q' : ℕ} (c : PfaffianChain ι q') (c' : PfaffianChain ι' q) (e : ι → ι')
    (τ : Fin q' → ι' ⊕ Fin q) (x : ι' → ℝ)
    (h : ∀ j, (Sum.elim x fun k => c'.y k x : ι' ⊕ Fin q → ℝ) (τ j) = c.y j fun i => x (e i))
    (Q : MvPolynomial (ι ⊕ Fin q') ℝ) :
    c'.fn (rename (nameMap_kh e τ) Q) x = c.fn Q fun i => x (e i) := by
  unfold PfaffianChain.fn
  rw [eval_rename]
  congr 2
  funext s
  rcases s with i | j
  · rfl
  · exact h j

/-- The right-hand side of a system moves to the left. -/
private theorem nondegZeros_eq_sub_kh {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ι → ℝ)
    (v : ι → ℝ) : nondegZeros f v = nondegZeros (fun x i => f x i - v i) 0 := by
  have h1 : ∀ x, fderiv ℝ (fun x i => f x i - v i) x = fderiv ℝ f x := fun x =>
    fderiv_sub_const (f := f) v
  ext x
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨funext fun i => sub_eq_zero.2 (congrFun h2 i), (h1 x).symm ▸ h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨funext fun i => sub_eq_zero.1 (congrFun h2 i), h1 x ▸ h3⟩

/-- `KhovanskiiBound` for all right-hand sides. -/
private theorem exists_bound_rhs_kh {q : ℕ} (hq : KhovanskiiBound q) {ι : Type} [Fintype ι]
    [DecidableEq ι] (c : PfaffianChain ι q) (d : ℕ) : ∃ N : ℕ,
    ∀ (P : ι → MvPolynomial (ι ⊕ Fin q) ℝ), (∀ i, (P i).totalDegree ≤ d) → ∀ v : ι → ℝ,
      (nondegZeros (fun x i => c.fn (P i) x) v).encard ≤ N := by
  obtain ⟨N, hN⟩ := hq ι c d
  refine ⟨N, fun P hP v => ?_⟩
  rw [nondegZeros_eq_sub_kh]
  -- the constants `v i` belong to the polynomials, and do not raise the degree
  have h1 := hN (fun i => P i - C (v i)) fun i => (totalDegree_sub_C_le _ _).trans (hP i)
  have h2 : (fun x i => c.fn (P i - C (v i)) x) = fun x i => c.fn (P i) x - v i := by
    funext x i
    simp [PfaffianChain.fn]
  rwa [h2] at h1

/-- The partial derivatives of a map with entries in a chain. -/
private theorem fderiv_fn_apply_kh {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {q : ℕ}
    (c : PfaffianChain ι q) (P : κ → MvPolynomial (ι ⊕ Fin q) ℝ) (x : ι → ℝ) (j : ι) (k : κ) :
    fderiv ℝ (fun x k => c.fn (P k) x) x (Pi.single j 1) k = c.fn (c.pd j (P k)) x := by
  rw [← c.fderiv_fn, fderiv_pi fun k =>
    (c.analyticOnNhd_fn (P k) x (Set.mem_univ _)).differentiableAt]
  rfl

/-- **A bound for the systems of Lagrange** of all maps with polynomials of degree at most `d` in
the functions of a given chain. -/
private theorem exists_bound_lagrange_kh {q : ℕ} (hq : KhovanskiiBound q) {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (c : PfaffianChain ι q) (d : ℕ) :
    ∃ N : ℕ, ∀ P : κ → MvPolynomial (ι ⊕ Fin q) ℝ, (∀ k, (P k).totalDegree ≤ d) →
      ∀ v, (nondegZeros (lagrange fun x k => c.fn (P k) x) v).encard ≤ N := by
  obtain ⟨e, he⟩ := c.exists_totalDegree_pd_le
  -- the chain on the space of the variables `(x, λ)`
  let c' : PfaffianChain (ι ⊕ κ) q := pullChain_kh c Sum.inl id Sum.inr
    fun k j hj => ⟨j, hj, rfl, rfl⟩
  let ρ : MvPolynomial (ι ⊕ Fin q) ℝ → MvPolynomial ((ι ⊕ κ) ⊕ Fin q) ℝ :=
    fun Q => rename (nameMap_kh Sum.inl Sum.inr) Q
  have hρ : ∀ Q u, c'.fn (ρ Q) u = c.fn Q fun i => u (Sum.inl i) := fun Q u =>
    pullChain_fn_kh c c' Sum.inl Sum.inr u (fun j => rfl) Q
  have hρd : ∀ Q, (ρ Q).totalDegree ≤ Q.totalDegree := fun Q => totalDegree_rename_le _ _
  obtain ⟨N, hN⟩ := exists_bound_rhs_kh hq c' (d + e + 1)
  refine ⟨N, fun P hP v => ?_⟩
  -- the polynomials of the system of Lagrange
  let R : ι ⊕ κ → MvPolynomial ((ι ⊕ κ) ⊕ Fin q) ℝ := Sum.elim
    (fun j => X (Sum.inl (Sum.inl j)) -
      ∑ k, X (Sum.inl (Sum.inr k)) * ρ (c.pd j (P k)))
    (fun k => ρ (P k))
  have hR : (fun u s => c'.fn (R s) u) = lagrange fun x k => c.fn (P k) x := by
    funext u s
    rcases s with j | k
    · have h1 : ∀ k, c'.fn (X (Sum.inl (Sum.inr k)) * ρ (c.pd j (P k))) u
          = u (Sum.inr k) * c.fn (c.pd j (P k)) fun i => u (Sum.inl i) := by
        intro k
        rw [← hρ]
        simp [PfaffianChain.fn]
      have h2 : c'.fn (R (Sum.inl j)) u = u (Sum.inl j) -
          ∑ k, c'.fn (X (Sum.inl (Sum.inr k)) * ρ (c.pd j (P k))) u := by
        simp [R, PfaffianChain.fn]
      rw [h2]
      simp only [lagrange, Sum.elim_inl, fderiv_fn_apply_kh, h1]
    · exact hρ (P k) u
  have hd : ∀ s, (R s).totalDegree ≤ d + e + 1 := by
    rintro (j | k)
    · refine (totalDegree_sub _ _).trans (max_le ?_ (totalDegree_finsetSum_le fun k _ => ?_))
      · rw [totalDegree_X]
        omega
      · refine (totalDegree_mul _ _).trans ?_
        have h1 := (hρd (c.pd j (P k))).trans (he (P k) j)
        have h2 := hP k
        rw [totalDegree_X]
        omega
    · have h1 := (hρd (P k)).trans (hP k)
      show (ρ (P k)).totalDegree ≤ _
      omega
  have h3 := hN R hd v
  rwa [hR] at h3

/-- The degree of the determinant of a matrix of polynomials. -/
private theorem totalDegree_det_le_kh {n σ : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℝ)) (d : ℕ) (hM : ∀ a b, (M a b).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun g _ => (totalDegree_smul_le _ _).trans ?_
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM _ _).trans ?_)
  simp

/-- **A bound for the systems with the determinant `jacobianWith`** in the place of the function
`h`. -/
private theorem exists_bound_jacobian_kh {q : ℕ} (hq : KhovanskiiBound q) {ι : Type}
    [Fintype ι] [DecidableEq ι] (c : PfaffianChain (Option ι) q)
    (W : Option ι → MvPolynomial (Option ι ⊕ Fin q) ℝ) (d : ℕ) :
    ∃ N : ℕ, ∀ P : ι → MvPolynomial (Option ι ⊕ Fin q) ℝ, (∀ i, (P i).totalDegree ≤ d) →
      ∀ v, (nondegZeros (fun p => consOption (jacobianWith (fun p i => c.fn (P i) p)
        (fun p b => c.fn (W b) p) p) fun i => c.fn (P i) p) v).encard ≤ N := by
  obtain ⟨e, he⟩ := c.exists_totalDegree_pd_le
  -- a bound for the degrees of the entries of the matrix, and one for the system
  let d₁ := d + e + ∑ b, (W b).totalDegree
  obtain ⟨N, hN⟩ := exists_bound_rhs_kh hq c (Fintype.card (Option ι) * d₁ + d)
  refine ⟨N, fun P hP v => ?_⟩
  let M : Matrix (Option ι) (Option ι) (MvPolynomial (Option ι ⊕ Fin q) ℝ) :=
    Matrix.of fun a b => a.elim (W b) fun i => c.pd b (P i)
  let R : Option ι → MvPolynomial (Option ι ⊕ Fin q) ℝ := fun b => b.elim M.det P
  have hR : (fun p b => c.fn (R b) p) = fun p => consOption (jacobianWith
      (fun p i => c.fn (P i) p) (fun p b => c.fn (W b) p) p) fun i => c.fn (P i) p := by
    funext p b
    rcases b with _ | i
    · show eval _ M.det = Matrix.det _
      rw [RingHom.map_det]
      congr 1
      ext a b
      rcases a with _ | i
      · rfl
      · exact (fderiv_fn_apply_kh c P p b i).symm
    · rfl
  have hM : ∀ a b, (M a b).totalDegree ≤ d₁ := by
    rintro (_ | i) b
    · have h1 : (W b).totalDegree ≤ ∑ b, (W b).totalDegree :=
        Finset.single_le_sum (f := fun b => (W b).totalDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ b)
      show (W b).totalDegree ≤ _
      omega
    · have h1 := he (P i) b
      have h2 := hP i
      show (c.pd b (P i)).totalDegree ≤ _
      omega
  have hd : ∀ b, (R b).totalDegree ≤ Fintype.card (Option ι) * d₁ + d := by
    rintro (_ | i)
    · exact (totalDegree_det_le_kh M d₁ hM).trans (Nat.le_add_right _ _)
    · exact (hP i).trans (Nat.le_add_left _ _)
  have h3 := hN R hd v
  rwa [hR] at h3

/-- **The zeros of a square system `f = 0` are zeros of the system with a new variable** `t`, given
by `t = y(x)`, and nondegenerate zeros stay nondegenerate. Here `F(x, y(x)) = f(x)`. -/
private theorem encard_nondegZeros_le_consOption_kh {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ι → ℝ} {y : (ι → ℝ) → ℝ} {F : (Option ι → ℝ) → ι → ℝ}
    (hF : Differentiable ℝ F) (hy : Differentiable ℝ y)
    (hf : ∀ x, F (consOption (y x) x) = f x) :
    (nondegZeros f 0).encard ≤
      (nondegZeros (fun p => consOption (p none - y fun i => p (some i)) (F p)) 0).encard := by
  -- the graph of `y`
  let s : (ι → ℝ) → Option ι → ℝ := fun x => consOption (y x) x
  have hs : Function.Injective s := fun x x' h => funext fun i => congrFun h (some i)
  have hsd : ∀ x, HasFDerivAt s (ContinuousLinearMap.pi fun b : Option ι => b.elim
      (fderiv ℝ y x) fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) x := by
    intro x
    refine hasFDerivAt_pi.2 fun b => ?_
    rcases b with _ | i
    · exact (hy x).hasFDerivAt
    · exact hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) i x
  rw [← hs.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨x, ⟨h0, hb⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · funext b
    rcases b with _ | i
    · exact sub_self (y x)
    · exact congrFun ((hf x).trans h0) i
  -- the derivative of the new system
  let L : (Option ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℝ) (some i)
  let l : (Option ι → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℝ) none
  have h1 : HasFDerivAt (fun p : Option ι → ℝ => p none - y fun i => p (some i))
      (l - (fderiv ℝ y x).comp L) (s x) := by
    have h2 : HasFDerivAt (fun p : Option ι → ℝ => y (L p)) ((fderiv ℝ y x).comp L) (s x) :=
      HasFDerivAt.comp (s x) (g := y) (hy x).hasFDerivAt L.hasFDerivAt
    exact l.hasFDerivAt.sub h2
  have h3 : HasFDerivAt (fun p => consOption (p none - y fun i => p (some i)) (F p))
      (ContinuousLinearMap.pi fun b : Option ι => b.elim (l - (fderiv ℝ y x).comp L)
        fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
          (fderiv ℝ F (s x))) (s x) := by
    refine hasFDerivAt_pi.2 fun b => ?_
    rcases b with _ | i
    · exact h1
    · exact hasFDerivAt_pi'.1 (hF (s x)).hasFDerivAt i
  rw [h3.fderiv]
  -- the derivative of `f = F ∘ s`
  have h4 : fderiv ℝ f x = (fderiv ℝ F (s x)).comp (fderiv ℝ s x) := by
    have h5 : f = F ∘ s := funext fun x => (hf x).symm
    rw [h5]
    exact fderiv_comp x (hF (s x)) (hsd x).differentiableAt
  -- it is enough that the kernel is zero
  have hinj : Function.Injective (ContinuousLinearMap.pi fun b : Option ι =>
      b.elim (l - (fderiv ℝ y x).comp L) fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
          (fderiv ℝ F (s x))) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h5 : v none - fderiv ℝ y x (L v) = 0 := congrFun hv none
    have h6 : fderiv ℝ F (s x) v = 0 := funext fun i => congrFun hv (some i)
    -- `v` is tangent to the graph of `y`
    have h7 : fderiv ℝ s x (L v) = v := by
      rw [(hsd x).fderiv]
      funext b
      rcases b with _ | i
      · exact (sub_eq_zero.1 h5).symm
      · rfl
    have h8 : fderiv ℝ f x (L v) = 0 := by
      rw [h4, ContinuousLinearMap.comp_apply, h7, h6]
    have h9 : L v = 0 := hb.1 (h8.trans (map_zero _).symm)
    rw [h9, map_zero, sub_zero] at h5
    funext b
    rcases b with _ | i
    · exact h5
    · exact congrFun h9 i
  exact ⟨hinj, LinearMap.injective_iff_surjective
    (f := (ContinuousLinearMap.toLinearMap _ : (Option ι → ℝ) →ₗ[ℝ] (Option ι → ℝ))).1 hinj⟩

end Helpers

/-- The empty chain: systems of polynomials in the variables alone. -/
theorem khovanskiiBound_zero : KhovanskiiBound 0 := by
  intro ι _ _ c d
  obtain ⟨N, hN⟩ := exists_bound_nondegZeros_mvPolynomial ι d
  refine ⟨N, fun P hP => ?_⟩
  -- there are no functions in the chain, so the variables get their own names back
  let r : ι ⊕ Fin 0 → ι := Sum.elim id Fin.elim0
  have h1 := hN (fun i => MvPolynomial.rename r (P i)) fun i =>
    (MvPolynomial.totalDegree_rename_le _ _).trans (hP i)
  have h2 : (fun x i => MvPolynomial.eval x (MvPolynomial.rename r (P i)))
      = fun x i => c.fn (P i) x := by
    funext x i
    rw [MvPolynomial.eval_rename]
    unfold PfaffianChain.fn
    congr 2
    funext s
    rcases s with i | j
    · rfl
    · exact j.elim0
  rwa [h2] at h1

/-- The step of the induction: one function of the chain less, by Rolle's theorem. -/
theorem khovanskiiBound_succ {q : ℕ} (hq : KhovanskiiBound q) : KhovanskiiBound (q + 1) := by
  intro ι _ _ c d
  -- the chain without its last function, on the space of the variables `(x, t)`; `y_q` becomes `t`
  let τ : Fin (q + 1) → Option ι ⊕ Fin q := Fin.lastCases (Sum.inl none) Sum.inr
  have hτ₀ : τ (Fin.last q) = Sum.inl none := Fin.lastCases_last
  have hτ₁ : ∀ k : Fin q, τ k.castSucc = Sum.inr k := fun k => Fin.lastCases_castSucc k
  let c' : PfaffianChain (Option ι) q := pullChain_kh c some Fin.castSucc τ fun k j hj => by
    refine Fin.lastCases (fun hj => ?_) (fun j' hj => ?_) j hj
    · exact absurd hj (not_le.2 (Fin.castSucc_lt_last k))
    · exact ⟨j', Fin.castSucc_le_castSucc_iff.1 hj, rfl, hτ₁ j'⟩
  let ρ : MvPolynomial (ι ⊕ Fin (q + 1)) ℝ → MvPolynomial (Option ι ⊕ Fin q) ℝ :=
    fun Q => MvPolynomial.rename (nameMap_kh some τ) Q
  -- on the graph `t = y_q(x)` the new polynomials have the values of the old ones
  have hρ : ∀ Q p, p none = c.y (Fin.last q) (fun i => p (some i)) →
      c'.fn (ρ Q) p = c.fn Q fun i => p (some i) := by
    intro Q p hp
    refine pullChain_fn_kh c c' some τ p (fun j => ?_) Q
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [hτ₀]
      exact hp
    · rw [hτ₁]
      rfl
  -- the covector `dt - Dy_q(x)`
  let W : Option ι → MvPolynomial (Option ι ⊕ Fin q) ℝ :=
    fun b => b.elim 1 fun i => -ρ (c.D (Fin.last q) i)
  obtain ⟨N₁, hN₁⟩ := exists_bound_lagrange_kh hq (κ := ι) c' d
  obtain ⟨N₂, hN₂⟩ := exists_bound_jacobian_kh hq c' W d
  refine ⟨N₁ * (2 * N₂ + 1), fun P hP => ?_⟩
  have hd : ∀ i, (ρ (P i)).totalDegree ≤ d := fun i =>
    (MvPolynomial.totalDegree_rename_le _ _).trans (hP i)
  have hy : AnalyticOnNhd ℝ (c.y (Fin.last q)) Set.univ := c.analytic _
  have hF : AnalyticOnNhd ℝ (fun p i => c'.fn (ρ (P i)) p) Set.univ :=
    analyticOnNhd_pi_iff.2 fun i => c'.analyticOnNhd_fn _
  have hw : AnalyticOnNhd ℝ (fun p b => c'.fn (W b) p) Set.univ :=
    analyticOnNhd_pi_iff.2 fun b => c'.analyticOnNhd_fn _
  have hdiff : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type} [Fintype κ]
      {g : (κ → ℝ) → E}, AnalyticOnNhd ℝ g Set.univ → Differentiable ℝ g :=
    fun hg x => (hg x (Set.mem_univ _)).differentiableAt
  -- the coordinates `t` and `x` of a point `(x, t)`, as linear maps
  let l : (Option ι → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℝ) none
  let L : (Option ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option ι => ℝ) (some i)
  have hyL : AnalyticOnNhd ℝ (fun p : Option ι → ℝ => c.y (Fin.last q) fun i => p (some i))
      Set.univ := fun p _ =>
    AnalyticAt.comp (g := c.y (Fin.last q)) (f := L) (hy (L p) (Set.mem_univ _)) (L.analyticAt p)
  have hh : AnalyticOnNhd ℝ
      (fun p : Option ι → ℝ => p none - c.y (Fin.last q) fun i => p (some i)) Set.univ :=
    fun p hp => (l.analyticAt p).fun_sub (hyL p hp)
  -- at the zeros of `t - y_q(x)` its derivative is the covector `W`
  have hwh : ∀ p : Option ι → ℝ, (p none - c.y (Fin.last q) fun i => p (some i)) = 0 → ∀ b,
      fderiv ℝ (fun p : Option ι → ℝ => p none - c.y (Fin.last q) fun i => p (some i)) p
        (Pi.single b 1) = c'.fn (W b) p := by
    intro p hp b
    have h1 : fderiv ℝ (fun p : Option ι → ℝ => p none - c.y (Fin.last q) fun i => p (some i)) p
        = l - fderiv ℝ (fun p : Option ι → ℝ => c.y (Fin.last q) fun i => p (some i)) p :=
      (l.hasFDerivAt.fun_sub (hdiff hyL p).hasFDerivAt).fderiv
    rw [h1]
    show (Pi.single b (1 : ℝ) : Option ι → ℝ) none -
      fderiv ℝ (fun p : Option ι → ℝ => c.y (Fin.last q) fun i => p (some i)) p
        (Pi.single b 1) = _
    rw [fderiv_comp_reindex_kh some p (hdiff hy _)]
    rcases b with _ | i
    · have h2 : (fun i : ι => (Pi.single none (1 : ℝ) : Option ι → ℝ) (some i)) = 0 := by
        funext i
        simp
      rw [h2, map_zero]
      simp [W, PfaffianChain.fn]
    · have h2 : (fun j : ι => (Pi.single (some i) (1 : ℝ) : Option ι → ℝ) (some j))
          = Pi.single i 1 := by
        funext j
        simp [Pi.single_apply]
      have h3 : c'.fn (W (some i)) p = -c'.fn (ρ (c.D (Fin.last q) i)) p :=
        map_neg (MvPolynomial.eval _) _
      rw [h2, c.deriv_eq, h3, hρ _ p (sub_eq_zero.1 hp)]
      simp [PfaffianChain.fn]
  refine (encard_nondegZeros_le_consOption_kh (hdiff hF) (hdiff hy) fun x => ?_).trans
    (encard_nondegZeros_le_of_rolle hF hh hw hwh (hN₁ _ hd) (hN₂ _ hd))
  funext i
  exact hρ (P i) (consOption (c.y (Fin.last q) x) x) rfl

/-- **Khovanskii's theorem, without the number:** the bound exists for every chain and every degree.
Here it may depend on the chain; Khovanskii's number depends only on the length of the chain, on
the degrees and on the number of variables. -/
theorem khovanskiiBound (q : ℕ) : KhovanskiiBound q := by
  induction q with
  | zero => exact khovanskiiBound_zero
  | succ q hq => exact khovanskiiBound_succ hq

end Skips
