import SkipsLean.Imports

/-!
# Pfaffian chains and Pfaffian functions

A Pfaffian chain on `ℝ^ι` is a sequence of real-analytic functions `y_0, …, y_{q-1}` such that
every partial derivative of `y_k` is a polynomial in the variables and in `y_0, …, y_k` (A. G.
Khovanskii). A Pfaffian function is a polynomial in the variables and in the functions of a chain.
The exponential function, `tanh`, the logistic function, the normal density and the normal
distribution function are Pfaffian on `ℝ`.

This file has the definitions and the operations that keep the class: sums, products, functions of
one variable from a chain, and the reciprocals of a positive function and of its square root.
-/

namespace Skips

open MvPolynomial

/-- **A Pfaffian chain of length `q` on `ℝ^ι`.** -/
structure PfaffianChain (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) where
  /-- the functions of the chain -/
  y : Fin q → (ι → ℝ) → ℝ
  /-- `D k i` is the polynomial that gives the partial derivative of `y k` in the variable `i` -/
  D : Fin q → ι → MvPolynomial (ι ⊕ Fin q) ℝ
  /-- `D k i` contains only the variables and `y 0, …, y k` -/
  triangular : ∀ k i, D k i ∈ supported ℝ {s : ι ⊕ Fin q | ∀ j, s = Sum.inr j → j ≤ k}
  /-- the functions are real-analytic -/
  analytic : ∀ k, AnalyticOnNhd ℝ (y k) Set.univ
  /-- the partial derivatives -/
  deriv_eq : ∀ k x i, fderiv ℝ (y k) x (Pi.single i 1) = eval (Sum.elim x fun j => y j x) (D k i)

/-- The derivative of a polynomial in differentiable functions `Y s`. -/
private theorem hasFDerivAt_eval_pf {σ E : Type*} [Fintype σ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Y : σ → E → ℝ} {Y' : σ → E →L[ℝ] ℝ} {x : E}
    (hY : ∀ s, HasFDerivAt (Y s) (Y' s) x) (P : MvPolynomial σ ℝ) :
    HasFDerivAt (fun z => eval (fun s => Y s z) P)
      (∑ s, eval (fun s => Y s x) (pderiv s P) • Y' s) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a x
  | add p q hp hq => simpa [add_smul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p s hp =>
    have h := hp.fun_mul (hY s)
    simp only [map_mul, eval_X]
    refine h.congr_fderiv ?_
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval_X, add_smul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [smul_smul, mul_comm]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts
        simp [Pi.single_eq_of_ne hts.symm]
      · simp

/-- A polynomial in analytic functions is analytic. -/
private theorem analyticOnNhd_eval_pf {σ E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Y : σ → E → ℝ} (hY : ∀ s, AnalyticOnNhd ℝ (Y s) Set.univ)
    (P : MvPolynomial σ ℝ) : AnalyticOnNhd ℝ (fun z => eval (fun s => Y s z) P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p s hp =>
    have h : AnalyticOnNhd ℝ (fun z => eval (fun s => Y s z) p * Y s z) Set.univ :=
      fun x hx => (hp x hx).fun_mul (hY s x hx)
    simpa using h

/-- A partial derivative does not raise the total degree. -/
private theorem totalDegree_pderiv_le_pf {σ : Type*} (s : σ) (P : MvPolynomial σ ℝ) :
    (pderiv s P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hm))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ _ _ h => h) (fun _ _ => rfl)

/-- Substitution keeps the polynomials in given sets of variables. -/
private theorem aeval_mem_supported_pf {σ τ : Type*} {s : Set σ} {t : Set τ}
    {f : σ → MvPolynomial τ ℝ} (h : ∀ i ∈ s, f i ∈ supported ℝ t) {p : MvPolynomial σ ℝ}
    (hp : p ∈ supported ℝ s) : aeval f p ∈ supported ℝ t := by
  have h1 : supported ℝ s ≤ (supported ℝ t).comap (aeval f) := by
    rw [supported_eq_adjoin_X, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    simpa using h i hi
  exact h1 hp

private theorem rename_eq_aeval_pf {σ τ : Type*} (f : σ → τ) (p : MvPolynomial σ ℝ) :
    rename f p = aeval (fun i => (X (f i) : MvPolynomial τ ℝ)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp]

private theorem rename_mem_supported_pf {σ τ : Type*} {s : Set σ} {t : Set τ}
    {f : σ → τ} (h : ∀ i ∈ s, f i ∈ t) {p : MvPolynomial σ ℝ}
    (hp : p ∈ supported ℝ s) : rename f p ∈ supported ℝ t :=
by
  rw [rename_eq_aeval_pf]
  exact aeval_mem_supported_pf (fun i hi => X_mem_supported.2 (h i hi)) hp

namespace PfaffianChain

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (c : PfaffianChain ι q)

/-- The function given by a polynomial in the variables and in the functions of the chain. -/
noncomputable def fn (P : MvPolynomial (ι ⊕ Fin q) ℝ) (x : ι → ℝ) : ℝ :=
  eval (Sum.elim x fun j => c.y j x) P

/-- The polynomial of the partial derivative of `c.fn P` in the variable `i`. -/
noncomputable def pd (i : ι) (P : MvPolynomial (ι ⊕ Fin q) ℝ) : MvPolynomial (ι ⊕ Fin q) ℝ :=
  pderiv (Sum.inl i) P + ∑ k, pderiv (Sum.inr k) P * c.D k i

/-- The variables and the functions of the chain, as one family. -/
private def fam_pf (s : ι ⊕ Fin q) (x : ι → ℝ) : ℝ := Sum.elim x (fun j => c.y j x) s

private theorem analyticOnNhd_fam_pf (s : ι ⊕ Fin q) : AnalyticOnNhd ℝ (c.fam_pf s) Set.univ := by
  rcases s with i | k
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticOnNhd _
  · exact c.analytic k

/-- The functions `c.fn P` are real-analytic. -/
theorem analyticOnNhd_fn (P : MvPolynomial (ι ⊕ Fin q) ℝ) :
    AnalyticOnNhd ℝ (c.fn P) Set.univ :=
  analyticOnNhd_eval_pf c.analyticOnNhd_fam_pf P

/-- The partial derivatives of `c.fn P` are the functions `c.fn (c.pd i P)`. -/
theorem fderiv_fn (P : MvPolynomial (ι ⊕ Fin q) ℝ) (x : ι → ℝ) (i : ι) :
    fderiv ℝ (c.fn P) x (Pi.single i 1) = c.fn (c.pd i P) x := by
  have h := hasFDerivAt_eval_pf (x := x)
    (fun s => ((c.analyticOnNhd_fam_pf s) x (Set.mem_univ x)).differentiableAt.hasFDerivAt) P
  have h1 : fderiv ℝ (c.fn P) x = _ := h.fderiv
  have hi : ∀ j : ι, fderiv ℝ (c.fam_pf (Sum.inl j)) x (Pi.single i 1)
      = (Pi.single i (1 : ℝ) : ι → ℝ) j := fun j => by
    have h2 : fderiv ℝ (c.fam_pf (Sum.inl j)) x
        = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).hasFDerivAt.fderiv
    rw [h2]; rfl
  have hk : ∀ k : Fin q, fderiv ℝ (c.fam_pf (Sum.inr k)) x (Pi.single i 1)
      = eval (Sum.elim x fun j => c.y j x) (c.D k i) := fun k => c.deriv_eq k x i
  have h2 : fderiv ℝ (c.fn P) x (Pi.single i 1)
      = ∑ s, c.fn (pderiv s P) x * fderiv ℝ (c.fam_pf s) x (Pi.single i 1) := by
    rw [h1, _root_.sum_apply]; rfl
  rw [h2, Fintype.sum_sum_type]
  simp only [hi, hk]
  simp only [fn, pd, map_add, map_sum, map_mul]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · simp

/-- The degree of the polynomial of a partial derivative grows by a number that depends only on the
chain. -/
theorem exists_totalDegree_pd_le :
    ∃ e : ℕ, ∀ (P : MvPolynomial (ι ⊕ Fin q) ℝ) (i : ι),
      (c.pd i P).totalDegree ≤ P.totalDegree + e := by
  refine ⟨∑ k, ∑ i, (c.D k i).totalDegree, fun P i => ?_⟩
  refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_finsetSum_le fun k _ => ?_))
  · exact (totalDegree_pderiv_le_pf _ P).trans (Nat.le_add_right _ _)
  · refine (totalDegree_mul _ _).trans (add_le_add (totalDegree_pderiv_le_pf _ P) ?_)
    have h1 : (c.D k i).totalDegree ≤ ∑ i, (c.D k i).totalDegree :=
      Finset.single_le_sum (f := fun i => (c.D k i).totalDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    exact h1.trans (Finset.single_le_sum (f := fun k => ∑ i, (c.D k i).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))

/-- **Append functions to a chain.** The new functions `z` may use the old chain and, in their
order, each other. -/
private theorem append_pf {q' : ℕ} (z : Fin q' → (ι → ℝ) → ℝ)
    (hz : ∀ k, AnalyticOnNhd ℝ (z k) Set.univ)
    (E : Fin q' → ι → MvPolynomial (ι ⊕ (Fin q ⊕ Fin q')) ℝ)
    (hE : ∀ k i, E k i ∈ supported ℝ
      {s : ι ⊕ (Fin q ⊕ Fin q') | ∀ j, s = Sum.inr (Sum.inr j) → j ≤ k})
    (hd : ∀ k x i, fderiv ℝ (z k) x (Pi.single i 1)
      = eval (Sum.elim x (Sum.elim (fun j => c.y j x) fun j => z j x)) (E k i)) :
    ∃ c' : PfaffianChain ι (q + q'), (∀ k, c'.y (Fin.castAdd q' k) = c.y k) ∧
      ∀ k, c'.y (Fin.natAdd q k) = z k := by
  -- the names of the variables of the long chain
  let ren : ι ⊕ (Fin q ⊕ Fin q') → ι ⊕ Fin (q + q') := Sum.map id finSumFinEquiv
  let y' : Fin (q + q') → (ι → ℝ) → ℝ := fun k => Sum.elim c.y z (finSumFinEquiv.symm k)
  let D₀ : Fin q ⊕ Fin q' → ι → MvPolynomial (ι ⊕ (Fin q ⊕ Fin q')) ℝ :=
    Sum.elim (fun k i => rename (Sum.map id Sum.inl) (c.D k i)) E
  have hy : ∀ s, y' (finSumFinEquiv s) = Sum.elim c.y z s := fun s => by simp [y']
  have hev : ∀ (x : ι → ℝ) (Q : MvPolynomial (ι ⊕ (Fin q ⊕ Fin q')) ℝ),
      eval (Sum.elim x fun j => y' j x) (rename ren Q)
        = eval (Sum.elim x (Sum.elim (fun j => c.y j x) fun j => z j x)) Q := fun x Q => by
    rw [eval_rename]
    congr 2
    funext s
    rcases s with i | j | j
    · rfl
    · exact congrFun (hy (Sum.inl j)) x
    · exact congrFun (hy (Sum.inr j)) x
  let c' : PfaffianChain ι (q + q') :=
    { y := y'
      D := fun k i => rename ren (D₀ (finSumFinEquiv.symm k) i)
      triangular := by
        intro k i
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
        rw [Equiv.symm_apply_apply]
        rcases s with k | k
        · refine rename_mem_supported_pf (s := Set.range (Sum.map id Sum.inl) ∩
            {s | ∀ j, s = Sum.inr (Sum.inl j) → j ≤ k}) ?_
            (rename_mem_supported_pf ?_ (c.triangular k i))
          · rintro _ ⟨⟨s, rfl⟩, h⟩ j hj
            rcases s with i | l
            · exact absurd hj (by simp [ren])
            · have h1 : l ≤ k := h l rfl
              have h2 : Fin.castAdd q' l = j := by simpa [ren] using hj
              rw [← h2]
              exact h1
          · rintro s hs
            refine ⟨⟨s, rfl⟩, fun j hj => ?_⟩
            rcases s with i | l
            · exact absurd hj (by simp)
            · exact hs j (by simpa using hj)
        · refine rename_mem_supported_pf ?_ (hE k i)
          rintro (i | l | l) h j hj
          · exact absurd hj (by simp [ren])
          · have h2 : Fin.castAdd q' l = j := by simpa [ren] using hj
            rw [← h2, finSumFinEquiv_apply_right, Fin.le_def]
            simp only [Fin.val_castAdd, Fin.val_natAdd]
            omega
          · have h1 : l ≤ k := h l rfl
            have h2 : Fin.natAdd q l = j := by simpa [ren] using hj
            rw [← h2]
            simpa using h1
      analytic := by
        intro k
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
        rw [hy]
        rcases s with k | k
        · exact c.analytic k
        · exact hz k
      deriv_eq := by
        intro k x i
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
        rw [hy, hev, Equiv.symm_apply_apply]
        rcases s with k | k
        · refine (c.deriv_eq k x i).trans ?_
          show _ = eval _ (rename _ _)
          rw [eval_rename]
          congr 2
          funext s
          rcases s with i | j <;> rfl
        · exact hd k x i }
  exact ⟨c', fun k => hy (Sum.inl k), fun k => hy (Sum.inr k)⟩

/-- A function of a chain is a function of every longer chain. -/
private theorem fn_rename_pf {q' : ℕ} {c : PfaffianChain ι q} {c' : PfaffianChain ι q'}
    {e : Fin q → Fin q'} (h : ∀ k, c'.y (e k) = c.y k) (P : MvPolynomial (ι ⊕ Fin q) ℝ) :
    c'.fn (rename (Sum.map id e) P) = c.fn P := by
  funext x
  unfold fn
  rw [eval_rename]
  congr 2
  funext s
  rcases s with i | j
  · rfl
  · exact congrFun (h j) x

/-- One chain for two chains. -/
private theorem merge_pf {q' : ℕ} (c' : PfaffianChain ι q') :
    ∃ c'' : PfaffianChain ι (q + q'), (∀ k, c''.y (Fin.castAdd q' k) = c.y k) ∧
      ∀ k, c''.y (Fin.natAdd q k) = c'.y k := by
  refine c.append_pf c'.y c'.analytic
    (fun k i => rename (Sum.map id Sum.inr) (c'.D k i)) ?_ ?_
  · intro k i
    refine rename_mem_supported_pf ?_ (c'.triangular k i)
    rintro (i | l) h j hj
    · exact absurd hj (by simp)
    · exact h j (by simpa using hj)
  · intro k x i
    rw [c'.deriv_eq, eval_rename]
    congr 2
    funext s
    rcases s with i | j <;> rfl

/-- The chain of length `0`. -/
private def empty_pf : PfaffianChain ι 0 where
  y k := k.elim0
  D k := k.elim0
  triangular k := k.elim0
  analytic k := k.elim0
  deriv_eq k := k.elim0

end PfaffianChain

/-- **A Pfaffian function on `ℝ^ι`:** a polynomial in the variables and in the functions of a
Pfaffian chain. -/
def IsPfaffian {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → ℝ) → ℝ) : Prop :=
  ∃ (q : ℕ) (c : PfaffianChain ι q) (P : MvPolynomial (ι ⊕ Fin q) ℝ), g = c.fn P

namespace IsPfaffian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g g' : (ι → ℝ) → ℝ}

/-- **Finitely many Pfaffian functions are polynomials in one chain.** -/
theorem exists_chain {κ : Type*} [Finite κ] {G : κ → (ι → ℝ) → ℝ} (hG : ∀ k, IsPfaffian (G k)) :
    ∃ (q : ℕ) (c : PfaffianChain ι q), ∀ k, ∃ P : MvPolynomial (ι ⊕ Fin q) ℝ, G k = c.fn P := by
  classical
  have := Fintype.ofFinite κ
  -- induction on the set of the functions that are done
  suffices h : ∀ s : Finset κ, ∃ (q : ℕ) (c : PfaffianChain ι q), ∀ k ∈ s,
      ∃ P : MvPolynomial (ι ⊕ Fin q) ℝ, G k = c.fn P by
    obtain ⟨q, c, hc⟩ := h Finset.univ
    exact ⟨q, c, fun k => hc k (Finset.mem_univ k)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, PfaffianChain.empty_pf, by simp⟩
  | insert a s _ ih =>
    obtain ⟨q, c, hc⟩ := ih
    obtain ⟨q', c', P', hP'⟩ := hG a
    obtain ⟨c'', h1, h2⟩ := c.merge_pf c'
    refine ⟨q + q', c'', fun k hk => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact ⟨_, hP'.trans (PfaffianChain.fn_rename_pf h2 P').symm⟩
    · obtain ⟨P, hP⟩ := hc k hk
      exact ⟨_, hP.trans (PfaffianChain.fn_rename_pf h1 P).symm⟩

theorem analyticOnNhd (hg : IsPfaffian g) : AnalyticOnNhd ℝ g Set.univ := by
  obtain ⟨q, c, P, rfl⟩ := hg
  exact c.analyticOnNhd_fn P

/-- A constant is Pfaffian. -/
theorem const (a : ℝ) : IsPfaffian fun _ : ι → ℝ => a :=
  ⟨0, PfaffianChain.empty_pf, C a, by funext x; simp [PfaffianChain.fn]⟩

/-- A coordinate is Pfaffian. -/
theorem coord (i : ι) : IsPfaffian fun x : ι → ℝ => x i :=
  ⟨0, PfaffianChain.empty_pf, X (Sum.inl i), by funext x; simp [PfaffianChain.fn]⟩

/-- Two functions from one chain. -/
private theorem exists_pair_pf (hg : IsPfaffian g) (hg' : IsPfaffian g') :
    ∃ (q : ℕ) (c : PfaffianChain ι q) (P P' : MvPolynomial (ι ⊕ Fin q) ℝ),
      g = c.fn P ∧ g' = c.fn P' := by
  obtain ⟨q, c, P, rfl⟩ := hg
  obtain ⟨q', c', P', rfl⟩ := hg'
  obtain ⟨c'', h1, h2⟩ := c.merge_pf c'
  exact ⟨_, c'', _, _, (PfaffianChain.fn_rename_pf h1 P).symm,
    (PfaffianChain.fn_rename_pf h2 P').symm⟩

/-- A sum of Pfaffian functions is Pfaffian. -/
theorem add (hg : IsPfaffian g) (hg' : IsPfaffian g') : IsPfaffian fun x => g x + g' x := by
  obtain ⟨q, c, P, P', rfl, rfl⟩ := exists_pair_pf hg hg'
  exact ⟨q, c, P + P', by funext x; simp [PfaffianChain.fn]⟩

/-- A product of Pfaffian functions is Pfaffian. -/
theorem mul (hg : IsPfaffian g) (hg' : IsPfaffian g') : IsPfaffian fun x => g x * g' x := by
  obtain ⟨q, c, P, P', rfl, rfl⟩ := exists_pair_pf hg hg'
  exact ⟨q, c, P * P', by funext x; simp [PfaffianChain.fn]⟩

/-- A finite sum of Pfaffian functions is Pfaffian. -/
theorem sum {κ : Type*} (s : Finset κ) {G : κ → (ι → ℝ) → ℝ} (hG : ∀ k ∈ s, IsPfaffian (G k)) :
    IsPfaffian fun x => ∑ k ∈ s, G k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (ι := ι) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hG a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hG k (Finset.mem_insert_of_mem hk))

/-- A change of the names of the variables. -/
theorem comp_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι → ι')
    (hg : IsPfaffian g) : IsPfaffian fun x : ι' → ℝ => g fun i => x (e i) := by
  obtain ⟨q, c, P, rfl⟩ := hg
  -- the change of variables is a linear map
  let L : (ι' → ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)
  have hL : ∀ i', L (Pi.single i' 1) = ∑ i with e i = i', Pi.single i (1 : ℝ) := fun i' => by
    funext j
    have h1 : L (Pi.single i' 1) j = (Pi.single i' (1 : ℝ) : ι' → ℝ) (e j) := rfl
    rw [h1, Finset.sum_apply, Finset.sum_filter, Pi.single_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · simp
  have hev : ∀ (x : ι' → ℝ) (Q : MvPolynomial (ι ⊕ Fin q) ℝ),
      eval (Sum.elim x fun j => c.y j (L x)) (rename (Sum.map e id) Q)
        = eval (Sum.elim (L x) fun j => c.y j (L x)) Q := fun x Q => by
    rw [eval_rename]
    congr 2
    funext s
    rcases s with i | j <;> rfl
  let c' : PfaffianChain ι' q :=
    { y := fun k x => c.y k (L x)
      D := fun k i' => ∑ i with e i = i', rename (Sum.map e id) (c.D k i)
      triangular := fun k i' => by
        refine Subalgebra.sum_mem _ fun i _ => rename_mem_supported_pf ?_ (c.triangular k i)
        rintro (i | l) h j hj
        · exact absurd hj (by simp)
        · exact h j (by simpa using hj)
      analytic := fun k x _ => by
        have h := (c.analytic k (L x) (Set.mem_univ _)).comp (L.analyticAt x)
        exact h
      deriv_eq := fun k x i' => by
        have h1 : HasFDerivAt (fun x => c.y k (L x)) ((fderiv ℝ (c.y k) (L x)).comp L) x :=
          (c.analytic k (L x) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp x L.hasFDerivAt
        rw [h1.fderiv, ContinuousLinearMap.comp_apply, hL, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [c.deriv_eq, hev] }
  exact ⟨q, c', rename (Sum.map e id) P, funext fun x => (hev x P).symm⟩

/-- The value of a renamed polynomial in the longer chain. -/
private theorem eval_rename_inl_pf {q q' : ℕ} (c : PfaffianChain ι q) (x : ι → ℝ) (w : Fin q' → ℝ)
    (Q : MvPolynomial (ι ⊕ Fin q) ℝ) :
    eval (Sum.elim x (Sum.elim (fun j => c.y j x) w)) (rename (Sum.map id Sum.inl) Q)
      = c.fn Q x := by
  unfold PfaffianChain.fn
  rw [eval_rename]
  congr 2
  funext s
  rcases s with i | j <;> rfl

/-- **A Pfaffian function of one variable after a Pfaffian function.** -/
theorem comp_one {σ : (Unit → ℝ) → ℝ} (hσ : IsPfaffian σ) (hg : IsPfaffian g) :
    IsPfaffian fun x => σ fun _ => g x := by
  have hga := hg.analyticOnNhd
  obtain ⟨q', s, Q, rfl⟩ := hσ
  obtain ⟨q, c, P, rfl⟩ := hg
  -- `u x` is the point of `ℝ^Unit` with the coordinate `g x`
  have hu : AnalyticOnNhd ℝ (fun x (_ : Unit) => c.fn P x) Set.univ :=
    fun x hx => analyticAt_pi_iff.2 fun _ => hga x hx
  -- the polynomial `Q (g, y')` in the variables of the long chain
  let sub : Unit ⊕ Fin q' → MvPolynomial (ι ⊕ (Fin q ⊕ Fin q')) ℝ :=
    Sum.elim (fun _ => rename (Sum.map id Sum.inl) P) fun j => X (Sum.inr (Sum.inr j))
  have hsub : ∀ (x : ι → ℝ) (R : MvPolynomial (Unit ⊕ Fin q') ℝ),
      eval (Sum.elim x (Sum.elim (fun j => c.y j x) fun j => s.y j fun _ => c.fn P x))
        (aeval sub R) = s.fn R fun _ => c.fn P x := fun x R => by
    induction R using MvPolynomial.induction_on with
    | C a => simp [PfaffianChain.fn]
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq]
      simp only [PfaffianChain.fn, map_add]
    | mul_X p t hp =>
      rw [map_mul, map_mul, hp, aeval_X]
      simp only [PfaffianChain.fn, map_mul, eval_X]
      congr 1
      rcases t with t | j
      · exact eval_rename_inl_pf c x _ P
      · simp [sub]
  obtain ⟨c', h1, h2⟩ := c.append_pf (fun k x => s.y k fun _ => c.fn P x)
    (fun k x hx => by
      have h := (s.analytic k _ (Set.mem_univ _)).comp (hu x hx)
      exact h)
    (fun k i => aeval sub (s.D k ()) * rename (Sum.map id Sum.inl) (c.pd i P))
    (fun k i => by
      refine Subalgebra.mul_mem _ (aeval_mem_supported_pf ?_ (s.triangular k ())) ?_
      · rintro (t | l) h
        · refine rename_mem_supported_pf (s := Set.univ) ?_ (by rw [supported_univ]; trivial)
          rintro (i | l) - j hj <;> simp at hj
        · refine X_mem_supported.2 fun j hj => h j ?_
          simpa using hj
      · refine rename_mem_supported_pf (s := Set.univ) ?_ (by rw [supported_univ]; trivial)
        rintro (i | l) - j hj <;> simp at hj)
    (fun k x i => by
      have hgx := (hga x (Set.mem_univ x)).differentiableAt.hasFDerivAt
      have h1 : HasFDerivAt (fun x (_ : Unit) => c.fn P x)
          (ContinuousLinearMap.pi fun _ => fderiv ℝ (c.fn P) x) x :=
        hasFDerivAt_pi.2 fun _ => hgx
      have h2 : HasFDerivAt (fun x => s.y k fun _ => c.fn P x)
          ((fderiv ℝ (s.y k) fun _ => c.fn P x).comp
            (ContinuousLinearMap.pi fun _ => fderiv ℝ (c.fn P) x)) x :=
        (s.analytic k _ (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp x h1
      have h3 : (ContinuousLinearMap.pi fun _ : Unit => fderiv ℝ (c.fn P) x) (Pi.single i 1)
          = c.fn (c.pd i P) x • Pi.single () 1 := by
        funext t
        have h4 : (ContinuousLinearMap.pi fun _ : Unit => fderiv ℝ (c.fn P) x) (Pi.single i 1) t
            = fderiv ℝ (c.fn P) x (Pi.single i 1) := rfl
        rw [h4, c.fderiv_fn]
        simp
      rw [h2.fderiv, ContinuousLinearMap.comp_apply, h3, map_smul, s.deriv_eq, map_mul, hsub,
        eval_rename_inl_pf, smul_eq_mul, mul_comm]
      rfl)
  refine ⟨_, c', rename (Sum.map id finSumFinEquiv) (aeval sub Q), funext fun x => ?_⟩
  rw [← hsub x Q]
  unfold PfaffianChain.fn
  rw [eval_rename]
  congr 2
  funext t
  rcases t with i | j | j
  · rfl
  · exact (congrFun (h1 j) x).symm
  · exact (congrFun (h2 j) x).symm

/-- Append one function `z` whose partial derivatives are polynomials in the variables, the chain
and `z`. -/
private theorem of_deriv_pf {q : ℕ} (c : PfaffianChain ι q) {z : (ι → ℝ) → ℝ}
    (hz : AnalyticOnNhd ℝ z Set.univ) (E : ι → MvPolynomial (ι ⊕ (Fin q ⊕ Fin 1)) ℝ)
    (hd : ∀ x i, fderiv ℝ z x (Pi.single i 1)
      = eval (Sum.elim x (Sum.elim (fun j => c.y j x) fun _ => z x)) (E i)) : IsPfaffian z := by
  obtain ⟨c', -, h2⟩ := c.append_pf (q' := 1) (fun _ => z) (fun _ => hz) (fun _ => E)
    (fun k i => by
      have h : {s : ι ⊕ (Fin q ⊕ Fin 1) | ∀ j, s = Sum.inr (Sum.inr j) → j ≤ k} = Set.univ :=
        Set.eq_univ_of_forall fun s j _ => (Subsingleton.elim j k).le
      rw [h, supported_univ]
      trivial)
    (fun _ => hd)
  refine ⟨q + 1, c', X (Sum.inr (Fin.natAdd q 0)), ?_⟩
  funext x
  simp [PfaffianChain.fn, h2]

private theorem eval_aeval_X_pf {σ : Type*} (v : σ → ℝ) (s : σ) (R : Polynomial ℝ) :
    eval v (Polynomial.aeval (X s : MvPolynomial σ ℝ) R) = R.eval (v s) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial]

/-- **A function `φ ∘ g` with `φ' (g x) = R(φ (g x))` for a polynomial `R`.** -/
private theorem comp_ode_pf (hg : IsPfaffian g) {φ : ℝ → ℝ} (R : Polynomial ℝ)
    (hφ : ∀ x, AnalyticAt ℝ φ (g x)) (hR : ∀ x, HasDerivAt φ (R.eval (φ (g x))) (g x)) :
    IsPfaffian fun x => φ (g x) := by
  have hga := hg.analyticOnNhd
  obtain ⟨q, c, P, hP⟩ := hg
  have hz : AnalyticOnNhd ℝ (fun x => φ (g x)) Set.univ := fun x hx => by
    have h := (hφ x).comp (hga x hx)
    exact h
  refine of_deriv_pf c hz
    (fun i => Polynomial.aeval (X (Sum.inr (Sum.inr 0))) R *
      rename (Sum.map id Sum.inl) (c.pd i P)) fun x i => ?_
  have h1 : HasFDerivAt (fun x => φ (g x)) (R.eval (φ (g x)) • fderiv ℝ g x) x :=
    (hR x).comp_hasFDerivAt x (hga x (Set.mem_univ x)).differentiableAt.hasFDerivAt
  have h2 : fderiv ℝ g x (Pi.single i 1) = c.fn (c.pd i P) x := by
    rw [hP, c.fderiv_fn]
  rw [h1.fderiv, map_mul, eval_rename_inl_pf, _root_.smul_apply, h2, smul_eq_mul, eval_aeval_X_pf]
  rfl

/-- The reciprocal of a function without zeros. -/
theorem inv (hg : IsPfaffian g) (h0 : ∀ x, g x ≠ 0) : IsPfaffian fun x => (g x)⁻¹ := by
  refine hg.comp_ode_pf (φ := fun t => t⁻¹) (-Polynomial.X ^ 2)
    (fun x => analyticAt_inv (h0 x)) fun x => ?_
  refine (hasDerivAt_inv (h0 x)).congr_deriv ?_
  simp

/-- The reciprocal of the square root of a positive function. -/
theorem inv_sqrt (hg : IsPfaffian g) (h0 : ∀ x, 0 < g x) :
    IsPfaffian fun x => (Real.sqrt (g x))⁻¹ := by
  refine hg.comp_ode_pf (φ := fun t => (Real.sqrt t)⁻¹)
    (Polynomial.C (-(1 / 2)) * Polynomial.X ^ 3)
    (fun x => ((Real.contDiffAt_sqrt (n := ⊤) (h0 x).ne').analyticAt).inv
      (Real.sqrt_pos.2 (h0 x)).ne') fun x => ?_
  have hs := Real.sqrt_pos.2 (h0 x)
  refine ((Real.hasDerivAt_sqrt (h0 x).ne').fun_inv hs.ne').congr_deriv ?_
  simp
  field_simp

/-- The exponential of a Pfaffian function is Pfaffian. -/
theorem exp (hg : IsPfaffian g) : IsPfaffian fun x => Real.exp (g x) := by
  refine hg.comp_ode_pf (φ := Real.exp) Polynomial.X
    (fun x => analyticAt_rexp) fun x => ?_
  simpa using Real.hasDerivAt_exp (g x)

end IsPfaffian

end Skips
