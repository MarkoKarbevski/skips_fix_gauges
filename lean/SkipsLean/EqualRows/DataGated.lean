import SkipsLean.EqualRows.DataMlp
import SkipsLean.EqualRows.CountMlp
import SkipsLean.EqualRows.FreeUnits
import SkipsLean.OneBlock.Common

/-!
# The data of the step for a gated block

The note's "Proof of the step", for SwiGLU and GeGLU blocks with at least `d` hidden units.
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

universe u

variable {T : Type u} {d : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the map of a gated block, in the names of the hidden units. -/
private theorem gated_f_eq_b7 {A : Arch T d L} {k : Fin L} {σ : ℝ → ℝ} {hid : Type}
    (hb : IsGatedBlock A k σ hid) (M : Matrix T (A.r k) ℝ) :
    A.f k M = ((fun M' : Matrix T (hid ⊕ hid) ℝ =>
      (Matrix.of fun t j => σ (M' t (Sum.inl j)) * M' t (Sum.inr j) : Matrix T hid ℝ))
        (M.submatrix id hb.er.symm)).submatrix id hb.ew := by
  ext t p
  rw [hb.f_eq]
  rfl

/-- Helper: the read of a gated block: the gates `λ c_j` and the values `e_j`. -/
private def gatedRead_b7 {hid : Type} (c e : Matrix d hid ℝ) (lam : ℝ) : Matrix d (hid ⊕ hid) ℝ :=
  Matrix.of fun i => Sum.elim (fun j => lam * c i j) fun j => e i j

omit [Fintype T] [DecidableEq d] in
private theorem mul_gatedRead_inl_b7 {hid : Type} (c e : Matrix d hid ℝ) (lam : ℝ)
    (n : Matrix T d ℝ) (t : T) (j : hid) :
    (n * gatedRead_b7 c e lam) t (Sum.inl j) = lam * (n * c) t j := by
  show ∑ i, n t i * (lam * c i j) = lam * ∑ i, n t i * c i j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [Fintype T] [DecidableEq d] in
private theorem mul_gatedRead_inr_b7 {hid : Type} (c e : Matrix d hid ℝ) (lam : ℝ)
    (n : Matrix T d ℝ) (t : T) (j : hid) :
    (n * gatedRead_b7 c e lam) t (Sum.inr j) = (n * e) t j := rfl

omit [Fintype T] [DecidableEq d] in
/-- Helper: the derivative of the output of a gated block along a line. -/
private theorem hasDerivAt_gated_b7 {hid : Type} [Fintype hid] {σ σ' : ℝ → ℝ}
    (hσ : ∀ x, HasDerivAt σ (σ' x) x) (n x : Matrix T d ℝ) (R ρ : Matrix d (hid ⊕ hid) ℝ)
    (V ω : Matrix hid d ℝ) (t : T) (i : d) :
    HasDerivAt (fun τ : ℝ => ((Matrix.of fun t j =>
        σ (((n + τ • x) * (R + τ • ρ)) t (Sum.inl j)) * ((n + τ • x) * (R + τ • ρ)) t (Sum.inr j)
          : Matrix T hid ℝ) * (V + τ • ω)) t i)
      (((Matrix.of fun t j => σ' ((n * R) t (Sum.inl j)) * (x * R + n * ρ) t (Sum.inl j)
            * (n * R) t (Sum.inr j)
          + σ ((n * R) t (Sum.inl j)) * (x * R + n * ρ) t (Sum.inr j)) * V
        + (Matrix.of fun t j => σ ((n * R) t (Sum.inl j)) * (n * R) t (Sum.inr j)) * ω) t i) 0 := by
  have h0 : (n + (0 : ℝ) • x) * (R + (0 : ℝ) • ρ) = n * R := by
    rw [zero_smul, zero_smul, add_zero, add_zero]
  have h1 := hasDerivAt_mul_write_b7
    (F := fun τ : ℝ => (Matrix.of fun t j =>
        σ (((n + τ • x) * (R + τ • ρ)) t (Sum.inl j)) * ((n + τ • x) * (R + τ • ρ)) t (Sum.inr j)
          : Matrix T hid ℝ))
    (F' := Matrix.of fun t j => σ' ((n * R) t (Sum.inl j)) * (x * R + n * ρ) t (Sum.inl j)
            * (n * R) t (Sum.inr j)
          + σ ((n * R) t (Sum.inl j)) * (x * R + n * ρ) t (Sum.inr j)) (fun t j => by
      have h2 := hasDerivAt_mul_line_b7 n x R ρ t (Sum.inl j)
      have h3 := hasDerivAt_mul_line_b7 n x R ρ t (Sum.inr j)
      have h4 : HasDerivAt (fun τ : ℝ => σ (((n + τ • x) * (R + τ • ρ)) t (Sum.inl j)))
          (σ' ((n * R) t (Sum.inl j)) * (x * R + n * ρ) t (Sum.inl j)) 0 :=
        HasDerivAt.comp_of_eq (0 : ℝ) (hσ _) h2 (by rw [h0])
      have h5 := h4.fun_mul h3
      simp only [h0] at h5
      exact h5) V ω t i
  simp only [h0] at h1
  exact h1

omit [Fintype T] [DecidableEq d] in
/-- Helper: the derivative of the output of a gated block in the input, at `P = 1`, `s₁ = 0`,
`x = 1`, `λ = 1`. -/
private theorem dotGated_limit_b7 {hid : Type} [Fintype hid] (c e : Matrix d hid ℝ)
    (a : Matrix hid d ℝ) {n : Matrix T d ℝ} (he : ∀ t j, (n * e) t j = 1) (X : Matrix T d ℝ) :
    dotGated c e a 1 n (Matrix.of fun _ _ => 1)
        (Matrix.of fun t j => (Matrix.of fun _ _ => (1 : ℝ) : Matrix T hid ℝ) t j
          + 1 * ((n * c) t j * (0 : Matrix T hid ℝ) t j)) (X, 0, 0)
      = (Matrix.of fun t j => (X * c) t j + (n * c) t j * (X * e) t j) * a := by
  have e1 : n * (0 : Matrix d (hid ⊕ hid) ℝ) = 0 := Matrix.mul_zero _
  have e2 : (Matrix.of fun t j => scaledUnits c n (Matrix.of fun _ _ => 1) t j * (n * e) t j)
      * (0 : Matrix hid d ℝ) = 0 := Matrix.mul_zero _
  ext t i
  show (∑ j, (((1 : ℝ) + 1 * ((n * c) t j * 0))
      * ((X * c) t j + (1 : ℝ)⁻¹ * (n * (0 : Matrix d (hid ⊕ hid) ℝ)) t (Sum.inl j)) * (n * e) t j
      + (n * c) t j * 1 * ((X * e) t j + (n * (0 : Matrix d (hid ⊕ hid) ℝ)) t (Sum.inr j))) * a j i)
    + 1 * ((Matrix.of fun t j => scaledUnits c n (Matrix.of fun _ _ => 1) t j * (n * e) t j)
        * (0 : Matrix hid d ℝ)) t i
      = ∑ j, ((X * c) t j + (n * c) t j * (X * e) t j) * a j i
  rw [e1, e2]
  have e3 : ∀ j, (0 : Matrix T (hid ⊕ hid) ℝ) t j = 0 := fun _ => rfl
  have e4 : (0 : Matrix T d ℝ) t i = 0 := rfl
  rw [e4, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e3, e3, he]
  ring

/-- **The data of the step for a gated block**, when the gate is `σ(λ m) = λ m P` with the
derivative `P + λ m s₁`, where `P` and `s₁` are functions of a free family `w_λ(m)` with the limit
`y₀`, at which `P = 1` and `s₁ = 0`. -/
private theorem nonempty_blockData_gated_b7 {A : Arch T d L} {k : Fin L} (z : Bool)
    (hid : Type) [Fintype hid] {σ σ' : ℝ → ℝ} (hb : IsGatedBlock A k σ hid)
    (hσa : AnalyticOnNhd ℝ σ Set.univ) (hσ : ∀ x, HasDerivAt σ (σ' x) x)
    (hd : 2 ≤ Fintype.card d) (hW : Fintype.card d ≤ Fintype.card hid) (v' : d → ℝ) (hv' : v' ≠ 0)
    (O : Set (Matrix T d ℝ)) (hO : O ∈ 𝓝 (rowsEq T v')) {Y : Type u} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (y₀ : Y) {P s₁ : Y → Matrix T hid ℝ}
    (hPa : AnalyticOnNhd ℝ P Set.univ) (hsa : AnalyticOnNhd ℝ s₁ Set.univ)
    (hP0 : P y₀ = Matrix.of fun _ _ => 1) (hs0 : s₁ y₀ = 0) (hPo : IsOpenMap P)
    (wf : ℝ → Matrix T hid ℝ → Y)
    (hwf : ∀ lam : ℝ, 0 < lam → ∀ m t j, σ (lam * m t j) = lam * (m t j * P (wf lam m) t j))
    (hwf' : ∀ lam : ℝ, 0 < lam → ∀ m t j,
      σ' (lam * m t j) = P (wf lam m) t j + lam * (m t j * s₁ (wf lam m) t j))
    (hfree : ∀ (π : hid → d) (μ : hid → ℝ), (∀ (a : ℚ) (κ κ' : hid → ℚ),
        (a : ℝ) + ∑ j, (κ j : ℝ) * μ j + ∑ j, (κ' j : ℝ) * μ j ^ 2 = 0 → a = 0 ∧ κ = 0 ∧ κ' = 0) →
      ∀ B : Set (Matrix T d ℝ), IsOpen B → (∀ h ∈ B, ∀ t, h t ≠ 0) → ∀ δ : ℝ, 0 < δ →
      (∀ h ∈ B, ∀ t j, δ ≤ (chi0 z h * readCol_b7 π μ) t j) → ∀ W : Set Y, IsOpen W →
        IsPreconnected W → y₀ ∈ W →
          FreeFamily B W fun lam h => wf lam (chi0 z h * readCol_b7 π μ))
    (hcount : ∀ (c e : Matrix d hid ℝ) (a : Matrix hid d ℝ), (∀ j, (fun i => c i j) ≠ 0) →
      (∀ j, (fun i => e i j) ≠ 0) → 2 ≤ e.rank → (∀ j, a j ≠ 0) → a.rank = Fintype.card d →
      ∀ (B : Set (Matrix T d ℝ)) (W : Set Y), IsOpen B → IsPreconnected B → B.Nonempty →
      (∀ h ∈ B, ∀ t, h t ≠ 0) → IsOpen W → W.Nonempty →
      (∀ h ∈ B, ∀ y ∈ W, outGated c e a (chi0 z h) (P y) ∈ O) →
        FreeCount z B W (fun p => outGated c e a p.1 (P p.2))
          (fun p => dotGated c e a 1 p.1 (P p.2)
            (Matrix.of fun t j => P p.2 t j + 1 * ((p.1 * c) t j * s₁ p.2 t j)))
          O (symDim z d + Fintype.card hid)) :
    Nonempty (BlockData A k z (symDim z d + Fintype.card hid) O) := by
  classical
  have hdn : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights: `v = 1`, `c_j = e_{π j} + μ_j 1`, `e_j = e_{π j}`, and `a_j` with
  -- `∑ (v c_j) (v e_j) a_j = v'`, where `v e_j = 1`
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hW
  obtain ⟨π, hπ⟩ : ∃ π : hid → d, Function.Surjective π :=
    ⟨_, Function.invFun_surjective ι.injective⟩
  obtain ⟨μ, hμ0, hμ⟩ := exists_mu_b7 hid
  obtain ⟨A₀, hA₀⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (one_ne_zero : (1 : d → ℝ) ≠ 0) hv'
  obtain ⟨c, hcdef⟩ : ∃ c, c = readCol_b7 π μ := ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ : ∃ e : Matrix d hid ℝ, e = valCol_b7 π := ⟨_, rfl⟩
  have hc : ∀ j, 0 < ((1 : d → ℝ) ᵥ* c) j := fun j => by
    rw [hcdef, vecMul_readCol_b7]
    have := hμ0 j
    simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    positivity
  have he : ∀ j, ((1 : d → ℝ) ᵥ* e) j = 1 := fun j => by rw [hedef, vecMul_valCol_b7]; rfl
  obtain ⟨a, hadef⟩ : ∃ a, a = writeRow_b7 π A₀ ((1 : d → ℝ) ᵥ* c) := ⟨_, rfl⟩
  have har : a.rank = Fintype.card d := hadef ▸ rank_writeRow_b7 hπ A₀ hc
  have ha0 : ∀ j, a j ≠ 0 := hadef ▸ writeRow_ne_zero_b7 π A₀ hc
  have hv : (1 : d → ℝ) ⬝ᵥ 1 = Fintype.card d := by simp
  have hcol : ∀ (c : Matrix d hid ℝ) j, 0 < ((1 : d → ℝ) ᵥ* c) j → (fun i => c i j) ≠ 0 :=
    fun c j h2 h => by
      have h1 : ((1 : d → ℝ) ᵥ* c) j = (1 : d → ℝ) ⬝ᵥ fun i => c i j := rfl
      rw [h1, h, dotProduct_zero] at h2
      exact lt_irrefl _ h2
  have hc0 := fun j => hcol c j (hc j)
  have he0 := fun j => hcol e j (by rw [he]; exact one_pos)
  have her : 2 ≤ e.rank := hedef ▸ hd.trans (rank_valCol_b7 hπ)
  -- the derivative of the output, by powers of `λ`: `Px = P ⊙ x`, `sx = z ⊙ s₁ ⊙ x`, `zP = z ⊙ P`,
  -- `u = z ⊙ P ⊙ x`
  let Px : Matrix T d ℝ × Y → Matrix T hid ℝ := fun p => had_b7 (P p.2) (p.1 * e)
  let sx : Matrix T d ℝ × Y → Matrix T hid ℝ := fun p =>
    had_b7 (had_b7 (p.1 * c) (s₁ p.2)) (p.1 * e)
  let zP : Matrix T d ℝ × Y → Matrix T hid ℝ := fun p => scaledUnits c p.1 (P p.2)
  let u : Matrix T d ℝ × Y → Matrix T hid ℝ := fun p => had_b7 (zP p) (p.1 * e)
  let dot : ℤ → Matrix T d ℝ × Y →
      (Matrix T d ℝ × Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ) →L[ℝ] Matrix T d ℝ := fun b p =>
    laurent_b7 (pieceR_b7 (Px p) p.1 Sum.inl a)
      ((pieceX_b7 (Px p) c a + pieceR_b7 (sx p) p.1 Sum.inl a)
        + (pieceX_b7 (zP p) e a + pieceR_b7 (zP p) p.1 Sum.inr a))
      (pieceX_b7 (sx p) c a + pieceW_b7 (u p)) b
  have hdotE : ∀ lam : ℝ, 0 < lam → ∀ p q, (∑ b ∈ ({-1, 0, 1} : Finset ℤ), lam ^ b • dot b p) q
      = dotGated c e a lam p.1 (P p.2)
        (Matrix.of fun t j => P p.2 t j + lam * ((p.1 * c) t j * s₁ p.2 t j)) q :=
    fun lam hlam p q => by
    refine (sum_laurent_b7 _ _ _ lam q).trans ?_
    ext t i
    show lam⁻¹ * (∑ j, P p.2 t j * (p.1 * e) t j * (p.1 * q.2.1) t (Sum.inl j) * a j i)
      + (((∑ j, P p.2 t j * (p.1 * e) t j * (q.1 * c) t j * a j i)
        + ∑ j, (p.1 * c) t j * s₁ p.2 t j * (p.1 * e) t j * (p.1 * q.2.1) t (Sum.inl j) * a j i)
        + ((∑ j, (p.1 * c) t j * P p.2 t j * (q.1 * e) t j * a j i)
          + ∑ j, (p.1 * c) t j * P p.2 t j * (p.1 * q.2.1) t (Sum.inr j) * a j i))
      + lam * ((∑ j, (p.1 * c) t j * s₁ p.2 t j * (p.1 * e) t j * (q.1 * c) t j * a j i)
        + (u p * q.2.2) t i)
      = (∑ j, ((P p.2 t j + lam * ((p.1 * c) t j * s₁ p.2 t j))
          * ((q.1 * c) t j + lam⁻¹ * (p.1 * q.2.1) t (Sum.inl j)) * (p.1 * e) t j
          + (p.1 * c) t j * P p.2 t j * ((q.1 * e) t j + (p.1 * q.2.1) t (Sum.inr j))) * a j i)
        + lam * (u p * q.2.2) t i
    have h1 : ∑ j, ((P p.2 t j + lam * ((p.1 * c) t j * s₁ p.2 t j))
          * ((q.1 * c) t j + lam⁻¹ * (p.1 * q.2.1) t (Sum.inl j)) * (p.1 * e) t j
          + (p.1 * c) t j * P p.2 t j * ((q.1 * e) t j + (p.1 * q.2.1) t (Sum.inr j))) * a j i
        = lam⁻¹ * (∑ j, P p.2 t j * (p.1 * e) t j * (p.1 * q.2.1) t (Sum.inl j) * a j i)
          + (∑ j, P p.2 t j * (p.1 * e) t j * (q.1 * c) t j * a j i)
          + (∑ j, (p.1 * c) t j * s₁ p.2 t j * (p.1 * e) t j * (p.1 * q.2.1) t (Sum.inl j) * a j i)
          + (∑ j, (p.1 * c) t j * P p.2 t j * (q.1 * e) t j * a j i)
          + (∑ j, (p.1 * c) t j * P p.2 t j * (p.1 * q.2.1) t (Sum.inr j) * a j i)
          + lam * ∑ j, (p.1 * c) t j * s₁ p.2 t j * (p.1 * e) t j * (q.1 * c) t j * a j i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
      linear_combination
        ((p.1 * c) t j * s₁ p.2 t j * (p.1 * e) t j * (p.1 * q.2.1) t (Sum.inl j) * a j i) * h2
    rw [h1]
    ring
  have hfst : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Y => p.1) Set.univ := analyticOnNhd_fst
  have hP : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Y => P p.2) Set.univ :=
    hPa.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hs : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Y => s₁ p.2) Set.univ :=
    hsa.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hz : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Y => p.1 * c) Set.univ :=
    analyticOnNhd_mul_b7 hfst analyticOnNhd_const
  have hx : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Y => p.1 * e) Set.univ :=
    analyticOnNhd_mul_b7 hfst analyticOnNhd_const
  have hPx : AnalyticOnNhd ℝ Px Set.univ := analyticOnNhd_had_b7 hP hx
  have hsx : AnalyticOnNhd ℝ sx Set.univ := analyticOnNhd_had_b7 (analyticOnNhd_had_b7 hz hs) hx
  have hzP : AnalyticOnNhd ℝ zP Set.univ := analyticOnNhd_had_b7 hz hP
  have hu : AnalyticOnNhd ℝ u Set.univ := analyticOnNhd_had_b7 hzP hx
  have hfa : AnalyticOnNhd ℝ (fun M' : Matrix T (hid ⊕ hid) ℝ =>
      (Matrix.of fun t j => σ (M' t (Sum.inl j)) * M' t (Sum.inr j) : Matrix T hid ℝ))
      Set.univ := analyticOnNhd_of_entry_b7 fun t j =>
    (hσa.comp (analyticOnNhd_entry_b7 analyticOnNhd_id t (Sum.inl j)) (Set.mapsTo_univ _ _)).mul
      (analyticOnNhd_entry_b7 analyticOnNhd_id t (Sum.inr j))
  -- the output of the hidden units is `λ u`
  have hmap : ∀ (n : Matrix T d ℝ) (lam : ℝ), 0 < lam → (Matrix.of fun t j =>
      σ ((n * gatedRead_b7 c e lam) t (Sum.inl j)) * (n * gatedRead_b7 c e lam) t (Sum.inr j)
        : Matrix T hid ℝ) = lam • u (n, wf lam (n * c)) := fun n lam hlam => by
    ext t j
    show σ ((n * gatedRead_b7 c e lam) t (Sum.inl j)) * (n * gatedRead_b7 c e lam) t (Sum.inr j)
      = lam * ((n * c) t j * P (wf lam (n * c)) t j * (n * e) t j)
    rw [mul_gatedRead_inl_b7, mul_gatedRead_inr_b7, hwf lam hlam, mul_assoc]
  refine nonempty_blockData_of_units_b7 z hb.er hb.ew hfa (gated_f_eq_b7 hb) y₀ hv hc hO
    (gatedRead_b7 c e) (fun lam => lam⁻¹ • a) (fun lam n => wf lam (n * c))
    (out := fun p => u p * a) (analyticOnNhd_mul_b7 hu analyticOnNhd_const) ?_ {-1, 0, 1} dot
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the output at `P = 1`
    funext t
    show (fun j : hid => ((1 : d → ℝ) ᵥ* c) j * P y₀ t j * ((1 : d → ℝ) ᵥ* e) j) ᵥ* a = v'
    have h1 : (fun j : hid => ((1 : d → ℝ) ᵥ* c) j * P y₀ t j * ((1 : d → ℝ) ᵥ* e) j)
        = fun j => ((1 : d → ℝ) ᵥ* c) j * (1 : d → ℝ) (π j) := funext fun j => by
      rw [he, hP0, mul_one]
      rfl
    rw [h1, hadef]
    exact (sum_mul_writeRow_b7 hπ A₀ hc 1).trans hA₀
  · intro b _ q
    refine analyticOnNhd_laurent_b7 (analyticOnNhd_pieceR_b7 hPx hfst Sum.inl a q) ?_ ?_ b
    · exact ((analyticOnNhd_pieceX_b7 hPx c a q).add
        (analyticOnNhd_pieceR_b7 hsx hfst Sum.inl a q)).add
          ((analyticOnNhd_pieceX_b7 hzP e a q).add
            (analyticOnNhd_pieceR_b7 hzP hfst Sum.inr a q))
    · exact (analyticOnNhd_pieceX_b7 hsx c a q).add (analyticOnNhd_pieceW_b7 hu q)
  · intro lam hlam n
    refine (congrArg (fun y : Matrix T hid ℝ => y * (lam⁻¹ • a)) (hmap n lam hlam)).trans ?_
    show (lam • u _) * (lam⁻¹ • a) = u _ * a
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  · intro lam hlam n q t i
    have h1 := hasDerivAt_gated_b7 hσ n q.1 (gatedRead_b7 c e lam) q.2.1 (lam⁻¹ • a) q.2.2 t i
    rw [hmap n lam hlam] at h1
    refine h1.congr_deriv (Eq.symm ?_)
    refine (congrFun (congrFun (hdotE lam hlam (n, _) q) t) i).trans ?_
    show (∑ j, ((P (wf lam (n * c)) t j + lam * ((n * c) t j * s₁ (wf lam (n * c)) t j))
          * ((q.1 * c) t j + lam⁻¹ * (n * q.2.1) t (Sum.inl j)) * (n * e) t j
          + (n * c) t j * P (wf lam (n * c)) t j * ((q.1 * e) t j + (n * q.2.1) t (Sum.inr j)))
            * a j i)
        + (lam • (u (n, wf lam (n * c)) * q.2.2)) t i
      = (∑ j, (σ' ((n * gatedRead_b7 c e lam) t (Sum.inl j))
          * ((q.1 * gatedRead_b7 c e lam) t (Sum.inl j) + (n * q.2.1) t (Sum.inl j))
            * (n * gatedRead_b7 c e lam) t (Sum.inr j)
          + σ ((n * gatedRead_b7 c e lam) t (Sum.inl j))
            * ((q.1 * gatedRead_b7 c e lam) t (Sum.inr j) + (n * q.2.1) t (Sum.inr j)))
            * (lam⁻¹ * a j i))
        + ((lam • u (n, wf lam (n * c))) * q.2.2) t i
    rw [Matrix.smul_mul]
    refine congrArg (fun x : ℝ => x + _) (Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_gatedRead_inl_b7, mul_gatedRead_inl_b7, mul_gatedRead_inr_b7, mul_gatedRead_inr_b7,
      hwf lam hlam, hwf' lam hlam]
    have h2 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
    linear_combination (-((P (wf lam (n * c)) t j
        + lam * ((n * c) t j * s₁ (wf lam (n * c)) t j)) * (q.1 * c) t j * (n * e) t j
        + (n * c) t j * P (wf lam (n * c)) t j * ((q.1 * e) t j + (n * q.2.1) t (Sum.inr j)))
          * a j i) * h2
  · subst hcdef
    exact hfree π μ hμ
  · -- `P ↦ (z ⊙ P ⊙ x) a` is open
    intro W hWo
    have h1 := isOpenMap_had_mul_b7 har
      (Z := had_b7 (rowsEq T (1 : d → ℝ) * c) (rowsEq T (1 : d → ℝ) * e))
      (fun _ j => mul_ne_zero (hc j).ne' (by
        show ((1 : d → ℝ) ᵥ* e) j ≠ 0
        rw [he]; exact one_ne_zero)) _ (hPo W hWo)
    rw [Set.image_image] at h1
    have h2 : (fun y : Y => had_b7 (had_b7 (rowsEq T (1 : d → ℝ) * c)
        (rowsEq T (1 : d → ℝ) * e)) (P y) * a) = fun y => u (rowsEq T 1, y) * a :=
      funext fun y => by
        have h3 : had_b7 (had_b7 (rowsEq T (1 : d → ℝ) * c) (rowsEq T (1 : d → ℝ) * e)) (P y)
            = u (rowsEq T 1, y) := by
          ext t j
          exact mul_right_comm _ _ _
        rw [h3]
    rw [h2] at h1
    exact h1
  · -- at `P = 1`, `s₁ = 0`
    intro W _ hW1
    refine ⟨1, one_pos, _, hW1, fun X hX h => ?_⟩
    rw [hdotE 1 one_pos] at h
    have h1 : dotGated c e a 1 (rowsEq T 1) (P y₀)
        (Matrix.of fun t j => P y₀ t j + 1 * ((rowsEq T 1 * c : Matrix T hid ℝ) t j * s₁ y₀ t j))
        (X, 0, 0)
        = (Matrix.of fun t j => (X * c) t j + ((1 : d → ℝ) ᵥ* c) j * (X * e) t j) * a := by
      rw [hP0, hs0]
      exact dotGated_limit_b7 c e a (n := rowsEq T 1) (fun _ j => he j) X
    have h2 := h
    rw [h1, hadef] at h2
    refine eq_zero_of_rad_b7 hπ A₀ (p := fun j => 1 + ((1 : d → ℝ) ᵥ* c) j) (q := μ)
      (r := (1 : d → ℝ) ᵥ* c) hc (fun j => add_pos one_pos (hc j)) (fun j => (hμ0 j).le) hc
      (fun t j => ?_) (fun t j => ?_) hX h2
    · show (X t ᵥ* c) j + ((1 : d → ℝ) ᵥ* c) j * (X t ᵥ* e) j = _
      have h3 : (X t ᵥ* c) j = X t (π j) + μ j * ∑ i, X t i := by rw [hcdef, vecMul_readCol_b7]
      have h4 : (X t ᵥ* e) j = X t (π j) := by rw [hedef, vecMul_valCol_b7]
      rw [h3, h4]
      ring
    · show ((1 : d → ℝ) ᵥ* c) j * P y₀ t j * ((1 : d → ℝ) ᵥ* e) j = _
      rw [he, hP0, mul_one]
      exact mul_one _
  · intro B W hBo hBc hBn hB0 hWo hWn hBW
    refine ⟨1, one_pos, ?_⟩
    have h1 : (fun p q => (∑ b ∈ ({-1, 0, 1} : Finset ℤ), (1 : ℝ) ^ b • dot b p) q)
        = fun p => dotGated c e a 1 p.1 (P p.2)
            (Matrix.of fun t j => P p.2 t j + 1 * ((p.1 * c) t j * s₁ p.2 t j)) :=
      funext fun p => funext fun q => hdotE 1 one_pos p q
    rw [h1]
    exact hcount c e a hc0 he0 her ha0 har B W hBo hBc hBn hB0 hWo hWn hBW

/-- **A SwiGLU block has the data of the step** around every hidden state with equal rows `v' ≠ 0`,
with `N = g + d_hidden`. -/
theorem nonempty_blockData_swiglu [Nonempty T] {A : Arch T d L} {k : Fin L} (z : Bool) (hid : Type)
    [Fintype hid] (hb : IsGatedBlock A k silu hid) (hd : 2 ≤ Fintype.card d)
    (hW : Fintype.card d ≤ Fintype.card hid) (v' : d → ℝ) (hv' : v' ≠ 0) (O : Set (Matrix T d ℝ))
    (hO : O ∈ 𝓝 (rowsEq T v')) :
    Nonempty (BlockData A k z (symDim z d + Fintype.card hid) O) := by
  classical
  have hdn : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the free variables are the sigmoids `y` of the gates: `P = y` and `s₁ = y (1 - y)`
  have hid' : AnalyticOnNhd ℝ (fun y : Matrix T hid ℝ => y) Set.univ := analyticOnNhd_id
  refine nonempty_blockData_gated_b7 z hid hb analyticOnNhd_silu hasDerivAt_silu hd hW v' hv' O hO
    (Matrix.of fun _ _ => (1 : ℝ) : Matrix T hid ℝ) (P := fun y => y)
    (s₁ := fun y => Matrix.of fun t j => y t j * (1 - y t j)) hid'
    (analyticOnNhd_of_entry_b7 fun t j => (analyticOnNhd_entry_b7 hid' t j).mul
      (analyticOnNhd_const.sub (analyticOnNhd_entry_b7 hid' t j))) rfl ?_ IsOpenMap.id
    (fun lam m => Matrix.of fun t j => (1 + Real.exp (-(lam * m t j)))⁻¹) ?_ ?_ ?_ ?_
  · ext t j
    show (1 : ℝ) * (1 - 1) = 0
    ring
  · intro lam _ m t j
    show lam * m t j / (1 + Real.exp (-(lam * m t j)))
      = lam * (m t j * (1 + Real.exp (-(lam * m t j)))⁻¹)
    rw [div_eq_mul_inv, mul_assoc]
  · intro lam _ m t j
    show (1 + Real.exp (-(lam * m t j)) + lam * m t j * Real.exp (-(lam * m t j)))
        / (1 + Real.exp (-(lam * m t j))) ^ 2
      = (1 + Real.exp (-(lam * m t j)))⁻¹ + lam * (m t j * ((1 + Real.exp (-(lam * m t j)))⁻¹
        * (1 - (1 + Real.exp (-(lam * m t j)))⁻¹)))
    have h1 : 1 + Real.exp (-(lam * m t j)) ≠ 0 := by positivity
    generalize Real.exp (-(lam * m t j)) = x at h1 ⊢
    field_simp
    ring
  · intro π μ hμ B hB hB0 δ hδ hBδ W hWo hWc hW1
    exact freeFamily_sigmoid z hd _ (linearIndependent_readCol_b7 π hμ) B hB hB0 δ hδ hBδ W
      hWo hWc hW1
  · intro c e a hc he her ha har B W hBo hBc hBn hB0 hWo hWn hBW
    have h1 := freeCount_swiglu z hd c e a hc he her ha har 1 one_pos B hBo hBc hBn hB0 W hWo hWn
      O hBW
    have h2 : ∀ p : Matrix T d ℝ × Matrix T hid ℝ,
        (Matrix.of fun t j => p.2 t j + 1 * (p.1 * c) t j * p.2 t j * (1 - p.2 t j)
          : Matrix T hid ℝ)
        = Matrix.of fun t j => p.2 t j + 1 * ((p.1 * c) t j * (p.2 t j * (1 - p.2 t j))) :=
      fun p => by
        ext t j
        show p.2 t j + 1 * (p.1 * c) t j * p.2 t j * (1 - p.2 t j)
          = p.2 t j + 1 * ((p.1 * c) t j * (p.2 t j * (1 - p.2 t j)))
        ring
    simp only [h2] at h1
    exact h1

/-- **A GeGLU block has the data of the step,** with `N = g + d_hidden`. -/
theorem nonempty_blockData_geglu [Nonempty T] {A : Arch T d L} {k : Fin L} (z : Bool) (hid : Type)
    [Fintype hid] (hb : IsGatedBlock A k gelu hid) (hd : 2 ≤ Fintype.card d)
    (hW : Fintype.card d ≤ Fintype.card hid) (v' : d → ℝ) (hv' : v' ≠ 0) (O : Set (Matrix T d ℝ))
    (hO : O ∈ 𝓝 (rowsEq T v')) :
    Nonempty (BlockData A k z (symDim z d + Fintype.card hid) O) := by
  classical
  -- the free variables are `P = Φ` and `s₁ = φ` at the gates
  refine nonempty_blockData_gated_b7 z hid hb analyticOnNhd_gelu hasDerivAt_gelu hd hW v' hv' O hO
    ((Matrix.of fun _ _ => (1 : ℝ), 0) : Matrix T hid ℝ × Matrix T hid ℝ) (P := fun y => y.1)
    (s₁ := fun y => y.2) analyticOnNhd_fst analyticOnNhd_snd rfl rfl isOpenMap_fst
    (fun lam m => (Matrix.of fun t j => gaussCdf (lam * m t j),
      Matrix.of fun t j => gaussPdf (lam * m t j))) ?_ ?_ ?_ ?_
  · intro lam _ m t j
    exact mul_assoc _ _ _
  · intro lam _ m t j
    exact congrArg (fun x : ℝ => gaussCdf (lam * m t j) + x) (mul_assoc _ _ _)
  · intro π μ hμ B hB hB0 δ hδ hBδ W hWo hWc hW1
    exact freeFamily_gauss z hd _ (outer_readCol_b7 hd π hμ) B hB hB0 δ hδ hBδ W hWo hWc hW1
  · intro c e a hc he her ha har B W hBo hBc hBn hB0 hWo hWn hBW
    have h1 := freeCount_geglu z hd c e a hc he her ha har 1 one_pos B hBo hBc hBn hB0 W hWo hWn
      O hBW
    have h2 : ∀ p : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ),
        (Matrix.of fun t j => p.2.1 t j + 1 * (p.1 * c) t j * p.2.2 t j : Matrix T hid ℝ)
        = Matrix.of fun t j => p.2.1 t j + 1 * ((p.1 * c) t j * p.2.2 t j) := fun p => by
      ext t j
      show p.2.1 t j + 1 * (p.1 * c) t j * p.2.2 t j
        = p.2.1 t j + 1 * ((p.1 * c) t j * p.2.2 t j)
      ring
    simp only [h2] at h1
    exact h1

end Skips
