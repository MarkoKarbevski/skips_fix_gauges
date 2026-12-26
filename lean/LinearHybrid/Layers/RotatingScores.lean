import LinearHybrid.Layers.Gains
import LinearHybrid.Layers.SoftmaxHead
import LinearHybrid.Memory.Rotation

/-!
# Scores with a rotation that the token computes

Paper, proof of Lemma 7, Mamba-3, "The rotations" and "The queries and keys". What is left there is
that all numbers `q(x) e^{Δ Θ(x)} k(x')ᵀ` move by `τ` times themselves, "for all rows `x`, `x'` and
all `Δ`", with the queries `q(x) = γ^Q ⊙ N(x W_Q) + b^Q`, the keys `k(x) = γ^K ⊙ N(x W_K) + b^K`,
and the angles `x w^θ_m` of the rotation, multiplied by `Δ`.

* `rotatingScores`: then the matrices, the columns `w^θ_m` and the biases do not move, and the gains
  move by `γ̇^K = γ^K M` and `γ̇^Q = γ^Q (τ I - M)` with a diagonal matrix `M` that has equal
  entries at the two channels of a pair, the direction of (iv) in Proposition 2. The biases are zero
  at the weights considered here.
-/

namespace LinearHybrid

open Matrix

/-! ### Rows and scores -/

section Rows

variable {d K : Type} [Fintype d] [Fintype K]

/-- The row `γ ⊙ N(x W)` is `γ ⊙ x W` times a number that is not zero. -/
private theorem exists_gainRow_eq {ε : ℝ} (hε : 0 < ε) (γ : K → ℝ) (W : Matrix d K ℝ)
    (x : d → ℝ) : ∃ c : ℝ, c ≠ 0 ∧ ∀ l, gainRow ε γ W x l = c * (γ l * (x ᵥ* W) l) := by
  have h1 : 0 < (x ᵥ* W ⬝ᵥ x ᵥ* W) / (Fintype.card K : ℝ) + ε := add_pos_of_nonneg_of_pos
    (div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)) hε
  refine ⟨_, inv_ne_zero (Real.sqrt_pos.2 h1).ne', fun l => ?_⟩
  rw [gainRow, Skips.rmsRow, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Where `x W` is the unit row `l`, the row `γ ⊙ N(x W)` is a multiple of it that is not zero. -/
private theorem exists_gainRow_eq_single [DecidableEq K] {ε : ℝ} (hε : 0 < ε) {γ : K → ℝ}
    (hγ : ∀ l, γ l ≠ 0) {W : Matrix d K ℝ} {x : d → ℝ} {l : K} (hx : x ᵥ* W = Pi.single l 1) :
    ∃ a : ℝ, a ≠ 0 ∧ gainRow ε γ W x = Pi.single l a := by
  obtain ⟨c, hc, h1⟩ := exists_gainRow_eq hε γ W x
  refine ⟨c * γ l, mul_ne_zero hc (hγ l), funext fun l' => ?_⟩
  rw [h1, hx]
  by_cases h : l' = l
  · rw [h, Pi.single_eq_same, Pi.single_eq_same, mul_one]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero, mul_zero]

/-- At `x = 0` the row `γ ⊙ N(x W)` is zero. -/
private theorem gainRow_zero (ε : ℝ) (γ : K → ℝ) (W : Matrix d K ℝ) : gainRow ε γ W 0 = 0 := by
  funext l
  rw [gainRow, zero_vecMul, Skips.rmsRow, smul_zero, Pi.zero_apply, mul_zero]

/-- At `x = 0` the row `γ ⊙ N(x W)` does not move. -/
private theorem gainDot_zero (ε : ℝ) (γ γ' : K → ℝ) (W W' : Matrix d K ℝ) :
    SoftmaxHead.gainDot ε γ γ' W W' 0 = 0 := by
  funext l
  simp only [SoftmaxHead.gainDot, gainRow_zero, Pi.zero_apply, deriv_const]

/-- The motion of a row `γ ⊙ N(x W) + b`, where the bias `b` is zero and moves by `b'`. -/
private theorem hasDerivAt_gainRow_bias {ε : ℝ} (hε : 0 < ε) (γ γ' : K → ℝ) (W W' : Matrix d K ℝ)
    (b' : K → ℝ) (x : d → ℝ) (l : K) :
    HasDerivAt (fun s : ℝ => (gainRow ε (γ + s • γ') (W + s • W') x + s • b') l)
      ((SoftmaxHead.gainDot ε γ γ' W W' x + b') l) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => s * b' l) (b' l) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (b' l)
  exact (SoftmaxHead.hasDerivAt_gainRow hε γ γ' W W' x l).fun_add h1

/-- The motion of a score `q S kᵀ`, where the rows `q`, `k` and the matrix `S` move. -/
private theorem hasDerivAt_movingScore {q k : ℝ → K → ℝ} {S : ℝ → Matrix K K ℝ} {q' k' : K → ℝ}
    {S' : Matrix K K ℝ} (hq : ∀ l, HasDerivAt (fun s => q s l) (q' l) 0)
    (hS : ∀ l l', HasDerivAt (fun s => S s l l') (S' l l') 0)
    (hk : ∀ l, HasDerivAt (fun s => k s l) (k' l) 0) :
    HasDerivAt (fun s => (q s ᵥ* S s) ⬝ᵥ k s)
      ((q' ᵥ* S 0 + q 0 ᵥ* S') ⬝ᵥ k 0 + (q 0 ᵥ* S 0) ⬝ᵥ k') 0 := by
  simp only [vecMul, dotProduct, ← Finset.sum_add_distrib, Pi.add_apply]
  exact HasDerivAt.fun_sum fun l _ =>
    (HasDerivAt.fun_sum fun i _ => (hq i).fun_mul (hS i l)).fun_mul (hk l)

end Rows

/-! ### Angles and rotations -/

section Angles

variable {d R U K : Type} [Fintype d] [Fintype R] [DecidableEq R]

/-- A linear form `x ↦ (x w)_m` is zero if it vanishes at all rows `x` with integer angles `x w^θ`
for which the entry `l` of `x W_Q` is not zero. -/
private theorem vecMul_eq_zero_of_integers {WQ : Matrix d K ℝ} {wθ : Matrix d R ℝ}
    (hW : Function.Surjective fun x : d → ℝ => (x ᵥ* WQ, x ᵥ* wθ)) (l : K) {w : Matrix d R ℝ}
    {m : R} (h : ∀ x, (∀ j, ∃ n : ℤ, (x ᵥ* wθ) j = n) → (x ᵥ* WQ) l ≠ 0 → (x ᵥ* w) m = 0)
    (x : d → ℝ) : (x ᵥ* w) m = 0 := by
  -- rows without angles: add a row `x₁` for which the entry `l` is `1`, if it is zero
  have h1 : ∀ y, y ᵥ* wθ = 0 → (y ᵥ* WQ) l ≠ 0 → (y ᵥ* w) m = 0 := fun y hy =>
    h y fun j => ⟨0, by rw [hy, Pi.zero_apply, Int.cast_zero]⟩
  have h2 : ∀ y, y ᵥ* wθ = 0 → (y ᵥ* w) m = 0 := by
    intro y hy
    by_cases hl : (y ᵥ* WQ) l = 0
    · obtain ⟨x₁, hx₁⟩ := hW (1, 0)
      have h3 : x₁ ᵥ* WQ = 1 := congrArg Prod.fst hx₁
      have h4 : x₁ ᵥ* wθ = 0 := congrArg Prod.snd hx₁
      have h5 := h1 x₁ h4 (by rw [h3]; exact one_ne_zero)
      have h6 := h1 (x₁ + y) (by rw [add_vecMul, h4, hy, add_zero])
        (by rw [add_vecMul, Pi.add_apply, hl, h3, add_zero]; exact one_ne_zero)
      rwa [add_vecMul, Pi.add_apply, h5, zero_add] at h6
    · exact h1 y hy hl
  -- the rows of `Z` have the unit rows as angles
  choose z hz using fun j : R => hW (1, Pi.single j 1)
  have hzQ : ∀ j, z j ᵥ* WQ = 1 := fun j => congrArg Prod.fst (hz j)
  have hzθ : ∀ j, z j ᵥ* wθ = Pi.single j 1 := fun j => congrArg Prod.snd (hz j)
  let Z : Matrix R d ℝ := Matrix.of z
  have h3 : Z * wθ = 1 := by
    ext j j'
    rw [show (Z * wθ) j j' = (Pi.single j 1 : R → ℝ) j' from congrFun (hzθ j) j', Pi.single_apply,
      Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  have h4 : ∀ j, (Z * w) j m = 0 := by
    intro j
    refine h (z j) (fun j' => ?_) (by rw [hzQ]; exact one_ne_zero)
    rw [hzθ, Pi.single_apply]
    split_ifs
    · exact ⟨1, Int.cast_one.symm⟩
    · exact ⟨0, Int.cast_zero.symm⟩
  -- every row is a combination of the rows of `Z` and a row without angles
  have h5 := h2 (x - x ᵥ* wθ ᵥ* Z) (by rw [sub_vecMul, vecMul_vecMul, h3, vecMul_one, sub_self])
  rw [sub_vecMul, vecMul_vecMul, Pi.sub_apply, sub_eq_zero] at h5
  rw [h5]
  exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (h4 j)

variable [Fintype U]

/-- The entry of `v ∑ ψ_j J_j` at the second channel of the pair `m`. -/
private theorem vecMul_sum_turn (v : RotChan R U → ℝ) (ψ : R → ℝ) (m : R) :
    (v ᵥ* ∑ j, ψ j • (turn j : Matrix (RotChan R U) (RotChan R U) ℝ)) (.inl (m, 1))
      = -(ψ m * v (.inl (m, 0))) := by
  rw [vecMul_sum, Finset.sum_apply, Finset.sum_eq_single m]
  · simp [vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, turn, mul_comm]
  · intro j _ hj
    simp [vecMul, dotProduct, Fintype.sum_sum_type, turn, hj.symm]
  · exact fun h => absurd (Finset.mem_univ m) h

variable [DecidableEq U]

/-- The motion of a rotation whose angles `φ` move by `ψ` is `𝓡(φ) ∑ ψ_m J_m`. -/
private theorem hasDerivAt_rot (φ ψ : R → ℝ) (l l' : RotChan R U) :
    HasDerivAt (fun s : ℝ => (rot (φ + s • ψ) : Matrix (RotChan R U) (RotChan R U) ℝ) l l')
      ((rot φ * ∑ m, ψ m • turn m : Matrix (RotChan R U) (RotChan R U) ℝ) l l') 0 := by
  -- the rotation by `s ψ`, in terms of the `J_m`
  have h1 : ∀ i, HasDerivAt
      (fun s : ℝ => (rot (s • ψ) : Matrix (RotChan R U) (RotChan R U) ℝ) i l')
      ((∑ m, ψ m • turn m : Matrix (RotChan R U) (RotChan R U) ℝ) i l') 0 := by
    intro i
    simp only [rotation_eq_sum, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply]
    refine (HasDerivAt.fun_sum fun m _ => ?_).const_add _
    have h2 : HasDerivAt (fun s : ℝ => s * ψ m) (ψ m) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (ψ m)
    simpa using (h2.sin.mul_const ((turn m : Matrix (RotChan R U) (RotChan R U) ℝ) i l')).fun_add
      ((h2.cos.const_sub 1).mul_const
        ((turn m * turn m : Matrix (RotChan R U) (RotChan R U) ℝ) i l'))
  simp only [← SoftmaxHead.rot_mul_rot, Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun i _ => (h1 i).const_mul _

/-- A rotation that turns every pair by a whole number of full turns is the identity. -/
private theorem rot_eq_one_of_full_turns {φ : R → ℝ} (h : ∀ m, ∃ n : ℤ, φ m = n) :
    (rot ((2 * Real.pi) • φ) : Matrix (RotChan R U) (RotChan R U) ℝ) = 1 := by
  rw [rotation_eq_sum, add_eq_left]
  refine Finset.sum_eq_zero fun m _ => ?_
  obtain ⟨n, hn⟩ := h m
  have h1 : Real.sin (n * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_add_int_mul_two_pi 0 n
  rw [Pi.smul_apply, smul_eq_mul, hn, mul_comm, h1, Real.cos_int_mul_two_pi, sub_self, zero_smul,
    zero_smul, add_zero]

end Angles

/-! ### The theorem -/

variable {d R U : Type} [Fintype d] [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U]

/-- **The rotations, queries and keys of Mamba-3.** The products `(x W_Q, x w^θ)` take all values,
as the columns of `W_Q` and the columns `w^θ_m` are independent together, and so do the products
`x W_K`. Along the direction `(Ẇ_Q, Ẇ_K, ẇ^θ, γ̇^Q, γ̇^K, ḃ^Q, ḃ^K)` every score, at every fixed
number `D`, moves by `τ` times itself. -/
theorem rotatingScores {εq εk : ℝ} (hεq : 0 < εq) (hεk : 0 < εk)
    {WQ WK : Matrix d (RotChan R U) ℝ} {wθ : Matrix d R ℝ}
    (hW : Function.Surjective fun x : d → ℝ => (x ᵥ* WQ, x ᵥ* wθ))
    (hWK : Function.Surjective fun x : d → ℝ => x ᵥ* WK) {γQ γK : RotChan R U → ℝ}
    (hγQ : ∀ l, γQ l ≠ 0) (hγK : ∀ l, γK l ≠ 0)
    (hγ : ∀ l j, l ≠ j → (γK l * γQ l) ^ 2 ≠ (γK j * γQ j) ^ 2)
    {WQ' WK' : Matrix d (RotChan R U) ℝ} {wθ' : Matrix d R ℝ} {γQ' γK' bQ' bK' : RotChan R U → ℝ}
    {τ : ℝ}
    (h : ∀ (x x' : d → ℝ) (D : ℝ), HasDerivAt (fun s : ℝ =>
        ((gainRow εq (γQ + s • γQ') (WQ + s • WQ') x + s • bQ')
          ᵥ* rot (D • (x ᵥ* (wθ + s • wθ'))))
          ⬝ᵥ (gainRow εk (γK + s • γK') (WK + s • WK') x' + s • bK'))
      (τ * ((gainRow εq γQ WQ x ᵥ* rot (D • (x ᵥ* wθ))) ⬝ᵥ gainRow εk γK WK x')) 0) :
    WQ' = 0 ∧ WK' = 0 ∧ wθ' = 0 ∧ bQ' = 0 ∧ bK' = 0 ∧ ∃ μ : RotChan R U → ℝ,
      (∀ m, μ (.inl (m, 0)) = μ (.inl (m, 1))) ∧ (∀ l, γK' l = γK l * μ l) ∧
        ∀ l, γQ' l = γQ l * (τ - μ l) := by
  -- the motions of the queries, of the keys and of the exponent of the rotation
  let q' : (d → ℝ) → RotChan R U → ℝ := fun x => SoftmaxHead.gainDot εq γQ γQ' WQ WQ' x + bQ'
  let k' : (d → ℝ) → RotChan R U → ℝ := fun x => SoftmaxHead.gainDot εk γK γK' WK WK' x + bK'
  let T : ℝ → (d → ℝ) → Matrix (RotChan R U) (RotChan R U) ℝ := fun D x =>
    ∑ m, (D • (x ᵥ* wθ')) m • turn m
  -- the hypothesis in terms of these motions
  have h1 : ∀ x x' D, (q' x ᵥ* rot (D • (x ᵥ* wθ))
      + gainRow εq γQ WQ x ᵥ* (rot (D • (x ᵥ* wθ)) * T D x)) ⬝ᵥ gainRow εk γK WK x'
      + (gainRow εq γQ WQ x ᵥ* rot (D • (x ᵥ* wθ))) ⬝ᵥ k' x'
      = τ * ((gainRow εq γQ WQ x ᵥ* rot (D • (x ᵥ* wθ))) ⬝ᵥ gainRow εk γK WK x') := by
    intro x x' D
    have h2 : ∀ s : ℝ, D • (x ᵥ* (wθ + s • wθ')) = D • (x ᵥ* wθ) + s • D • (x ᵥ* wθ') := fun s => by
      rw [vecMul_add, vecMul_smul, smul_add, smul_comm D s]
    have h3 := h x x' D
    simp only [h2] at h3
    have h4 := (hasDerivAt_movingScore (hasDerivAt_gainRow_bias hεq γQ γQ' WQ WQ' bQ' x)
      (hasDerivAt_rot (D • (x ᵥ* wθ)) (D • (x ᵥ* wθ')))
      (hasDerivAt_gainRow_bias hεk γK γK' WK WK' bK' x')).unique h3
    simpa only [zero_smul, add_zero] using h4
  -- without a rotation, `D = 0`: the keys move by a matrix `M` and the queries by `τ I - Mᵀ`
  choose xQ hxQ using fun l => hW (Pi.single l 1, 0)
  choose xK hxK using fun l => hWK (Pi.single l 1)
  choose a ha hqa using fun l => exists_gainRow_eq_single hεq hγQ (congrArg Prod.fst (hxQ l))
  choose b hb hkb using fun l => exists_gainRow_eq_single hεk hγK (hxK l)
  have h2 : ∀ p p' : (d → ℝ) × (d → ℝ), SoftmaxHead.scoreDot 1 (gainRow εq γQ WQ p.1)
      (q' p.1 - τ • gainRow εq γQ WQ p.1) (gainRow εk γK WK p'.2) (k' p'.2) = 0 := by
    intro p p'
    have h3 := h1 p.1 p'.2 0
    simp only [T, zero_smul, SoftmaxHead.rot_zero, Pi.zero_apply, Finset.sum_const_zero,
      Matrix.mul_zero, vecMul_zero, add_zero, vecMul_one] at h3
    rw [SoftmaxHead.scoreDot, vecMul_one, vecMul_one, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination h3
  obtain ⟨M, hkM, hqM, -⟩ := SoftmaxHead.exists_matrix (N := fun _ => False) (mul_one 1)
    (e := fun l => (xQ l, xK l)) (fun _ h => h) ha hb hqa hkb (fun p p' _ => h2 p p') (.inl rfl)
  replace hkM : ∀ x, k' x = gainRow εk γK WK x ᵥ* M := fun x => hkM (0, x)
  replace hqM : ∀ x, q' x = gainRow εq γQ WQ x ᵥ* (τ • (1 : Matrix _ _ ℝ) - Mᵀ) := fun x => by
    have h3 : q' x - τ • gainRow εq γQ WQ x = gainRow εq γQ WQ x ᵥ* -Mᵀ := hqM (x, 0)
    rw [sub_eq_add_neg, vecMul_add, vecMul_smul, vecMul_one, ← h3, add_sub_cancel]
  -- at `x = 0` only the biases move
  have hbQ : bQ' = 0 := by
    have h3 := hqM 0
    rwa [gainRow_zero, zero_vecMul, show q' 0 = 0 + bQ' from
      congrArg (· + bQ') (gainDot_zero εq γQ γQ' WQ WQ'), zero_add] at h3
  have hbK : bK' = 0 := by
    have h3 := hkM 0
    rwa [gainRow_zero, zero_vecMul, show k' 0 = 0 + bK' from
      congrArg (· + bK') (gainDot_zero εk γK γK' WK WK'), zero_add] at h3
  -- the equation for all `D`, without the keys, as these span all rows
  have h3 : ∀ x D, gainRow εq γQ WQ x ᵥ* (rot (D • (x ᵥ* wθ)) * Mᵀ - Mᵀ * rot (D • (x ᵥ* wθ))
      + rot (D • (x ᵥ* wθ)) * T D x) = 0 := by
    intro x D
    funext l
    have h4 := h1 x (xK l) D
    rw [hqM, hkM, ← mulVec_transpose M, dotProduct_mulVec, vecMul_vecMul, vecMul_vecMul, hkb,
      dotProduct_single, dotProduct_single, dotProduct_single, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, vecMul_sub, vecMul_smul] at h4
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h4
    rw [vecMul_add, vecMul_sub]
    refine (mul_eq_zero.1 (?_ : _ * b l = 0)).resolve_right (hb l)
    simp only [Pi.add_apply, Pi.sub_apply]
    linear_combination h4
  -- after full turns, `D = 2π` and integer angles, `M` drops out: the angles do not move
  have hwθ : wθ' = 0 := by
    classical
    have h4 : ∀ x m, (x ᵥ* wθ') m = 0 := fun x m => by
      refine vecMul_eq_zero_of_integers hW (.inl (m, 0)) (fun x hx hl => ?_) x
      have h5 := congrFun (h3 x (2 * Real.pi)) (.inl (m, 1))
      rw [rot_eq_one_of_full_turns hx, Matrix.one_mul, Matrix.mul_one, sub_self, zero_add,
        Matrix.one_mul, vecMul_sum_turn, Pi.zero_apply, neg_eq_zero, Pi.smul_apply] at h5
      obtain ⟨c, hc, h6⟩ := exists_gainRow_eq hεq γQ WQ x
      rw [h6] at h5
      exact (smul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right
        (mul_ne_zero hc (mul_ne_zero (hγQ _) hl)))).resolve_left Real.two_pi_pos.ne'
    ext i m
    have h5 := h4 (Pi.single i 1) m
    rwa [single_one_vecMul] at h5
  -- so `Mᵀ` commutes with all rotations, as the queries with given angles span all rows
  have hM : ∀ φ : R → ℝ, rot φ * Mᵀ = Mᵀ * rot φ := by
    intro φ
    ext l l'
    obtain ⟨x, hx⟩ := hW (Pi.single l 1, φ)
    obtain ⟨c, hc, h4⟩ := exists_gainRow_eq_single hεq hγQ (congrArg Prod.fst hx)
    have h5 := congrFun (h3 x 1) l'
    rw [show T 1 x = 0 by simp [T, hwθ], Matrix.mul_zero, add_zero, one_smul,
      show x ᵥ* wθ = φ from congrArg Prod.snd hx, h4, single_vecMul] at h5
    exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hc)
  -- Lemma 8
  obtain ⟨hWQ', hWK', μ, rfl, hμK, hμQ⟩ := gains hεq hεk
    (fun y => (hW (y, 0)).imp fun _ hx => congrArg Prod.fst hx) hWK hγQ hγK hγ (M := M) (τ := τ)
    (fun x => hasDerivAt_pi.2 fun l => by
      rw [← hkM, show k' x = SoftmaxHead.gainDot εk γK γK' WK WK' x by simp [k', hbK]]
      exact SoftmaxHead.hasDerivAt_gainRow hεk _ _ _ _ x l)
    (fun x => hasDerivAt_pi.2 fun l => by
      rw [← hqM, show q' x = SoftmaxHead.gainDot εq γQ γQ' WQ WQ' x by simp [q', hbQ]]
      exact SoftmaxHead.hasDerivAt_gainRow hεq _ _ _ _ x l)
  obtain ⟨ϑ, hϑ⟩ := exists_angles R
  have h4 := hM ϑ
  rw [diagonal_transpose] at h4
  exact ⟨hWQ', hWK', hwθ, hbQ, hbK, μ, SoftmaxHead.eq_of_commute_rot hϑ h4.symm, hμK, hμQ⟩

end LinearHybrid
