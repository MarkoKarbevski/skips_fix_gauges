import SkipsLean.OneHot.Defs
import SkipsLean.PositionDepth.Theorem

/-!
# The rows of the later hidden states on one-hot inputs lie on no common quadric

Paper (extended abstract): the appendix on language models. Under pre-RMSNorm a change of basis `G`
at a hidden state passes through the normalization on one-hot inputs if it keeps the norm of every
row that the hidden state takes on the sequences of words. At `h_0` these rows are the `V` words,
and other matrices than the orthogonal ones can keep their norms (`OneHot/UpperBound.lean`, the last
section). After an attention block in which a token sees another token no other matrix does: the
rows lie on no common quadric `r Q rᵀ = 0`.

* `QuadricFree`: no symmetric `Q ≠ 0` has `r Q rᵀ = 0` for all rows `r` of the hidden state `h_j` on
  one-hot inputs.
* `QuadricFree.mul_transpose_eq_one`: then a matrix that passes through the normalization with
  `ε > 0` on these rows, `N_ε (r G) = N_ε (r) G`, is orthogonal. `OneHot/OffQuadrics.lean` has the
  forms with another matrix on the right, for `ε > 0` and for `ε = 0`.
* `exists_quadricFree_attentionPosMlp`, `exists_quadricFree_attentionPosGated`: one choice of
  weights at which all hidden states after the first block have this property, without skips and
  with identity skips, for every normalization and `V ≥ d`. The words are the basis rows, the
  queries are `0` and the other matrices of a block are parts of the identity matrix, so all hidden
  states have coordinates `≥ 0`. In the sequence with the word `e_i` at the token `t` and `e_j` at
  the others, the row at `t` is `a e_i + b e_j` with `a, b > 0`. For `i = j` this gives `Q_ii = 0`,
  and then `Q_ij = 0`.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

universe u

section General

variable {T d dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dOut]
  [Fintype V] [DecidableEq V]

omit [DecidableEq d] [Fintype dOut] in
/-- **The rows of the hidden state `h_j` on one-hot inputs lie on no common quadric:** a symmetric
matrix `Q` with `r Q rᵀ = 0` for all these rows `r` is `0`. The matrices `S` are the skips. -/
def QuadricFree (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (θ : Params A V dOut)
    (j : Fin (L + 1)) : Prop :=
  ∀ Q : Matrix d d ℝ, Qᵀ = Q → (∀ (c : T → V) (t : T),
    (hidden A S θ (oneHot c) j t ᵥ* Q) ⬝ᵥ hidden A S θ (oneHot c) j t = 0) → Q = 0

/-! ### Helpers: from equal norms to an orthogonal matrix -/

omit [DecidableEq d] in
/-- Helper: a squared norm is nonnegative. -/
private theorem dot_self_nonneg_qex (v : d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

omit [Fintype T] [Fintype dOut] in
/-- Helper: if `|r G|² = q |r|²` for all rows `r` of `h_j` on one-hot inputs, then `G Gᵀ = q`,
because the symmetric matrix `G Gᵀ - q` has `r (G Gᵀ - q) rᵀ = 0` for these rows. -/
private theorem mul_transpose_eq_of_norm_qex {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    {θ : Params A V dOut} {j : Fin (L + 1)} (h : QuadricFree A S θ j) {G : Matrix d d ℝ} (q : ℝ)
    (hn : ∀ (c : T → V) (t : T), (hidden A S θ (oneHot c) j t ᵥ* G)
        ⬝ᵥ (hidden A S θ (oneHot c) j t ᵥ* G)
      = q * (hidden A S θ (oneHot c) j t ⬝ᵥ hidden A S θ (oneHot c) j t)) :
    G * Gᵀ = q • (1 : Matrix d d ℝ) := by
  refine sub_eq_zero.1 (h (G * Gᵀ - q • (1 : Matrix d d ℝ)) ?_ fun c t => ?_)
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one]
  · have h1 := hn c t
    generalize hidden A S θ (oneHot c) j t = r at h1 ⊢
    -- `r G Gᵀ rᵀ = |r G|²`
    have h2 : (r ᵥ* (G * Gᵀ)) ⬝ᵥ r = (r ᵥ* G) ⬝ᵥ (r ᵥ* G) := by
      rw [← Matrix.vecMul_vecMul, Matrix.vecMul_transpose, dotProduct_comm,
        Matrix.dotProduct_mulVec]
    rw [Matrix.vecMul_sub, sub_dotProduct, h2, h1, Matrix.vecMul_smul, Matrix.vecMul_one,
      smul_dotProduct, smul_eq_mul, sub_self]

omit [Fintype T] [Fintype dOut] in
/-- **`ε > 0`:** a matrix `G` that passes through the normalization on all rows of `h_j` on one-hot
inputs, `N_ε (r G) = N_ε (r) G`, is orthogonal. -/
theorem QuadricFree.mul_transpose_eq_one {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    {θ : Params A V dOut} {j : Fin (L + 1)} (h : QuadricFree A S θ j) {ε : ℝ} (hε : 0 < ε)
    {G : Matrix d d ℝ} (hG : IsUnit G.det)
    (hN : ∀ (c : T → V) (t : T), rmsRow ε (hidden A S θ (oneHot c) j t ᵥ* G)
      = rmsRow ε (hidden A S θ (oneHot c) j t) ᵥ* G) :
    G * Gᵀ = 1 := by
  rw [← one_smul ℝ (1 : Matrix d d ℝ)]
  refine mul_transpose_eq_of_norm_qex h 1 fun c t => ?_
  have h1 := hN c t
  generalize hidden A S θ (oneHot c) j t = r at h1 ⊢
  rw [one_mul]
  by_cases hx : r ᵥ* G = 0
  · -- `G` is invertible, so `r = 0`
    rw [Matrix.eq_zero_of_vecMul_eq_zero hG.ne_zero hx, Matrix.zero_vecMul]
  · -- two multiples of the nonzero row `r G` are equal, so the two factors are
    obtain ⟨i, -⟩ := Function.ne_iff.1 hx
    have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
    unfold rmsRow at h1
    rw [Matrix.smul_vecMul] at h1
    have h2 := inv_injective (smul_left_injective ℝ hx h1)
    have h3 := div_nonneg (dot_self_nonneg_qex (r ᵥ* G)) hd.le
    have h4 := div_nonneg (dot_self_nonneg_qex r) hd.le
    have h5 := (Real.sqrt_inj (by linarith) (by linarith)).1 h2
    exact (div_left_inj₀ hd.ne').1 (add_right_cancel h5)

end General

/-! ### Helpers: maps of hidden states that keep signs and common zero coordinates -/

section Keeps

variable {T d dOut V : Type*} {L : ℕ}

/-- Helper: on hidden states with entries `≥ 0` the map `Φ` keeps the sign of the entries, keeps
positive entries positive, and keeps a coordinate that vanishes at all tokens. -/
private structure Keeps_qex (Φ : Matrix T d ℝ → Matrix T d ℝ) : Prop where
  nonneg : ∀ n, (∀ t k, 0 ≤ n t k) → ∀ t k, 0 ≤ Φ n t k
  pos : ∀ n, (∀ t k, 0 ≤ n t k) → ∀ t k, 0 < n t k → 0 < Φ n t k
  zero : ∀ n k, (∀ t, n t k = 0) → ∀ t, Φ n t k = 0

/-- Helper: a positive entry of a token that `t` sees gives a positive entry at `t`. -/
private def Mixes_qex (sees : T → T → Prop) (Φ : Matrix T d ℝ → Matrix T d ℝ) : Prop :=
  ∀ n, (∀ t k, 0 ≤ n t k) → ∀ t s k, sees t s → 0 < n s k → 0 < Φ n t k

/-- Helper: two such maps, one after the other. -/
private theorem Keeps_qex.comp {Φ Ψ : Matrix T d ℝ → Matrix T d ℝ} (h : Keeps_qex Φ)
    (h' : Keeps_qex Ψ) : Keeps_qex fun n => Φ (Ψ n) where
  nonneg n hn := h.nonneg _ (h'.nonneg n hn)
  pos n hn t k hk := h.pos _ (h'.nonneg n hn) t k (h'.pos n hn t k hk)
  zero n k hk := h.zero _ k (h'.zero n k hk)

/-- Helper: the identity and RMSNorm multiply every nonzero row by a positive number. -/
private theorem keeps_chi_qex [Fintype d] {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 ≤ ε ∧ χ = rmsNorm ε) : Keeps_qex χ := by
  rcases hχ with rfl | ⟨ε, hε, rfl⟩
  · exact ⟨fun n hn => hn, fun n _ t k hk => hk, fun n k hk => hk⟩
  · have e : ∀ (n : Matrix T d ℝ) t k, rmsNorm ε n t k
        = (Real.sqrt ((n t ⬝ᵥ n t) / (Fintype.card d : ℝ) + ε))⁻¹ * n t k := fun _ _ _ => rfl
    refine ⟨fun n hn t k => ?_, fun n _ t k hk => ?_, fun n k hk t => ?_⟩
    · rw [e]
      exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hn t k)
    · rw [e]
      have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨k⟩)
      have h1 : 0 < n t ⬝ᵥ n t := (mul_pos hk hk).trans_le
        (Finset.single_le_sum (f := fun i => n t i * n t i)
          (fun i _ => mul_self_nonneg (n t i)) (Finset.mem_univ k))
      exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) hk
    · rw [e, hk, mul_zero]

/-- Helper: every coordinate of the output of a block is the same coordinate of the hidden state,
averaged with the weights of a head, or under a function `g` with `g 0 = 0` and `g > 0` on the
positive numbers. -/
private def CoordAct_qex [Fintype T] (sees : T → T → Prop) [DecidableRel sees]
    (Φ : Matrix T d ℝ → Matrix T d ℝ) (k : d) : Prop :=
  (∃ Z : Matrix T d ℝ → Matrix T T ℝ, ∀ n t, Φ n t k = ∑ s, attnWeights sees (Z n) t s * n s k)
    ∨ ∃ g : ℝ → ℝ, g 0 = 0 ∧ (∀ x, 0 < x → 0 < g x) ∧ ∀ n t, Φ n t k = g (n t k)

private theorem attnWeights_nonneg_qex [Fintype T] (sees : T → T → Prop) [DecidableRel sees]
    (Z : Matrix T T ℝ) (t s : T) : 0 ≤ attnWeights sees Z t s := by
  simp only [attnWeights, Matrix.of_apply]
  split_ifs
  · exact div_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun s' _ => by split_ifs <;> positivity)
  · exact le_rfl

private theorem attnWeights_pos_qex [Fintype T] (sees : T → T → Prop) [DecidableRel sees]
    (Z : Matrix T T ℝ) {t s : T} (hs : sees t s) : 0 < attnWeights sees Z t s := by
  simp only [attnWeights, Matrix.of_apply, hs, ite_true]
  refine div_pos (Real.exp_pos _) (Finset.sum_pos' (fun s' _ => by split_ifs <;> positivity)
    ⟨s, Finset.mem_univ _, ?_⟩)
  simp only [hs, ite_true]
  exact Real.exp_pos _

/-- Helper: an average with the weights of a head is positive at `t` as soon as `t` sees a token
with a positive entry. -/
private theorem average_pos_qex [Fintype T] {sees : T → T → Prop} [DecidableRel sees]
    (Z : Matrix T T ℝ) {n : Matrix T d ℝ} (hn : ∀ t k, 0 ≤ n t k) {t s : T} {k : d}
    (hs : sees t s) (hk : 0 < n s k) : 0 < ∑ s, attnWeights sees Z t s * n s k :=
  Finset.sum_pos' (fun s' _ => mul_nonneg (attnWeights_nonneg_qex sees Z t s') (hn s' k))
    ⟨s, Finset.mem_univ _, mul_pos (attnWeights_pos_qex sees Z hs) hk⟩

/-- Helper: a block with such coordinates keeps signs and common zero coordinates. -/
private theorem keeps_of_coordAct_qex [Fintype T] {sees : T → T → Prop} [DecidableRel sees]
    (hrefl : ∀ t, sees t t) {Φ : Matrix T d ℝ → Matrix T d ℝ}
    (h : ∀ k, CoordAct_qex sees Φ k) : Keeps_qex Φ := by
  refine ⟨fun n hn t k => ?_, fun n hn t k hk => ?_, fun n k hk t => ?_⟩
  · rcases h k with ⟨Z, e⟩ | ⟨g, h0, hg, e⟩
    · rw [e]
      exact Finset.sum_nonneg fun s _ => mul_nonneg (attnWeights_nonneg_qex sees _ t s) (hn s k)
    · rw [e]
      rcases (hn t k).eq_or_lt with h1 | h1
      · rw [← h1, h0]
      · exact (hg _ h1).le
  · rcases h k with ⟨Z, e⟩ | ⟨g, h0, hg, e⟩
    · rw [e]
      exact average_pos_qex _ hn (hrefl t) hk
    · rw [e]
      exact hg _ hk
  · rcases h k with ⟨Z, e⟩ | ⟨g, h0, hg, e⟩
    · rw [e]
      exact Finset.sum_eq_zero fun s _ => by rw [hk, mul_zero]
    · rw [e, hk, h0]

variable [Fintype d] [DecidableEq d]

/-- Helper: the skip `0` or `1` is added to a map that keeps signs and zero coordinates. -/
private theorem keeps_skip_qex {Φ : Matrix T d ℝ → Matrix T d ℝ} (h : Keeps_qex Φ)
    {M : Matrix d d ℝ} (hM : M = 0 ∨ M = 1) : Keeps_qex fun n => n * M + Φ n := by
  rcases hM with rfl | rfl
  · simpa only [Matrix.mul_zero, zero_add] using h
  · simp only [Matrix.mul_one]
    exact ⟨fun n hn t k => add_nonneg (hn t k) (h.nonneg n hn t k),
      fun n hn t k hk => add_pos hk (h.pos n hn t k hk),
      fun n k hk t => by rw [Matrix.add_apply, hk, h.zero n k hk, add_zero]⟩

private theorem mixes_skip_qex {sees : T → T → Prop} {Φ : Matrix T d ℝ → Matrix T d ℝ}
    (h : Mixes_qex sees Φ) {M : Matrix d d ℝ} (hM : M = 0 ∨ M = 1) :
    Mixes_qex sees fun n => n * M + Φ n := by
  rcases hM with rfl | rfl
  · simpa only [Matrix.mul_zero, zero_add] using h
  · simp only [Matrix.mul_one]
    exact fun n hn t s k hs hk => add_pos_of_nonneg_of_pos (hn t k) (h n hn t s k hs hk)

/-- Helper: a symmetric matrix `Q` is `0` if for all `i, j` some row `a e_i + b e_j` with
`a, b > 0` (for `i = j`: `a e_i`) has `r Q rᵀ = 0`. The row `r` is given by its support. -/
private theorem eq_zero_of_pairs_qex {Q : Matrix d d ℝ} (hQ : Qᵀ = Q)
    (h : ∀ i j, ∃ r : d → ℝ, 0 < r i ∧ 0 < r j ∧ (∀ k, k ≠ i → k ≠ j → r k = 0)
      ∧ (r ᵥ* Q) ⬝ᵥ r = 0) : Q = 0 := by
  -- the case `i = j`
  have hd : ∀ i, Q i i = 0 := by
    intro i
    obtain ⟨r, hi, -, hr, e⟩ := h i i
    have er : r = r i • Pi.single i (1 : ℝ) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hr k hk hk, hk]
    generalize r i = a at hi er
    rw [er, Matrix.smul_vecMul, single_one_vecMul, smul_dotProduct, dotProduct_smul,
      dotProduct_single, Matrix.row_apply, smul_eq_mul, smul_eq_mul, mul_one] at e
    exact (mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hi.ne')).resolve_left hi.ne'
  ext i j
  by_cases hij : i = j
  · rw [← hij, hd, Matrix.zero_apply]
  -- the case `i ≠ j`
  obtain ⟨r, hi, hj, hr, e⟩ := h i j
  have er : r = r i • Pi.single i (1 : ℝ) + r j • Pi.single j (1 : ℝ) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [hij]
    · by_cases hk' : k = j
      · subst hk'; simp [hk]
      · simp [hr k hk hk', hk, hk']
  have hs : Q j i = Q i j := congrFun (congrFun hQ i) j
  generalize r i = a at hi er
  generalize r j = b' at hj er
  rw [er] at e
  simp only [Matrix.add_vecMul, Matrix.smul_vecMul, single_one_vecMul,
    dotProduct_add, dotProduct_smul, dotProduct_single, Matrix.row_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, hd, hs, mul_zero, zero_add, add_zero] at e
  have e' : (2 * (a * b')) * Q i j = 0 := by linarith
  exact (mul_eq_zero.1 e').resolve_left (by positivity)

variable [Fintype V] [DecidableEq V]

omit [Fintype d] [DecidableEq d] in
/-- Helper: the rows of `h_0` on a context are the words of the context. -/
private theorem oneHot_mul_qex (E : Matrix V d ℝ) (c : T → V) (t : T) (k : d) :
    (oneHot c * E) t k = E (c t) k := by
  simp [Matrix.mul_apply, oneHot]

/-- Helper: **the abstract statement.** The words are the basis rows, every block keeps signs and
common zero coordinates, and the first block mixes the tokens. -/
private theorem quadricFree_of_keeps_qex {A : Arch T d (L + 1)} (θ : Params A V dOut) {w : V → d}
    (hw : Function.Surjective w) (hE : ∀ v, θ.E v = Pi.single (w v) (1 : ℝ))
    {sees : T → T → Prop} (hk : ∀ ℓ, Keeps_qex fun n => A.f ℓ (A.χ n * θ.read ℓ) * θ.write ℓ)
    (hm : Mixes_qex sees fun n => A.f 0 (A.χ n * θ.read 0) * θ.write 0)
    {t s : T} (hst : s ≠ t) (hts : sees t s) :
    (∀ ℓ : Fin (L + 1), QuadricFree A 0 θ ℓ.succ ∧ QuadricFree A 1 θ ℓ.succ)
      ∧ HullNonzero A θ ∧ ∀ (c : T → V) (j : Fin (L + 2)) (t : T),
        hidden A 1 θ (oneHot c) j t ≠ 0 := by
  classical
  -- the entries of `h_0`
  have hE' : ∀ (c : T → V) t k, (oneHot c * θ.E) t k = if k = w (c t) then 1 else 0 := by
    intro c t k
    rw [oneHot_mul_qex, hE, Pi.single_apply]
  have h0n : ∀ (c : T → V) t k, 0 ≤ (oneHot c * θ.E) t k := by
    intro c t k
    rw [hE']
    split_ifs <;> norm_num
  -- (a) all entries are `≥ 0`
  have ha : ∀ S : Fin (L + 1) → Matrix d d ℝ, (∀ ℓ, S ℓ = 0 ∨ S ℓ = 1) → ∀ c : T → V,
      ∀ j t k, 0 ≤ hidden A S θ (oneHot c) j t k := by
    intro S hS c j
    induction j using Fin.induction with
    | zero => rw [hidden_zero]; exact h0n c
    | succ ℓ ih => rw [hidden_succ]; exact (keeps_skip_qex (hk ℓ) (hS ℓ)).nonneg _ ih
  -- (b) a positive entry stays positive
  have hb : ∀ S : Fin (L + 1) → Matrix d d ℝ, (∀ ℓ, S ℓ = 0 ∨ S ℓ = 1) → ∀ c : T → V,
      ∀ j t, 0 < hidden A S θ (oneHot c) j t (w (c t)) := by
    intro S hS c j
    induction j using Fin.induction with
    | zero => intro t; rw [hidden_zero, hE', ite_eq_left rfl]; exact one_pos
    | succ ℓ ih =>
      intro t
      rw [hidden_succ]
      exact (keeps_skip_qex (hk ℓ) (hS ℓ)).pos _ (ha S hS c _) t _ (ih t)
  -- (c) a coordinate that no word of the context has stays zero
  have hc : ∀ S : Fin (L + 1) → Matrix d d ℝ, (∀ ℓ, S ℓ = 0 ∨ S ℓ = 1) → ∀ (c : T → V) k,
      (∀ t, k ≠ w (c t)) → ∀ j t, hidden A S θ (oneHot c) j t k = 0 := by
    intro S hS c k hck j
    induction j using Fin.induction with
    | zero => intro t; rw [hidden_zero, hE', ite_eq_right (hck t)]
    | succ ℓ ih => rw [hidden_succ]; exact (keeps_skip_qex (hk ℓ) (hS ℓ)).zero _ k ih
  -- after the first block the row at `t` has the coordinate of the word at `s`
  have hs : ∀ S : Fin (L + 1) → Matrix d d ℝ, (∀ ℓ, S ℓ = 0 ∨ S ℓ = 1) → ∀ (c : T → V)
      (ℓ : Fin (L + 1)), 0 < hidden A S θ (oneHot c) ℓ.succ t (w (c s)) := by
    intro S hS c ℓ
    induction ℓ using Fin.induction with
    | zero =>
      rw [hidden_succ]
      exact mixes_skip_qex hm (hS 0) _ (ha S hS c _) t s _ hts (hb S hS c _ s)
    | succ ℓ ih =>
      rw [hidden_succ]
      exact (keeps_skip_qex (hk ℓ.succ) (hS ℓ.succ)).pos _ (ha S hS c _) t _ ih
  -- so the rows at `t` on the contexts with `e_i` at `t` and `e_j` elsewhere determine `Q`
  have hq : ∀ S : Fin (L + 1) → Matrix d d ℝ, (∀ ℓ, S ℓ = 0 ∨ S ℓ = 1) → ∀ ℓ : Fin (L + 1),
      QuadricFree A S θ ℓ.succ := by
    intro S hS ℓ Q hQ h
    refine eq_zero_of_pairs_qex hQ fun i j => ?_
    obtain ⟨vi, hi⟩ := hw i
    obtain ⟨vj, hj⟩ := hw j
    let c : T → V := fun t' => if t' = t then vi else vj
    have hct : w (c t) = i := by simp only [c, ite_true, hi]
    have hcs : w (c s) = j := by simp only [c, hst, ite_false, hj]
    refine ⟨hidden A S θ (oneHot c) ℓ.succ t, ?_, ?_, fun k hki hkj => ?_, h c t⟩
    · have h1 := hb S hS c ℓ.succ t
      rwa [hct] at h1
    · have h1 := hs S hS c ℓ
      rwa [hcs] at h1
    · refine hc S hS c k (fun t' => ?_) _ t
      by_cases ht' : t' = t
      · rw [ht', hct]; exact hki
      · simp only [c, ht', ite_false, hj]; exact hkj
  refine ⟨fun ℓ => ⟨hq 0 (fun _ => Or.inl rfl) ℓ, hq 1 (fun _ => Or.inr rfl) ℓ⟩, ?_, ?_⟩
  · -- no zero row, from any hidden state with nonnegative nonzero rows
    have hn : ∀ (j : Fin (L + 2)) (h : Matrix T d ℝ), (∀ t k, 0 ≤ h t k) →
        (∀ t, ∃ k, 0 < h t k) → NonzeroFrom A θ j h := by
      intro j
      induction j using Fin.reverseInduction with
      | last =>
        intro h _ h2
        rw [nonzeroFrom_last]
        intro t ht
        obtain ⟨k, hk'⟩ := h2 t
        rw [ht] at hk'
        exact lt_irrefl _ hk'
      | cast ℓ ih =>
        intro h h1 h2
        rw [nonzeroFrom_castSucc]
        refine ⟨fun t ht => ?_, ih _ ((hk ℓ).nonneg h h1) fun t => ?_⟩
        · obtain ⟨k, hk'⟩ := h2 t
          rw [ht] at hk'
          exact lt_irrefl _ hk'
        · obtain ⟨k, hk'⟩ := h2 t
          exact ⟨k, (hk ℓ).pos h h1 t k hk'⟩
    -- the convex hull of the words lies in the standard simplex
    intro h hh
    have hsub : convexHull ℝ (Set.range θ.E) ⊆ {v | (∀ k, 0 ≤ v k) ∧ ∑ k, v k = 1} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨v, rfl⟩
        rw [hE]
        refine ⟨fun k => ?_, ?_⟩
        · rw [Pi.single_apply]
          split_ifs <;> norm_num
        · simp
      · intro x hx y hy a b' ha hb' hab
        refine ⟨fun k => add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb' (hy.1 k)), ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]
    refine hn 0 h (fun t k => (hsub (hh t)).1 k) fun t => ?_
    by_contra hneg
    push Not at hneg
    have h1 : ∑ k, h t k ≤ 0 := Finset.sum_nonpos fun k _ => hneg k
    rw [(hsub (hh t)).2] at h1
    exact absurd h1 (by norm_num)
  · intro c j t ht
    have h1 := hb 1 (fun _ => Or.inr rfl) c j t
    rw [ht] at h1
    exact lt_irrefl _ h1

omit [Fintype V] [DecidableEq V] in
/-- Helper: a column of the read with the only entry `1` at `k` reads the coordinate `k`. -/
private theorem mul_pick_qex {n : Type*} (h : Matrix T d ℝ) (R : Matrix d n ℝ) (p : n) (k : d)
    (hR : ∀ i, R i p = if i = k then 1 else 0) (t : T) : (h * R) t p = h t k := by
  simp [Matrix.mul_apply, hR]

omit [Fintype d] [DecidableEq d] [Fintype V] [DecidableEq V] in
/-- Helper: a column of the write with the only entry `1` at `p` picks the hidden unit `p`. -/
private theorem mul_write_qex {n : Type*} [Fintype n] (M : Matrix T n ℝ) (W : Matrix n d ℝ)
    (p : n) (k : d) [DecidableEq n] (hW : ∀ q, W q k = if q = p then 1 else 0) (t : T) :
    (M * W) t k = M t p := by
  simp [Matrix.mul_apply, hW]

omit [DecidableEq d] [DecidableEq V] in
/-- Helper: a surjection from the words to the coordinates. -/
private theorem exists_words_qex [Nonempty d] (hdV : Fintype.card d ≤ Fintype.card V) :
    ∃ w : V → d, Function.Surjective w := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hdV
  exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩

omit [Fintype d] [DecidableEq d] [Fintype V] [DecidableEq V] in
/-- Helper: a map that keeps signs may be applied before the mixing. -/
private theorem Mixes_qex.comp {sees : T → T → Prop} {Φ Ψ : Matrix T d ℝ → Matrix T d ℝ}
    (h : Mixes_qex sees Φ) (h' : Keeps_qex Ψ) : Mixes_qex sees fun n => Φ (Ψ n) :=
  fun n hn t s k hs hk => h _ (h'.nonneg n hn) t s k hs (h'.pos n hn s k hk)

end Keeps

/-! ### Helpers: the blocks whose matrices are parts of the identity matrix -/

section Blocks

variable {T d : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}

omit [Fintype T] in
/-- Helper: the write that sends the hidden unit (or the head coordinate) `φ k` to `k`. -/
private noncomputable def pickWrite_qex {W : Type*} (φ : d → W) : Matrix W d ℝ :=
  open Classical in Matrix.of fun q k => if q = φ k then 1 else 0

omit [Fintype T] in
/-- Helper: the read of an attention part next to units with the columns `U`: queries and keys `0`,
and the coordinate `k` is a value of the head coordinate `φ k`. -/
private noncomputable def pickRead_qex {H dh hid R : Type*} (φ : d → H × dh ⊕ hid)
    (u : R → hid) : Matrix d (H × (dh ⊕ (dh ⊕ dh)) ⊕ R) ℝ :=
  open Classical in Matrix.of fun k c => match c with
    | Sum.inl (_, Sum.inl _) => 0
    | Sum.inl (_, Sum.inr (Sum.inl _)) => 0
    | Sum.inl (i, Sum.inr (Sum.inr q)) => if φ k = Sum.inl (i, q) then 1 else 0
    | Sum.inr r => if φ k = Sum.inr (u r) then 1 else 0

omit [Fintype T] in
/-- Helper: the value coordinate `φ k` of a head reads the coordinate `k`. -/
private theorem pickRead_mul_inl_qex {H dh hid R : Type*} {φ : d → H × dh ⊕ hid}
    (hφ : Function.Injective φ) (u : R → hid) (n : Matrix T d ℝ) {k : d} {i : H} {q : dh}
    (h : φ k = Sum.inl (i, q)) (t : T) :
    (n * pickRead_qex φ u) t (Sum.inl (i, Sum.inr (Sum.inr q))) = n t k := by
  classical
  refine mul_pick_qex n _ _ k (fun k' => ?_) t
  show (if φ k' = Sum.inl (i, q) then (1 : ℝ) else 0) = _
  simp only [← h, hφ.eq_iff]

omit [Fintype T] in
/-- Helper: the hidden unit `φ k` reads the coordinate `k`. -/
private theorem pickRead_mul_inr_qex {H dh hid R : Type*} {φ : d → H × dh ⊕ hid}
    (hφ : Function.Injective φ) (u : R → hid) (n : Matrix T d ℝ) {k : d} {r : R}
    (h : φ k = Sum.inr (u r)) (t : T) :
    (n * pickRead_qex φ u) t (Sum.inr r) = n t k := by
  classical
  refine mul_pick_qex n _ _ k (fun k' => ?_) t
  show (if φ k' = Sum.inr (u r) then (1 : ℝ) else 0) = _
  simp only [← h, hφ.eq_iff]

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the coordinate `k` of the output is the output of `φ k`. -/
private theorem mul_pickWrite_qex {W : Type*} [Fintype W] (φ : d → W) (M : Matrix T W ℝ) (t : T)
    (k : d) : (M * pickWrite_qex φ) t k = M t (φ k) := by
  classical
  exact mul_write_qex M _ (φ k) k (fun q => by simp [pickWrite_qex]) t

/-- Helper: a coordinate that is carried by a head is averaged with the weights of the head. -/
private theorem head_mlp_qex (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin L)
    {φ : d → H ℓ × dh ℓ ⊕ hid ℓ} (hφ : Function.Injective φ) {k : d} {p : H ℓ × dh ℓ}
    (h : φ k = Sum.inl p) : ∃ Z : Matrix T d ℝ → Matrix T T ℝ, ∀ n t,
      ((Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b).f ℓ
        (n * pickRead_qex φ id) * pickWrite_qex φ) t k
        = ∑ s, attnWeights sees (Z n) t s * n s k := by
  obtain ⟨i, q⟩ := p
  refine ⟨fun n => Matrix.of fun t' s' => (Real.sqrt (Fintype.card (dh ℓ)))⁻¹
    * (∑ k, ∑ k', (n * pickRead_qex φ id) t' (Sum.inl (i, Sum.inl k)) * K ℓ t' s' k k'
      * (n * pickRead_qex φ id) s' (Sum.inl (i, Sum.inr (Sum.inl k')))) + b ℓ i t' s',
    fun n t => ?_⟩
  refine (mul_pickWrite_qex (W := H ℓ × dh ℓ ⊕ hid ℓ) φ _ t k).trans ?_
  rw [h]
  exact Finset.sum_congr rfl fun s _ =>
    congrArg (_ * ·) (pickRead_mul_inl_qex hφ id n h s)

/-- Helper: the same for the networks with gated blocks. -/
private theorem head_gated_qex (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin L)
    {φ : d → H ℓ × dh ℓ ⊕ hid ℓ} (hφ : Function.Injective φ) {k : d} {p : H ℓ × dh ℓ}
    (h : φ k = Sum.inl p) : ∃ Z : Matrix T d ℝ → Matrix T T ℝ, ∀ n t,
      ((Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b).f ℓ
        (n * pickRead_qex φ (Sum.elim id id)) * pickWrite_qex φ) t k
        = ∑ s, attnWeights sees (Z n) t s * n s k := by
  obtain ⟨i, q⟩ := p
  refine ⟨fun n => Matrix.of fun t' s' => (Real.sqrt (Fintype.card (dh ℓ)))⁻¹
    * (∑ k, ∑ k', (n * pickRead_qex φ (Sum.elim id id)) t' (Sum.inl (i, Sum.inl k))
      * K ℓ t' s' k k' * (n * pickRead_qex φ (Sum.elim id id)) s'
        (Sum.inl (i, Sum.inr (Sum.inl k')))) + b ℓ i t' s',
    fun n t => ?_⟩
  refine (mul_pickWrite_qex (W := H ℓ × dh ℓ ⊕ hid ℓ) φ _ t k).trans ?_
  rw [h]
  exact Finset.sum_congr rfl fun s _ =>
    congrArg (_ * ·) (pickRead_mul_inl_qex hφ (Sum.elim id id) n h s)

/-- Helper: the coordinates of an attention block or a `tanh` or GELU block. -/
private theorem coordAct_mlp_qex (h0 : σ 0 = 0) (hσ : ∀ x, 0 < x → 0 < σ x)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin L) {φ : d → H ℓ × dh ℓ ⊕ hid ℓ}
    (hφ : Function.Injective φ) (k : d) : CoordAct_qex sees (fun n =>
      (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b).f ℓ
        (n * pickRead_qex φ id) * pickWrite_qex φ) k := by
  rcases h : φ k with p | u
  · exact Or.inl (head_mlp_qex χ ℓ hφ h)
  · refine Or.inr ⟨σ, h0, hσ, fun n t => ?_⟩
    refine (mul_pickWrite_qex (W := H ℓ × dh ℓ ⊕ hid ℓ) φ _ t k).trans ?_
    rw [h]
    exact congrArg σ (pickRead_mul_inr_qex hφ id n h t)

/-- Helper: the coordinates of an attention block or a gated block. -/
private theorem coordAct_gated_qex (hσ : ∀ x, 0 < x → 0 < σ x)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin L) {φ : d → H ℓ × dh ℓ ⊕ hid ℓ}
    (hφ : Function.Injective φ) (k : d) : CoordAct_qex sees (fun n =>
      (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b).f ℓ
        (n * pickRead_qex φ (Sum.elim id id)) * pickWrite_qex φ) k := by
  rcases h : φ k with p | u
  · exact Or.inl (head_gated_qex χ ℓ hφ h)
  · refine Or.inr ⟨fun x => σ x * x, mul_zero _, fun x hx => mul_pos (hσ x hx) hx, fun n t => ?_⟩
    refine (mul_pickWrite_qex (W := H ℓ × dh ℓ ⊕ hid ℓ) φ _ t k).trans ?_
    rw [h]
    exact congrArg₂ (fun x y => σ x * y)
      (pickRead_mul_inr_qex hφ (Sum.elim id id) n (r := Sum.inl u) h t)
      (pickRead_mul_inr_qex hφ (Sum.elim id id) n (r := Sum.inr u) h t)

omit [Fintype T] [DecidableEq d] in
/-- Helper: a block has a head coordinate or a hidden unit for every coordinate of the stream. -/
private theorem exists_slots_qex (hk : AttentionOrMlp d H dh hid) :
    ∃ φ : ∀ ℓ, d → H ℓ × dh ℓ ⊕ hid ℓ, ∀ ℓ, Function.Injective (φ ℓ) := by
  have h : ∀ ℓ, ∃ φ : d → H ℓ × dh ℓ ⊕ hid ℓ, Function.Injective φ := fun ℓ => by
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := d) (β := H ℓ × dh ℓ ⊕ hid ℓ)
      (by rw [Fintype.card_sum, Fintype.card_prod]; exact hk.width_total ℓ)
    exact ⟨f, f.injective⟩
  exact Classical.skolem.1 h

private theorem tanh_pos_qex {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos x)

private theorem gelu_pos_qex {x : ℝ} (hx : 0 < x) : 0 < gelu x := mul_pos hx (gaussCdf_pos x)

end Blocks


variable {T : Type u} {d dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dOut] [Fintype V] [DecidableEq V]
variable {H dh hid : Fin (L + 1) → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}

omit [Fintype dOut] in
/-- **One choice of weights,** attention blocks and `tanh` or GELU blocks, the first one an
attention
block: every hidden state after the first block is `QuadricFree`, without skips and with identity
skips, and no hidden state has a zero row, also when the tokens are points of the convex hull of the
words. -/
theorem exists_quadricFree_attentionPosMlp (hσ : σ = Real.tanh ∨ σ = gelu)
    {χ : Matrix T d ℝ → Matrix T d ℝ} (hχ : χ = id ∨ ∃ ε : ℝ, 0 ≤ ε ∧ χ = rmsNorm ε)
    [Nonempty d] (hdV : Fintype.card d ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s) :
    ∃ θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) V dOut,
      (∀ ℓ : Fin (L + 1), QuadricFree _ 0 θ ℓ.succ ∧ QuadricFree _ 1 θ ℓ.succ)
        ∧ HullNonzero _ θ ∧ ∀ (c : T → V) (j : Fin (L + 2)) (t : T),
          hidden _ 1 θ (oneHot c) j t ≠ 0 := by
  classical
  obtain ⟨w, hw⟩ := exists_words_qex (d := d) (V := V) hdV
  obtain ⟨φ, hφ⟩ := exists_slots_qex hk
  have hσ0 : σ 0 = 0 := by
    rcases hσ with rfl | rfl
    · exact Real.tanh_zero
    · exact zero_mul _
  have hσ1 : ∀ x, 0 < x → 0 < σ x := by
    rcases hσ with rfl | rfl
    · exact fun x => tanh_pos_qex
    · exact fun x => gelu_pos_qex
  -- the words are the basis rows, the other matrices are parts of the identity matrix
  let θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) V dOut :=
    ⟨Matrix.of fun v => Pi.single (w v) (1 : ℝ), fun ℓ => pickRead_qex (φ ℓ) id,
      fun ℓ => pickWrite_qex (φ ℓ), 0⟩
  have hc := keeps_chi_qex hχ
  refine ⟨θ, quadricFree_of_keeps_qex θ hw (fun v => rfl) (sees := sees) (fun ℓ => ?_) ?_ hst hts⟩
  · -- every block keeps signs and common zero coordinates
    exact (keeps_of_coordAct_qex hrefl (coordAct_mlp_qex hσ0 hσ1 χ ℓ (hφ ℓ))).comp hc
  · -- the first block has no hidden units, so its heads carry all coordinates
    refine Mixes_qex.comp (Φ := fun n =>
      (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b).f 0
        (n * pickRead_qex (φ 0) id) * pickWrite_qex (φ 0)) ?_ hc
    intro n hn t s k hs hk'
    rcases h : φ 0 k with p | u
    · obtain ⟨Z, hZ⟩ := head_mlp_qex (sees := sees) (σ := σ) (K := K) (b := b) χ 0 (hφ 0) h
      exact (average_pos_qex (Z n) hn hs hk').trans_eq (hZ n t).symm
    · exact h0.elim u

omit [Fintype dOut] in
/-- **One choice of weights,** attention blocks and SwiGLU or GeGLU blocks, the first one an
attention block. -/
theorem exists_quadricFree_attentionPosGated (hσ : σ = silu ∨ σ = gelu)
    {χ : Matrix T d ℝ → Matrix T d ℝ} (hχ : χ = id ∨ ∃ ε : ℝ, 0 ≤ ε ∧ χ = rmsNorm ε)
    [Nonempty d] (hdV : Fintype.card d ≤ Fintype.card V) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hrefl : ∀ t, sees t t) {t s : T} (hst : s ≠ t) (hts : sees t s) :
    ∃ θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) V dOut,
      (∀ ℓ : Fin (L + 1), QuadricFree _ 0 θ ℓ.succ ∧ QuadricFree _ 1 θ ℓ.succ)
        ∧ HullNonzero _ θ ∧ ∀ (c : T → V) (j : Fin (L + 2)) (t : T),
          hidden _ 1 θ (oneHot c) j t ≠ 0 := by
  classical
  obtain ⟨w, hw⟩ := exists_words_qex (d := d) (V := V) hdV
  obtain ⟨φ, hφ⟩ := exists_slots_qex hk
  have hσ1 : ∀ x, 0 < x → 0 < σ x := by
    rcases hσ with rfl | rfl
    · exact fun x hx => div_pos hx (by positivity)
    · exact fun x => gelu_pos_qex
  -- the words are the basis rows, the other matrices are parts of the identity matrix
  let θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) V dOut :=
    ⟨Matrix.of fun v => Pi.single (w v) (1 : ℝ), fun ℓ => pickRead_qex (φ ℓ) (Sum.elim id id),
      fun ℓ => pickWrite_qex (φ ℓ), 0⟩
  have hc := keeps_chi_qex hχ
  refine ⟨θ, quadricFree_of_keeps_qex θ hw (fun v => rfl) (sees := sees) (fun ℓ => ?_) ?_ hst hts⟩
  · -- every block keeps signs and common zero coordinates
    exact (keeps_of_coordAct_qex hrefl (coordAct_gated_qex hσ1 χ ℓ (hφ ℓ))).comp hc
  · -- the first block has no hidden units, so its heads carry all coordinates
    refine Mixes_qex.comp (Φ := fun n =>
      (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b).f 0
        (n * pickRead_qex (φ 0) (Sum.elim id id)) * pickWrite_qex (φ 0)) ?_ hc
    intro n hn t s k hs hk'
    rcases h : φ 0 k with p | u
    · obtain ⟨Z, hZ⟩ := head_gated_qex (sees := sees) (σ := σ) (K := K) (b := b) χ 0 (hφ 0) h
      exact (average_pos_qex (Z n) hn hs hk').trans_eq (hZ n t).symm
    · exact h0.elim u

end Skips
