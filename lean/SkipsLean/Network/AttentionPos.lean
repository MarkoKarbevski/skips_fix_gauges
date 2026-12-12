import SkipsLean.Network.AttentionAnalytic
import SkipsLean.Dimension.Space

/-!
# Attention blocks with a position kernel and a position bias

Rotary position embeddings (Su et al., 2021, "RoFormer: Enhanced Transformer with Rotary Position
Embedding", Section 3.2): "`f_{q,k}(x_m, m) = R^d_{Θ,m} W_{q,k} x_m`", "`R^d_Θ` is an orthogonal
matrix", and "`q_m^⊤ k_n = x_m^⊤ W_q R^d_{Θ,n−m} W_k x_n`". In the notation of the papers of this
repository (tokens are rows): the query of the token at position `t` is `n_t W_{Q,i} R^t`, the key
of the token at position `s` is `n_s W_{K,i} R^s`, and the score of token `s` for token `t` is
`n_t W_{Q,i} R^{t−s} W_{K,i}^⊤ n_s^⊤ / √d_h`. The values are not rotated.

ALiBi (Press et al., 2022, "Train Short, Test Long: Attention with Linear Biases Enables Input
Length Extrapolation", Section 2): "The only modification we apply is after the query-key dot
product, where we add a static, non-learned bias: `softmax(q_i K^⊤ + m · [−(i−1), …, −2, −1, 0])`,
where scalar `m` is a head-specific slope fixed before training."

Both are cases of one block. Block `ℓ` has a fixed *position kernel* `K ℓ t s`, a `d_h × d_h`
matrix for every pair of tokens, the same for all heads of the block, and a fixed *position bias*
`b ℓ i t s`, a number for every head and every pair of tokens. Neither is trained. The score of
token `s` for token `t` in head `i` is

  `q_t (K ℓ t s) k_s^⊤ / √d_h + b ℓ i t s`,   `q_t = n_t W_{Q,i}`, `k_s = n_s W_{K,i}`.

* `K ℓ t s = 1`, `b = 0`: the block of `Network/Attention.lean` (no position encoding).
* `K ℓ t s = R^{pos t} (R^{pos s})^⊤` (`rotKernel`), `b = 0`: rotary embeddings with the matrix
  `R` and the positions `pos`; for an orthogonal `R` the kernel is `R^{pos t − pos s}`.
* `K ℓ t s = 1`, `b ℓ i t s = −μ_i (pos t − pos s)`: ALiBi.

Stated here:

* `posScores`, `attentionPosBlock`, `Arch.attentionPos`: the block and the networks of such
  blocks, in the frame of `Arch`, with the reads and writes of `Arch.attention`.
* `f_attentionPos_mul`: the block of `Arch.attentionPos` on a hidden state.
* `attentionPosBlock_one_zero`, `f_attentionPos_one_zero`: without kernel and bias it is the block
  of `Network/Attention.lean`.
* `analyticOnNhd_f_attentionPos`, `differentiable_f_attentionPos`: the block is real-analytic.
* `rotKernel`, `rotKernel_eq_pow`, `commute_rotKernel`: the kernel of rotary embeddings.
* `Params.toPos`, `Params.ofPos`, `Params.posEquiv`: the parameters of `Arch.attentionPos` are
  those of `Arch.attention` (the same matrices), as vector spaces.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T d : Type*} {L : ℕ} [Fintype T] [Fintype d]

/-- **The scores of a head with a position kernel and a position bias:** for the queries `Qm`
(row `t` is `q_t`) and the keys `Km` (row `s` is `k_s`), entry `(t, s)` is
`c · q_t (K t s) k_s^⊤ + b t s`. -/
def posScores {n : Type*} [Fintype n] (c : ℝ) (K : T → T → Matrix n n ℝ) (b : T → T → ℝ)
    (Qm Km : Matrix T n ℝ) : Matrix T T ℝ :=
  Matrix.of fun t s => c * (Qm t ⬝ᵥ (K t s *ᵥ Km s)) + b t s

/-- **An attention block with a position kernel `K` and a position bias `b`:** `H` heads of
dimension `d_h`; head `i` has the scores `posScores (1/√d_h) K (b i) (h W_{Q,i}) (h W_{K,i})`,
their weights row by row, and the output `P_i h W_{V,i} W_{O,i}`. -/
noncomputable def attentionPosBlock (sees : T → T → Prop) [DecidableRel sees] {H dh : Type*}
    [Fintype H] [Fintype dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (WQ WK WV : H → Matrix d dh ℝ) (WO : H → Matrix dh d ℝ) (h : Matrix T d ℝ) : Matrix T d ℝ :=
  ∑ i, attnWeights sees
      (posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b i) (h * WQ i) (h * WK i))
    * h * (WV i * WO i)

/-- **A network of attention blocks with position kernels and position biases:** as
`Arch.attention`, with the same reads and writes; in block `ℓ`, head `i` has the scores
`⟨q_t (K ℓ t s), k_s⟩ / √d_h + b ℓ i t s`. The kernel and the bias are fixed, not trained. -/
noncomputable abbrev Arch.attentionPos (sees : T → T → Prop) [DecidableRel sees]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (H dh : Fin L → Type) [∀ ℓ, Fintype (H ℓ)]
    [∀ ℓ, Fintype (dh ℓ)] (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) : Arch T d L where
  r ℓ := H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))
  w ℓ := H ℓ × dh ℓ
  f ℓ M := Matrix.of fun t p =>
    ∑ s, attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card (dh ℓ)))⁻¹
        * (∑ k, ∑ k', M t' (p.1, Sum.inl k) * K ℓ t' s' k k' * M s' (p.1, Sum.inr (Sum.inl k')))
        + b ℓ p.1 t' s') t s
      * M s (p.1, Sum.inr (Sum.inr p.2))
  χ := χ

omit [Fintype T] in
/-- The scores of head `i`, written with the read `R`, are `posScores`. -/
private theorem scores_eq_pos_atp {H dh : Type*} [Fintype H] [Fintype dh] (c : ℝ)
    (K : T → T → Matrix dh dh ℝ) (b : T → T → ℝ) (h : Matrix T d ℝ)
    (R : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) (i : H) :
    (Matrix.of fun t' s' =>
        c * (∑ k, ∑ k', (h * R) t' (i, Sum.inl k) * K t' s' k k'
          * (h * R) s' (i, Sum.inr (Sum.inl k'))) + b t' s')
      = posScores c K b (h * R.submatrix id fun k => (i, Sum.inl k))
          (h * R.submatrix id fun k => (i, Sum.inr (Sum.inl k))) := by
  ext t' s'
  simp only [posScores, Matrix.of_apply, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Matrix.submatrix_apply, id, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  ring_nf

/-- The values of head `i` weighted by `P`, times the rows `(i, ·)` of the write, are
`P h W_{V,i} W_{O,i}`. -/
private theorem values_eq_pos_atp {H dh : Type*} [Fintype H] [Fintype dh] (P : Matrix T T ℝ)
    (h : Matrix T d ℝ) (R : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) (W : Matrix (H × dh) d ℝ)
    (i : H) (t : T) (a : d) :
    ∑ k, (∑ s, P t s * (h * R) s (i, Sum.inr (Sum.inr k))) * W (i, k) a
      = (P * h * ((R.submatrix id fun k => (i, Sum.inr (Sum.inr k)))
          * W.submatrix (fun k => (i, k)) id)) t a := by
  -- `P h W_V W_O = (P (h W_V)) W_O`, and `h W_V` is the value columns of `h R`
  rw [Matrix.mul_assoc P, ← Matrix.mul_assoc h, ← Matrix.mul_assoc P]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

/-- **The block of `Arch.attentionPos` on a hidden state:** with the read `R` and the write `W`,
the output of block `ℓ` is the block with the position kernel `K ℓ` and the position bias `b ℓ`
whose head `i` has the query, key and value matrices in the columns `(i, ·)` of `R` and the output
matrix in the rows `(i, ·)` of `W`. -/
theorem f_attentionPos_mul (sees : T → T → Prop) [DecidableRel sees]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (H dh : Fin L → Type) [∀ ℓ, Fintype (H ℓ)]
    [∀ ℓ, Fintype (dh ℓ)] (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (ℓ : Fin L) (h : Matrix T d ℝ)
    (R : Matrix d (H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ℝ) (W : Matrix (H ℓ × dh ℓ) d ℝ) :
    (Arch.attentionPos sees χ H dh K b).f ℓ (h * R) * W
      = attentionPosBlock sees (K ℓ) (b ℓ)
          (fun i => R.submatrix id fun k => (i, Sum.inl k))
          (fun i => R.submatrix id fun k => (i, Sum.inr (Sum.inl k)))
          (fun i => R.submatrix id fun k => (i, Sum.inr (Sum.inr k)))
          (fun i => W.submatrix (fun k => (i, k)) id) h := by
  ext t a
  simp only [attentionPosBlock, Matrix.sum_apply]
  -- split the sum over the rows `(i, k)` of the write by head
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- head `i`: its scores are the `posScores`, its output is `P_i h W_{V,i} W_{O,i}`
  rw [← scores_eq_pos_atp, ← values_eq_pos_atp]
  rfl

omit [Fintype T] in
/-- Scores with kernel `1` and bias `0` are `h (c W_Q W_Kᵀ) hᵀ`. -/
private theorem posScores_one_zero_atp {dh : Type*} [Fintype dh] [DecidableEq dh] (c : ℝ)
    (h : Matrix T d ℝ) (WQ WK : Matrix d dh ℝ) :
    posScores c (fun _ _ => (1 : Matrix dh dh ℝ)) (fun _ _ => 0) (h * WQ) (h * WK)
      = h * (c • (WQ * WKᵀ)) * hᵀ := by
  ext t' s'
  simp only [posScores, Matrix.of_apply, Matrix.one_mulVec, add_zero, dotProduct,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  -- both sides are `c ∑_{a,b,k} h t' a WQ a k h s' b WK b k`: reorder the sums
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Without a kernel and a bias the block is the attention block of `Network/Attention.lean`:**
for `K t s = 1` and `b = 0`. -/
theorem attentionPosBlock_one_zero (sees : T → T → Prop) [DecidableRel sees] {H dh : Type*}
    [Fintype H] [Fintype dh] [DecidableEq dh] (WQ WK WV : H → Matrix d dh ℝ)
    (WO : H → Matrix dh d ℝ) (h : Matrix T d ℝ) :
    attentionPosBlock sees (fun _ _ => (1 : Matrix dh dh ℝ)) (fun _ _ _ => 0) WQ WK WV WO h
      = attentionBlock sees WQ WK WV WO h := by
  unfold attentionPosBlock attentionBlock attnHeads
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [posScores_one_zero_atp]

omit [Fintype d] in
/-- **Without a kernel and a bias, `Arch.attentionPos` has the maps of `Arch.attention`.** -/
theorem f_attentionPos_one_zero (sees : T → T → Prop) [DecidableRel sees]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (H dh : Fin L → Type) [∀ ℓ, Fintype (H ℓ)]
    [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, DecidableEq (dh ℓ)] (ℓ : Fin L) :
    (Arch.attentionPos sees χ H dh (fun _ _ _ => 1) (fun _ _ _ _ => 0)).f ℓ
      = (Arch.attention sees χ H dh).f ℓ := by
  funext M
  ext t p
  simp only [Matrix.of_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  -- the score matrices agree entrywise: the sum with the kernel `1` collapses
  have hZ : (Matrix.of fun t' s' => (Real.sqrt (Fintype.card (dh ℓ)))⁻¹
        * ∑ k, ∑ k', M t' (p.1, Sum.inl k) * (1 : Matrix (dh ℓ) (dh ℓ) ℝ) k k'
            * M s' (p.1, Sum.inr (Sum.inl k')) + 0)
      = Matrix.of fun t' s' => (Real.sqrt (Fintype.card (dh ℓ)))⁻¹
        * ∑ k, M t' (p.1, Sum.inl k) * M s' (p.1, Sum.inr (Sum.inl k)) := by
    ext t' s'
    simp [Matrix.one_apply]
  rw [hZ]

/-- The denominator of row `t` of the weights is positive when token `t` sees some token. -/
private theorem attnWeights_den_pos_atp (sees : T → T → Prop) [DecidableRel sees]
    (Z : Matrix T T ℝ) (t : T) (ht : ∃ s, sees t s) :
    0 < ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
  obtain ⟨s, hs⟩ := ht
  refine Finset.sum_pos' (fun s' _ => ?_) ⟨s, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  · simp only [hs, ite_true]
    exact Real.exp_pos _

/-- An entry of the weights of analytic scores is analytic. -/
private theorem analyticOnNhd_attnWeights_entry_atp (sees : T → T → Prop) [DecidableRel sees]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : E → Matrix T T ℝ)
    (hZ : ∀ t s, AnalyticOnNhd ℝ (fun h => Z h t s) Set.univ) (t s : T) :
    AnalyticOnNhd ℝ (fun h => attnWeights sees (Z h) t s) Set.univ := by
  simp only [attnWeights, Matrix.of_apply]
  by_cases hs : sees t s
  · simp only [hs, ite_true]
    refine (hZ t s).rexp.div (Finset.analyticOnNhd_fun_sum _ fun s' _ => ?_)
      fun h _ => (attnWeights_den_pos_atp sees (Z h) t ⟨s, hs⟩).ne'
    by_cases hs' : sees t s'
    · simp only [hs', ite_true]
      exact (hZ t s').rexp
    · simp only [hs', ite_false]
      exact analyticOnNhd_const
  · simp only [hs, ite_false]
    exact analyticOnNhd_const

omit [Fintype d] in
/-- The map of a block of `Arch.attentionPos` is real-analytic, for every mask, kernel and
bias. -/
theorem analyticOnNhd_f_attentionPos (sees : T → T → Prop) [DecidableRel sees]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (H dh : Fin L → Type) [∀ ℓ, Fintype (H ℓ)]
    [∀ ℓ, Fintype (dh ℓ)] (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.attentionPos sees χ H dh K b).f ℓ) Set.univ := by
  show AnalyticOnNhd ℝ (fun M : Matrix T (H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ℝ =>
    (Matrix.of fun t p =>
    ∑ s, attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card (dh ℓ)))⁻¹
        * (∑ k, ∑ k', M t' (p.1, Sum.inl k) * K ℓ t' s' k k'
          * M s' (p.1, Sum.inr (Sum.inl k'))) + b ℓ p.1 t' s') t s
      * M s (p.1, Sum.inr (Sum.inr p.2)) : Matrix T (H ℓ × dh ℓ) ℝ)) Set.univ
  -- entry `(t, p)`: a sum over `s` of a weight times an entry of `M`
  refine AnalyticOnNhd.pi fun t => AnalyticOnNhd.pi fun p => ?_
  simp only [Matrix.of_apply]
  refine Finset.analyticOnNhd_fun_sum _ fun s _ => ?_
  refine AnalyticOnNhd.mul ?_ (analyticOnNhd_matrix_entry s _)
  -- the weight is analytic since the scores are polynomials in the entries of `M`
  refine analyticOnNhd_attnWeights_entry_atp sees _ (fun t' s' => ?_) t s
  simp only [Matrix.of_apply]
  refine (analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun k _ =>
    Finset.analyticOnNhd_fun_sum _ fun k' _ => ?_)).add analyticOnNhd_const
  exact ((analyticOnNhd_matrix_entry t' _).mul analyticOnNhd_const).mul
    (analyticOnNhd_matrix_entry s' _)

omit [Fintype d] in
/-- The map of a block of `Arch.attentionPos` is differentiable. -/
theorem differentiable_f_attentionPos (sees : T → T → Prop) [DecidableRel sees]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (H dh : Fin L → Type) [∀ ℓ, Fintype (H ℓ)]
    [∀ ℓ, Fintype (dh ℓ)] (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (ℓ : Fin L) :
    Differentiable ℝ ((Arch.attentionPos sees χ H dh K b).f ℓ) :=
  fun M => ((analyticOnNhd_f_attentionPos sees χ H dh K b ℓ) M (Set.mem_univ M)).differentiableAt

/-! ### The kernel of rotary embeddings -/

/-- **The position kernel of rotary embeddings:** the query of the token at position `pos t` is
multiplied by `R ^ pos t` and the key of the token at position `pos s` by `R ^ pos s`, so the
score involves `R ^ pos t * (R ^ pos s)ᵀ`. -/
def rotKernel {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ) (pos : T → ℕ)
    (t s : T) : Matrix n n ℝ :=
  R ^ pos t * (R ^ pos s)ᵀ

omit [Fintype T] in
/-- **For an orthogonal `R` the kernel of rotary embeddings is `R^{pos t − pos s}`:** if
`R Rᵀ = 1` and `pos t = pos s + m`, then `R ^ pos t * (R ^ pos s)ᵀ = R ^ m`. -/
theorem rotKernel_eq_pow {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ)
    (hR : R * Rᵀ = 1) (pos : T → ℕ) (t s : T) (m : ℕ) (h : pos t = pos s + m) :
    rotKernel R pos t s = R ^ m := by
  -- `R ^ k` is orthogonal for every `k`
  have hk : ∀ k : ℕ, R ^ k * (R ^ k)ᵀ = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R ^ k), ih,
        Matrix.one_mul, hR]
  -- `R ^ (pos s + m) = R ^ m * R ^ pos s`
  unfold rotKernel
  rw [h, add_comm, pow_add, Matrix.mul_assoc, hk, Matrix.mul_one]

omit [Fintype T] in
/-- **A matrix that commutes with an orthogonal `R` commutes with the kernel of rotary
embeddings**, at every pair of tokens. -/
theorem commute_rotKernel {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ)
    (hR : R * Rᵀ = 1) (Γ : Matrix n n ℝ) (hΓ : Γ * R = R * Γ) (pos : T → ℕ) (t s : T) :
    Γ * rotKernel R pos t s = rotKernel R pos t s * Γ := by
  have hR' : Rᵀ * R = 1 := mul_eq_one_comm.mp hR
  have h1 : Commute Γ R := hΓ
  -- `Rᵀ` is the two-sided inverse of `R`, so `Γ` commutes with it too
  have h2 : Commute Γ Rᵀ := by
    show Γ * Rᵀ = Rᵀ * Γ
    calc Γ * Rᵀ = (Rᵀ * R) * Γ * Rᵀ := by rw [hR', Matrix.one_mul]
      _ = Rᵀ * (R * Γ) * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = Rᵀ * (Γ * R) * Rᵀ := by rw [hΓ]
      _ = Rᵀ * Γ * (R * Rᵀ) := by simp only [Matrix.mul_assoc]
      _ = Rᵀ * Γ := by rw [hR, Matrix.mul_one]
  have h3 : ∀ k : ℕ, Commute Γ ((R ^ k)ᵀ) := fun k => by
    rw [Matrix.transpose_pow]
    exact h2.pow_right k
  exact (h1.pow_right (pos t)).mul_right (h3 (pos s))

/-! ### The parameters -/

variable {dIn dOut : Type*} {sees : T → T → Prop} [DecidableRel sees]
  {χ : Matrix T d ℝ → Matrix T d ℝ} {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)]
  [∀ ℓ, Fintype (dh ℓ)]

/-- The parameters of a network of attention blocks, as parameters of the network with the
position kernel `K` and the position bias `b`: the same matrices. -/
def Params.toPos (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (θ : Params (Arch.attention sees χ H dh) dIn dOut) :
    Params (Arch.attentionPos sees χ H dh K b) dIn dOut :=
  ⟨θ.E, θ.read, θ.write, θ.D⟩

/-- The parameters of a network with a position kernel and a position bias, as parameters of the
network of attention blocks: the same matrices. -/
def Params.ofPos {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
    (θ : Params (Arch.attentionPos sees χ H dh K b) dIn dOut) :
    Params (Arch.attention sees χ H dh) dIn dOut :=
  ⟨θ.E, θ.read, θ.write, θ.D⟩

omit [Fintype d] in
@[simp] theorem Params.toPos_E (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (θ : Params (Arch.attention sees χ H dh) dIn dOut) :
    (θ.toPos K b).E = θ.E := by
  unfold Params.toPos
  rfl

omit [Fintype d] in
@[simp] theorem Params.toPos_read (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (θ : Params (Arch.attention sees χ H dh) dIn dOut) (ℓ : Fin L) :
    (θ.toPos K b).read ℓ = θ.read ℓ := by
  unfold Params.toPos
  rfl

omit [Fintype d] in
@[simp] theorem Params.toPos_write (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (θ : Params (Arch.attention sees χ H dh) dIn dOut) (ℓ : Fin L) :
    (θ.toPos K b).write ℓ = θ.write ℓ := by
  unfold Params.toPos
  rfl

omit [Fintype d] in
@[simp] theorem Params.toPos_D (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (θ : Params (Arch.attention sees χ H dh) dIn dOut) :
    (θ.toPos K b).D = θ.D := by
  unfold Params.toPos
  rfl

section
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  (θ : Params (Arch.attentionPos sees χ H dh K b) dIn dOut)

omit [Fintype d] in
@[simp] theorem Params.ofPos_E : (Params.ofPos (K := K) (b := b) θ).E = θ.E := by
  unfold Params.ofPos
  rfl

omit [Fintype d] in
@[simp] theorem Params.ofPos_read (ℓ : Fin L) :
    (Params.ofPos (K := K) (b := b) θ).read ℓ = θ.read ℓ := by
  unfold Params.ofPos
  rfl

omit [Fintype d] in
@[simp] theorem Params.ofPos_write (ℓ : Fin L) :
    (Params.ofPos (K := K) (b := b) θ).write ℓ = θ.write ℓ := by
  unfold Params.ofPos
  rfl

omit [Fintype d] in
@[simp] theorem Params.ofPos_D : (Params.ofPos (K := K) (b := b) θ).D = θ.D := by
  unfold Params.ofPos
  rfl

omit [Fintype d] in
@[simp] theorem Params.toPos_ofPos : (Params.ofPos (K := K) (b := b) θ).toPos K b = θ := by
  cases θ
  rfl

end

omit [Fintype d] in
@[simp] theorem Params.ofPos_toPos (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (θ : Params (Arch.attention sees χ H dh) dIn dOut) :
    Params.ofPos (K := K) (b := b) (θ.toPos K b) = θ := by
  cases θ
  rfl

/-- The two parameter spaces are the same vector space. -/
def Params.posEquiv (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ) :
    Params (Arch.attention sees χ H dh) dIn dOut
      ≃ₗ[ℝ] Params (Arch.attentionPos sees χ H dh K b) dIn dOut where
  toFun := Params.toPos K b
  invFun := Params.ofPos (K := K) (b := b)
  left_inv θ := Params.ofPos_toPos K b θ
  right_inv θ := Params.toPos_ofPos θ
  map_add' θ η := Params.ext'
    (by simp only [Params.toPos_E, Params.add_E])
    (fun ℓ => by simp only [Params.toPos_read, Params.add_read])
    (fun ℓ => by simp only [Params.toPos_write, Params.add_write])
    (by simp only [Params.toPos_D, Params.add_D])
  map_smul' c θ := Params.ext'
    (by simp only [Params.toPos_E, Params.smul_E, RingHom.id_apply])
    (fun ℓ => by simp only [Params.toPos_read, Params.smul_read, RingHom.id_apply])
    (fun ℓ => by simp only [Params.toPos_write, Params.smul_write, RingHom.id_apply])
    (by simp only [Params.toPos_D, Params.smul_D, RingHom.id_apply])

end Skips
