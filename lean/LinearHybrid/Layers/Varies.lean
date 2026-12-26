import LinearHybrid.Layers.Delta
import LinearHybrid.Layers.Mamba2
import LinearHybrid.Layers.Mamba3Symmetries
import LinearHybrid.Layers.Modules
import LinearHybrid.Layers.Softmax

/-!
# What networks without skips need of a memory

The proof of Theorem 4 uses three more facts about the numbers `p_tj` that a memory computes
(`LinearHybrid/Layers/Core.lean`).

* `Core.Varies`: every channel depends on earlier tokens. Lemma 7, "The output gates": "At fixed `v`
  the number `p_j` takes many values, in softmax attention for `t ≥ 2`, and `z_j` and `ż_j` do not
  depend on the numbers of the memory. So `ψ_j = 0`."
* `Core.Causal`: the numbers of a token depend only on the rows up to this token.
* `Core.Sees`: the numbers of a token see all motions of its own row. Proof of Theorem 4, (G1):
  "Then `o_t = π u_t` with a number `π` that stands still. […] The columns of `W_V` of all heads
  span `ℝ^{d × 1}`, so `v̇_t ↦ ḟ_t` is injective, since normalizations have injective derivatives."
* `Gate.Spans`: the columns of the output gates span the space of the rows. Where this holds, (G1)
  can be seen at the gates.

They are proved here for the memories of all layers, and for an output normalization behind them.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

/-- The input with the row `x` at the token `t` and zeros elsewhere. -/
def oneRow {n : ℕ} {d : Type} (t : Fin n) (x : d → ℝ) : Matrix (Fin n) d ℝ :=
  Matrix.of fun s => if s = t then x else 0

/-- **Every channel depends on earlier tokens:** for some weights there are two inputs with the same
row at a token `t` such that the number `p_tj` is zero for one of them and not for the other. -/
def Core.Varies {T J : Type} [Fintype T] [Fintype J] (K : Core T J) (d : Type) [Fintype d] : Prop :=
  ∀ j, ∃ (θ : K.Wt d) (t : T) (v v' : Matrix T d ℝ), v t = v' t ∧ K.val θ v t j = 0
    ∧ K.val θ v' t j ≠ 0

/-- **The numbers of a token depend only on the rows up to this token.** -/
def Core.Causal {n : ℕ} {J : Type} [Fintype J] (K : Core (Fin n) J) : Prop :=
  ∀ (Z Z' : Matrix (Fin n) K.C ℝ) (e : K.E) (t : Fin n), (∀ s ≤ t, Z s = Z' s) →
    K.p Z e t = K.p Z' e t

/-- **The numbers of every token see all motions of its own row,** for some weights and some input:
only the motion `x = 0` of the row `v_t` leaves all numbers `p_tj` of the token `t` at rest. -/
def Core.Sees {n : ℕ} {J : Type} [Fintype J] (K : Core (Fin n) J) (d : Type) [Fintype d] : Prop :=
  ∀ t, ∃ (θ : K.Wt d) (v : Matrix (Fin n) d ℝ), ∀ x : d → ℝ,
    (∀ j, HasDerivAt (fun s : ℝ => K.val θ (v + s • oneRow t x) t j) 0 0) → x = 0

/-- **The columns of the gates span the space of the rows,** for some weights. -/
def Gate.Spans {J : Type} [Fintype J] (G : Gate J) (d : Type) [Fintype d] : Prop :=
  ∃ φ : G.Wt d, ∀ x : d → ℝ, x ᵥ* G.col φ = 0 → x = 0

variable {n c : ℕ} {d : Type} [Fintype d]

/-- A matrix `W_G` with at least `d` columns can span the space of the rows. -/
theorem Gate.full_spans {J : Type} [Fintype J] [DecidableEq J]
    (h : Fintype.card d ≤ Fintype.card J) : (Gate.full J).Spans d := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  -- the column `f k` is the unit row at `k`
  refine ⟨((Matrix.of fun k j => if f k = j then 1 else 0 : Matrix d J ℝ), 0), fun x hx => ?_⟩
  funext k
  have h1 : (x ᵥ* ((Matrix.of fun k j => if f k = j then 1 else 0 : Matrix d J ℝ)
      * (1 : Matrix J J ℝ))) (f k) = 0 := congrFun hx (f k)
  rw [Matrix.mul_one] at h1
  simpa [vecMul, dotProduct, f.injective.eq_iff] using h1

/-! ### Output normalizations -/

section Normed

variable {J B Γ : Type} [Fintype J] [DecidableEq B] [Fintype Γ] {grp : J → B} {ε : B → ℝ}
  {gi : J → Γ}

theorem Core.normed_varies {T : Type} [Fintype T] {K : Core T J} (hK : K.Varies d)
    (hε : ∀ b, 0 < ε b) : (K.normed grp ε gi).Varies d := by
  intro j
  obtain ⟨θ, t, v, v', h1, h2, h3⟩ := hK j
  -- all gains are `1`
  refine ⟨((θ.1, (θ.2, fun _ => 1)) : (K.normed grp ε gi).Wt d), t, v, v', h1, ?_, ?_⟩
  · show 1 * ((Real.sqrt _)⁻¹ * K.val θ v t j) = 0
    rw [h2, mul_zero, mul_zero]
  · show 1 * ((Real.sqrt _)⁻¹ * K.val θ v' t j) ≠ 0
    rw [one_mul]
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (rmsGroups_pos grp hε (K.val θ v' t) j)).ne') h3

theorem Core.normed_causal {K : Core (Fin n) J} (hK : K.Causal) : (K.normed grp ε gi).Causal := by
  intro Z Z' e t h
  funext j
  show e.2 (gi j) * rmsGroups grp ε (K.p Z e.1 t) j = e.2 (gi j) * rmsGroups grp ε (K.p Z' e.1 t) j
  rw [hK Z Z' e.1 t h]

omit [Fintype Γ] in
/-- **The derivative of a normalization is injective:** if a normalized row does not move, the
row does not move. -/
private theorem eq_zero_of_rms_still (hε : ∀ b, 0 < ε b) {o : ℝ → J → ℝ} {o' : J → ℝ}
    (ho : ∀ j, HasDerivAt (fun s => o s j) (o' j) 0)
    (h : ∀ j, HasDerivAt (fun s => rmsGroups grp ε (o s) j) 0 0) (j : J) : o' j = 0 := by
  have hn := rmsGroups_pos grp hε (o 0) j
  have hm : 0 < ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩)
  have hs := inv_ne_zero (Real.sqrt_pos.2 hn).ne'
  -- the equation without the root, for every entry of the group
  have h1 : ∀ l, grp l = grp j → o' l = ((∑ l with grp l = grp j, o 0 l ^ 2) /
          ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j))⁻¹
        * ((∑ l with grp l = grp j, o 0 l * o' l) /
          ((Finset.univ.filter fun l => grp l = grp j).card : ℝ)) * o 0 l := by
    intro l hl
    have h2 := (hasDerivAt_rmsGroups grp hε ho l).unique (h l)
    simp only [hl] at h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hs)
  -- the sum over the group
  have h3 : ∑ l with grp l = grp j, o 0 l * o' l = ((∑ l with grp l = grp j, o 0 l ^ 2) /
          ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j))⁻¹
        * ((∑ l with grp l = grp j, o 0 l * o' l) /
          ((Finset.univ.filter fun l => grp l = grp j).card : ℝ))
        * ∑ l with grp l = grp j, o 0 l ^ 2 := by
    conv_lhs => rw [Finset.sum_congr rfl fun l hl => by rw [h1 l (Finset.mem_filter.1 hl).2]]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1 j rfl]
  generalize ∑ l with grp l = grp j, o 0 l * o' l = A at *
  generalize ∑ l with grp l = grp j, o 0 l ^ 2 = S at *
  generalize ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) = m at *
  have h4 : A = 0 := by
    have h5 : S + m * ε (grp j) = m * (S / m + ε (grp j)) := by field_simp
    have h6 : S + m * ε (grp j) ≠ 0 := by
      rw [h5]
      exact (mul_pos hm hn).ne'
    have h7 : (S / m + ε (grp j)) * m * A = A * S := by
      have hn' := hn.ne'
      have hm' := hm.ne'
      calc (S / m + ε (grp j)) * m * A
          = (S / m + ε (grp j)) * m * ((S / m + ε (grp j))⁻¹ * (A / m) * S) := by rw [← h3]
        _ = ((S / m + ε (grp j)) * (S / m + ε (grp j))⁻¹) * (m * (A / m)) * S := by ring
        _ = A * S := by rw [mul_inv_cancel₀ hn', mul_div_cancel₀ _ hm', one_mul]
    have h8 : (m * ε (grp j)) * A = 0 := by linear_combination h7 + A * h5
    exact (mul_eq_zero.1 h8).resolve_left (mul_pos hm (hε _)).ne'
  rw [h4, zero_div, mul_zero, zero_mul]

/-- A normalization has an injective derivative, and the gains are not zero. -/
theorem Core.normed_sees {K : Core (Fin n) J} (hKa : K.Analytic) (hK : K.Sees d)
    (hε : ∀ b, 0 < ε b) : (K.normed grp ε gi).Sees d := by
  intro t
  obtain ⟨θ, v, h⟩ := hK t
  refine ⟨((θ.1, (θ.2, fun _ => 1)) : (K.normed grp ε gi).Wt d), v, fun x hx => h x ?_⟩
  -- the numbers of the core move along a line of inputs
  have h1 : ∀ j, DifferentiableAt ℝ (fun s : ℝ => K.val θ (v + s • oneRow t x) t j) 0 := by
    have h2 : AnalyticAt ℝ (fun s : ℝ => K.val θ (v + s • oneRow t x)) 0 :=
      (hKa.val (θ, v + (0 : ℝ) • oneRow t x) (Set.mem_univ _)).comp_of_eq
        (f := fun s : ℝ => (θ, v + s • oneRow t x))
        (analyticAt_const.prod (analyticAt_const.fun_add (analyticAt_id.smul analyticAt_const))) rfl
    exact fun j => (analyticAt_entry h2 t j).differentiableAt
  have h3 := eq_zero_of_rms_still (grp := grp) hε (fun j => (h1 j).hasDerivAt) fun j =>
    (hx j).congr_of_eventuallyEq (.of_forall fun s => (one_mul _).symm)
  exact fun j => (h1 j).hasDerivAt.congr_deriv (h3 j)

end Normed

/-! ### Gated DeltaNet and Kimi Delta Attention, and Mamba-2 -/

section Convolutions

variable {G H K V : Type} [Fintype G] [Fintype H] [Fintype K] [Fintype V] [DecidableEq G]
  [DecidableEq H] [DecidableEq K] [DecidableEq V] {grp : H → G} {εq εk : G → ℝ} {F : Forget H K}

section Helpers

/-! Facts about memories, convolutions and `SiLU`, and special weights. -/

omit [DecidableEq K] [Fintype V] [DecidableEq V] in
/-- The memory after `m` tokens depends only on the transitions and writes of these tokens. -/
private theorem memory_congr {A A' : Fin n → Matrix K K ℝ} {B B' : Fin n → Matrix K V ℝ} {m : ℕ}
    (hA : ∀ s : Fin n, (s : ℕ) < m → A s = A' s) (hB : ∀ s : Fin n, (s : ℕ) < m → B s = B' s) :
    memory A B m = memory A' B' m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 := ih (fun s hs => hA s (hs.trans m.lt_succ_self))
      fun s hs => hB s (hs.trans m.lt_succ_self)
    rw [memory, memory]
    split_ifs with hm
    · rw [h1, hA ⟨m, hm⟩ m.lt_succ_self, hB ⟨m, hm⟩ m.lt_succ_self]
    · exact h1

omit [DecidableEq K] [Fintype V] [DecidableEq V] in
/-- The output of a token depends only on the numbers of the tokens up to this one. -/
private theorem readout_congr {A A' : Fin n → Matrix K K ℝ} {β β' : Fin n → ℝ}
    {q q' k k' : Fin n → K → ℝ} {u u' : Fin n → V → ℝ} {t : Fin n} (hA : ∀ s ≤ t, A s = A' s)
    (hβ : ∀ s ≤ t, β s = β' s) (hq : q t = q' t) (hk : ∀ s ≤ t, k s = k' s)
    (hu : ∀ s ≤ t, u s = u' s) : readout A β q k u t = readout A' β' q' k' u' t := by
  have h1 : ∀ s : Fin n, (s : ℕ) < t + 1 → s ≤ t := fun s hs => Fin.le_def.2 (Nat.le_of_lt_succ hs)
  rw [readout, readout, hq, memory_congr (fun s hs => hA s (h1 s hs)) fun s hs => ?_]
  rw [writes, writes, hβ s (h1 s hs), hk s (h1 s hs), hu s (h1 s hs)]

/-- A convolution at a token depends only on the rows up to this token. -/
private theorem conv_congr {C : Type} (κ : Matrix (Fin c) C ℝ) {z z' : Matrix (Fin n) C ℝ}
    {t : Fin n} (h : ∀ s ≤ t, z s = z' s) (j : C) : conv κ z t j = conv κ z' t j := by
  simp only [conv, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h _ (Fin.le_def.2 (Nat.sub_le _ _))]

/-- The taps `1, 0, …, 0` for every channel. -/
private def firstTap (c : ℕ) (C : Type) : Matrix (Fin c) C ℝ :=
  Matrix.of fun i _ => if (i : ℕ) = 0 then 1 else 0

/-- With the taps `1, 0, …, 0` the convolution does nothing. -/
private theorem conv_firstTap {C : Type} (hc : 0 < c) (z : Matrix (Fin n) C ℝ) :
    conv (firstTap c C) z = z := by
  refine Matrix.ext fun t j => ?_
  simp only [conv, firstTap, Matrix.of_apply]
  rw [Finset.sum_eq_single ⟨0, hc⟩]
  · simp
  · intro i _ hi
    have h1 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [h1]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [DecidableEq K] [Fintype V] [DecidableEq V] in
/-- If only the token before `t` writes a value, the output at `t` is `β_{t-1} (q_t A_t k_{t-1}ᵀ)`
times this value. -/
private theorem readout_pair (A : Fin n → Matrix K K ℝ) (β : Fin n → ℝ) (q k : Fin n → K → ℝ)
    (u : Fin n → V → ℝ) {s t : Fin n} (hst : (s : ℕ) + 1 = t) (hu : ∀ r, r ≠ s → u r = 0)
    (j : V) : readout A β q k u t j = β s * (q t ⬝ᵥ A t *ᵥ k s) * u s j := by
  have hw : ∀ r, r ≠ s → writes β k u r = 0 := fun r hr => by
    rw [writes, hu r hr, vecMulVec_zero, smul_zero]
  have hts : t ≠ s := fun h => by rw [h] at hst; omega
  rw [readout, memory_succ, hw t hts, add_zero, ← hst,
    memory_succ_of_first _ _ s fun r hr => hw r hr.ne, writes, Matrix.mul_smul, mul_vecMulVec,
    vecMul_smul, vecMul_vecMulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_assoc]

/-- `SiLU(0) = 0`. -/
private theorem silu_zero' : Skips.silu 0 = 0 := by rw [silu_eq, zero_mul]

/-- The derivative of `SiLU` is positive at the numbers `z ≥ 0`. -/
private theorem siluDot_pos {z : ℝ} (hz : 0 ≤ z) :
    0 < Real.sigmoid z + z * (Real.sigmoid z * (1 - Real.sigmoid z)) :=
  add_pos_of_pos_of_nonneg (Real.sigmoid_pos z) (mul_nonneg hz (mul_nonneg (Real.sigmoid_pos z).le
    (sub_nonneg.2 (Real.sigmoid_lt_one z).le)))

/-- The derivative of `SiLU` vanishes at a negative number. -/
private theorem exists_siluDot_eq_zero :
    ∃ z < 0, Real.sigmoid z + z * (Real.sigmoid z * (1 - Real.sigmoid z)) = 0 := by
  have hcont : Continuous fun z : ℝ =>
      Real.sigmoid z + z * (Real.sigmoid z * (1 - Real.sigmoid z)) :=
    continuous_iff_continuousAt.2 fun z => by
      have h1 : ContinuousAt Real.sigmoid z := (Real.hasDerivAt_sigmoid z).continuousAt
      exact h1.add (continuousAt_id.mul (h1.mul (continuousAt_const.sub h1)))
  -- it is negative at `-2`
  have h2 : Real.sigmoid (-2) + -2 * (Real.sigmoid (-2) * (1 - Real.sigmoid (-2))) ≤ 0 := by
    have h3 : Real.sigmoid (-2) ≤ 1 / 2 := by
      rw [Real.sigmoid_def, neg_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (2 : ℝ)])
    nlinarith [Real.sigmoid_pos (-2)]
  obtain ⟨z, hz, h0⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 0) hcont.continuousOn
    ⟨h2, (siluDot_pos le_rfl).le⟩
  refine ⟨z, lt_of_le_of_ne hz.2 fun h => ?_, h0⟩
  subst h
  exact (siluDot_pos le_rfl).ne' h0

variable {A : Type}

/-- **Special columns:** the column of the channel `ch` is `r_ch` times the unit row at `co ch`, and
the other columns are `0`. -/
private noncomputable def chanWts [DecidableEq d] (A : Type) (co : Chan G H K V → d)
    (r : Chan G H K V → ℝ) : Matrix d (Chan G H K V ⊕ A) ℝ :=
  Matrix.of fun k a => match a with
    | .inl ch => if k = co ch then r ch else 0
    | .inr _ => 0

omit [Fintype G] [Fintype H] [Fintype K] [Fintype V] [DecidableEq G] [DecidableEq H] [DecidableEq K]
  [DecidableEq V] in
/-- The products with the special columns of the channels. -/
private theorem mul_chanWts_inl [DecidableEq d] (co : Chan G H K V → d) (r : Chan G H K V → ℝ)
    (v : Matrix (Fin n) d ℝ) (s : Fin n) (ch : Chan G H K V) :
    (v * chanWts A co r) s (.inl ch) = v s (co ch) * r ch := by
  show ∑ k, v s k * (if k = co ch then r ch else 0) = _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype G] [Fintype H] [Fintype K] [Fintype V] [DecidableEq G] [DecidableEq H] [DecidableEq K]
  [DecidableEq V] in
/-- The products with the other columns are zero. -/
private theorem mul_chanWts_inr [DecidableEq d] (co : Chan G H K V → d) (r : Chan G H K V → ℝ)
    (v : Matrix (Fin n) d ℝ) (s : Fin n) (a : A) : (v * chanWts A co r) s (.inr a) = 0 := by
  show ∑ k, v s k * (0 : ℝ) = 0
  simp only [mul_zero, Finset.sum_const_zero]

/-- **The arguments of the functions of the head `h`** at one token, for the special columns `co`,
`r` and the row `x` of the token. -/
private def slotArg (grp : H → G) (co : Chan G H K V → d) (r : Chan G H K V → ℝ) (h : H)
    (x : d → ℝ) : OneHead.Slot K V → ℝ
  | .q l => x (co (.q (grp h) l)) * r (.q (grp h) l)
  | .k l => x (co (.k (grp h) l)) * r (.k (grp h) l)
  | .v j => x (co (.v h j)) * r (.v h j)
  | .b => 0

omit [DecidableEq G] [DecidableEq H] in
/-- The core of the delta rule at special weights, head by head. -/
private theorem deltaCore_special [DecidableEq d] (hc : 0 < c) (co : Chan G H K V → d)
    (r : Chan G H K V → ℝ) (v : Matrix (Fin n) d ℝ) (t : Fin n) (hj : H × V) :
    (deltaCore n c V grp εq εk F).val (chanWts (H ⊕ F.C) co r, (firstTap c _, 0)) v t hj
      = OneHead.headOut (εq (grp hj.1)) (εk (grp hj.1)) (fun _ => F.α 0 0 hj.1)
        (fun s => slotArg grp co r hj.1 (v s)) t hj.2 := by
  have h1 : (deltaCore n c V grp εq εk F).val (chanWts (H ⊕ F.C) co r, (firstTap c _, 0)) v t hj
      = OneHead.headOut (εq (grp hj.1)) (εk (grp hj.1))
        (fun s => F.α (fun i => (v * chanWts (H ⊕ F.C) co r) s (.inr (.inr i))) 0 hj.1)
        (fun s i => match i with
          | .q l => conv (firstTap c _) (Matrix.of fun s ch =>
              (v * chanWts (H ⊕ F.C) co r) s (.inl ch)) s (.q (grp hj.1) l)
          | .k l => conv (firstTap c _) (Matrix.of fun s ch =>
              (v * chanWts (H ⊕ F.C) co r) s (.inl ch)) s (.k (grp hj.1) l)
          | .v j => conv (firstTap c _) (Matrix.of fun s ch =>
              (v * chanWts (H ⊕ F.C) co r) s (.inl ch)) s (.v hj.1 j)
          | .b => (v * chanWts (H ⊕ F.C) co r) s (.inr (.inl hj.1))) t hj.2 := rfl
  rw [h1]
  congr 1
  · funext s
    simp only [mul_chanWts_inr]
    rfl
  · funext s i
    cases i <;> simp only [conv_firstTap hc, Matrix.of_apply, mul_chanWts_inl, mul_chanWts_inr,
      slotArg]

omit [DecidableEq G] [DecidableEq H] in
/-- The core of Mamba-2 at special weights, with biases `0`, `a = 0` and `δ = 1`, head by head. -/
private theorem mamba2Core_special [DecidableEq d] (hc : 0 < c) (co : Chan G H K V → d)
    (r : Chan G H K V → ℝ) (v : Matrix (Fin n) d ℝ) (t : Fin n) (hj : H × V) :
    (mamba2Core n c K V grp).val (chanWts H co r, (firstTap c _, 0, 0, 0, fun _ => 1)) v t hj
      = Mamba2Head.headOut 0 1 (fun s => slotArg grp co r hj.1 (v s)) t hj.2 := by
  have h1 : (mamba2Core n c K V grp).val
      (chanWts H co r, (firstTap c _, 0, 0, 0, fun _ => 1)) v t hj
      = Mamba2Head.headOut 0 1
        (fun s i => match i with
          | .q l => conv (firstTap c _) (Matrix.of fun s ch =>
              (v * chanWts H co r) s (.inl ch)) s (.q (grp hj.1) l) + 0
          | .k l => conv (firstTap c _) (Matrix.of fun s ch =>
              (v * chanWts H co r) s (.inl ch)) s (.k (grp hj.1) l) + 0
          | .v j => conv (firstTap c _) (Matrix.of fun s ch =>
              (v * chanWts H co r) s (.inl ch)) s (.v hj.1 j) + 0
          | .b => (v * chanWts H co r) s (.inr hj.1) + 0) t hj.2 := rfl
  rw [h1]
  congr 1
  funext s i
  cases i <;> simp only [conv_firstTap hc, Matrix.of_apply, mul_chanWts_inl, mul_chanWts_inr,
    slotArg, add_zero]

/-- The coordinates for `Core.Varies`: `i₁` for the queries and `i₂` for the keys and values. -/
private def qkCoord (i₁ i₂ : d) : Chan G H K V → d
  | .q _ _ => i₁
  | .k _ _ => i₂
  | .v _ _ => i₂

/-- The input with the unit row at `i₁` at the token `t₁`, the unit row at `i₂` times `b` at the
token `t₀`, and zeros elsewhere. -/
private noncomputable def twoRows [DecidableEq d] (t₀ t₁ : Fin n) (i₁ i₂ : d) (b : ℝ) :
    Matrix (Fin n) d ℝ :=
  Matrix.of fun s k => if s = t₁ then (if k = i₁ then 1 else 0)
    else if s = t₀ then (if k = i₂ then b else 0) else 0

omit [Fintype d] in
/-- The entries of `twoRows` at `i₂` are zero, but for the token `t₀`. -/
private theorem twoRows_ne [DecidableEq d] {t₀ t₁ : Fin n} {i₁ i₂ : d} (hi : i₁ ≠ i₂) (b : ℝ)
    {s : Fin n} (hs : s ≠ t₀) : twoRows t₀ t₁ i₁ i₂ b s i₂ = 0 := by
  simp only [twoRows, Matrix.of_apply, ite_eq_right hs, ite_eq_right hi.symm, ite_self]

omit [Fintype d] in
/-- The entry of `twoRows` at the token `t₀` and at `i₂` is `b`. -/
private theorem twoRows_first [DecidableEq d] {t₀ t₁ : Fin n} (ht : t₀ ≠ t₁) (i₁ i₂ : d) (b : ℝ) :
    twoRows t₀ t₁ i₁ i₂ b t₀ i₂ = b := by
  simp only [twoRows, Matrix.of_apply, ite_eq_right ht, ite_true]

omit [Fintype d] in
/-- The entry of `twoRows` at the token `t₁` and at `i₁` is `1`. -/
private theorem twoRows_second [DecidableEq d] (t₀ t₁ : Fin n) (i₁ i₂ : d) (b : ℝ) :
    twoRows t₀ t₁ i₁ i₂ b t₁ i₁ = 1 := by
  simp only [twoRows, Matrix.of_apply, ite_true]

omit [DecidableEq H] [DecidableEq V] in
/-- There is a map onto the coordinates of the rows, if there are enough output channels. -/
private theorem exists_onto (i₀ : d) (hV : Fintype.card d ≤ Fintype.card H * Fintype.card V) :
    ∃ ι : H × V → d, Function.Surjective ι := by
  rw [← Fintype.card_prod] at hV
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hV
  have : Nonempty d := ⟨i₀⟩
  exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩

/-- The coordinates for `Core.Sees`: `i₀` for the queries and keys, and `ι` for the values. -/
private def ontoCoord (i₀ : d) (ι : H × V → d) : Chan G H K V → d
  | .q _ _ => i₀
  | .k _ _ => i₀
  | .v h j => ι (h, j)

omit [Fintype d] in
/-- The entries of an input that moves in the row of the token `t`. -/
private theorem line_apply (t : Fin n) (y x : d → ℝ) (s : ℝ) (r : Fin n) (i : d) :
    (oneRow t y + s • oneRow t x) r i = if r = t then y i + s * x i else 0 := by
  show (if r = t then y else 0) i + s * (if r = t then x else 0) i = _
  split_ifs
  · rfl
  · simp

end Helpers

omit [DecidableEq G] [DecidableEq H] in
theorem deltaCore_varies [Nonempty K] (hd : 2 ≤ Fintype.card d) (hc : 0 < c) (hn : 2 ≤ n)
    (hq : ∀ g, 0 < εq g) (hk : ∀ g, 0 < εk g) (hF : ∀ z e h l, 0 < F.α z e h l) :
    (deltaCore n c V grp εq εk F).Varies d := by
  classical
  rintro ⟨h, j⟩
  obtain ⟨i₁, i₂, hi⟩ := Fintype.exists_pair_of_one_lt_card (Nat.lt_of_succ_le hd)
  let t₀ : Fin n := ⟨0, by omega⟩
  let t₁ : Fin n := ⟨1, hn⟩
  have ht : t₀ ≠ t₁ := fun h => zero_ne_one (Fin.ext_iff.1 h)
  -- the output is a multiple of the value of the token `t₀`
  have key : ∀ b, ∃ m : ℝ, (0 < b → 0 < m) ∧ (deltaCore n c V grp εq εk F).val
      (chanWts (H ⊕ F.C) (qkCoord i₁ i₂) fun _ => 1, (firstTap c _, 0))
      (twoRows t₀ t₁ i₁ i₂ b) t₁ (h, j) = m * Skips.silu b := by
    intro b
    rw [deltaCore_special hc]
    let z : Fin n → OneHead.Slot K V → ℝ := fun s =>
      slotArg grp (qkCoord i₁ i₂) (fun _ => 1) h (twoRows t₀ t₁ i₁ i₂ b s)
    have hq1 : ∀ l, z t₁ (.q l) = 1 := fun l =>
      (mul_one _).trans (twoRows_second t₀ t₁ i₁ i₂ b)
    have hk1 : ∀ l, z t₁ (.k l) = 0 := fun l => (mul_one _).trans (twoRows_ne hi b ht.symm)
    have hk0 : ∀ l, z t₀ (.k l) = b := fun l => (mul_one _).trans (twoRows_first ht i₁ i₂ b)
    have hv : ∀ s, s ≠ t₀ → ∀ j, z s (.v j) = 0 := fun s hs j =>
      (mul_one _).trans (twoRows_ne hi b hs)
    have hv0 : z t₀ (.v j) = b := (mul_one _).trans (twoRows_first ht i₁ i₂ b)
    let q : Fin n → K → ℝ := fun s => unitRow (εq (grp h)) fun l => Skips.silu (z s (.q l))
    let k : Fin n → K → ℝ := fun s => unitRow (εk (grp h)) fun l => Skips.silu (z s (.k l))
    let β : Fin n → ℝ := fun s => Real.sigmoid (z s .b)
    have h1 := readout_pair (fun s => deltaRule (β s) (k s) * diagonal (F.α 0 0 h)) β q k
      (fun s j => Skips.silu (z s (.v j))) (s := t₀) (t := t₁) rfl
      (fun r hr => funext fun j => (congrArg _ (hv r hr j)).trans silu_zero') j
    refine ⟨β t₀ * (q t₁ ⬝ᵥ (deltaRule (β t₁) (k t₁) * diagonal (F.α 0 0 h)) *ᵥ k t₀),
      fun hb => ?_, h1.trans (by rw [hv0])⟩
    -- the key of the token `t₁` is zero
    have h2 : k t₁ = 0 := by
      funext l
      show (Real.sqrt _)⁻¹ * Skips.silu (z t₁ (.k l)) = 0
      rw [hk1, silu_zero', mul_zero]
    have h3 : deltaRule (β t₁) (k t₁) = 1 := by
      rw [h2, deltaRule, vecMulVec_zero, smul_zero, sub_zero]
    rw [h3, Matrix.one_mul]
    refine mul_pos (Real.sigmoid_pos _) (Finset.sum_pos (fun l _ => ?_) Finset.univ_nonempty)
    obtain ⟨m, hm, h4⟩ := OneHead.unitRow_apply (hq (grp h)) fun l => Skips.silu (z t₁ (.q l))
    obtain ⟨m', hm', h5⟩ := OneHead.unitRow_apply (hk (grp h)) fun l => Skips.silu (z t₀ (.k l))
    rw [mulVec_diagonal]
    show 0 < unitRow _ _ l * (_ * unitRow _ _ l)
    rw [h4, h5, hq1, hk0]
    exact mul_pos (mul_pos hm (OneHead.silu_pos one_pos))
      (mul_pos (hF _ _ _ _) (mul_pos hm' (OneHead.silu_pos hb)))
  obtain ⟨m, -, h0⟩ := key 0
  obtain ⟨m', hm', h1⟩ := key 1
  refine ⟨_, t₁, twoRows t₀ t₁ i₁ i₂ 0, twoRows t₀ t₁ i₁ i₂ 1, ?_, h0.trans ?_, ?_⟩
  · funext k
    simp only [twoRows, Matrix.of_apply, ite_true]
  · rw [silu_zero', mul_zero]
  · rw [h1]
    exact (mul_pos (hm' one_pos) (OneHead.silu_pos one_pos)).ne'

/-- **The arguments of the functions of the head `h`** at the token `s`, for the arguments `z` of
the channels, after the convolutions, and the arguments `b` of the other function. -/
private def headArg (grp : H → G) (h : H) (z : Matrix (Fin n) (Chan G H K V) ℝ) (b : Fin n → ℝ)
    (s : Fin n) : OneHead.Slot K V → ℝ
  | .q l => z s (.q (grp h) l)
  | .k l => z s (.k (grp h) l)
  | .v j => z s (.v h j)
  | .b => b s

omit [Fintype V] [DecidableEq V] in
/-- The output of a head of the delta rule depends only on the tokens up to this one. -/
private theorem deltaHead_congr {ε ε' : ℝ} {α α' : Fin n → K → ℝ}
    {z z' : Fin n → OneHead.Slot K V → ℝ} {t : Fin n} (hα : ∀ s ≤ t, α s = α' s)
    (hz : ∀ s ≤ t, z s = z' s) (j : V) :
    OneHead.headOut ε ε' α z t j = OneHead.headOut ε ε' α' z' t j := by
  unfold OneHead.headOut
  refine congrFun (readout_congr (fun s hs => ?_) (fun s hs => ?_) ?_ (fun s hs => ?_)
    fun s hs => ?_) j
  · dsimp only
    rw [hα s hs, hz s hs]
  · rw [hz s hs]
  · rw [hz t le_rfl]
  · rw [hz s hs]
  · rw [hz s hs]

omit [Fintype V] [DecidableEq V] in
/-- The output of a head of Mamba-2 depends only on the tokens up to this one. -/
private theorem mamba2Head_congr {a δ : ℝ} {z z' : Fin n → OneHead.Slot K V → ℝ} {t : Fin n}
    (hz : ∀ s ≤ t, z s = z' s) (j : V) :
    Mamba2Head.headOut a δ z t j = Mamba2Head.headOut a δ z' t j := by
  unfold Mamba2Head.headOut
  refine congrArg₂ (· + ·) (congrFun (readout_congr (fun s hs => ?_) (fun s hs => ?_) ?_
    (fun s hs => ?_) fun s hs => ?_) j) ?_
  · dsimp only
    rw [hz s hs]
  · rw [hz s hs]
  · rw [hz t le_rfl]
  · rw [hz s hs]
  · rw [hz s hs]
  · dsimp only
    rw [hz t le_rfl]

omit [Fintype G] [Fintype H] [Fintype K] [Fintype V] [DecidableEq G] [DecidableEq H] [DecidableEq K]
  [DecidableEq V] in
/-- The arguments of a head agree where those of the channels and of the other function agree. -/
private theorem headArg_congr {h : H} {z z' : Matrix (Fin n) (Chan G H K V) ℝ} {b b' : Fin n → ℝ}
    {s : Fin n} (hz : ∀ ch, z s ch = z' s ch) (hb : b s = b' s) :
    headArg grp h z b s = headArg grp h z' b' s := by
  funext i
  cases i with
  | q l => exact hz _
  | k l => exact hz _
  | v j => exact hz _
  | b => exact hb

omit [DecidableEq G] [DecidableEq H] in
theorem deltaCore_causal : (deltaCore n c V grp εq εk F).Causal := by
  intro Z Z' e t h
  funext hj
  -- the core, head by head
  have e1 : ∀ Z, (deltaCore n c V grp εq εk F).p Z e t hj
      = OneHead.headOut (εq (grp hj.1)) (εk (grp hj.1))
        (fun s => F.α (fun i => Z s (.inr (.inr i))) e.2 hj.1)
        (headArg grp hj.1 (conv e.1 (Matrix.of fun s ch => Z s (.inl ch)))
          fun s => Z s (.inr (.inl hj.1))) t hj.2 := fun Z => rfl
  rw [e1, e1]
  refine deltaHead_congr (fun s hs => ?_) (fun s hs => headArg_congr (fun ch => ?_) ?_) hj.2
  · rw [h s hs]
  · exact conv_congr _ (fun r hr => funext fun ch => congrFun (h r (hr.trans hs)) (.inl ch)) ch
  · rw [h s hs]

omit [DecidableEq G] [DecidableEq H] in
/-- The queries and keys stand still where the derivative of `SiLU` vanishes. -/
theorem deltaCore_sees [Nonempty K] (hc : 0 < c) (hq : ∀ g, 0 < εq g) (hk : ∀ g, 0 < εk g)
    (hV : Fintype.card d ≤ Fintype.card H * Fintype.card V) :
    (deltaCore n c V grp εq εk F).Sees d := by
  classical
  intro t
  rcases isEmpty_or_nonempty d with hd | ⟨⟨i₀⟩⟩
  · exact ⟨0, 0, fun x _ => Subsingleton.elim _ _⟩
  obtain ⟨ι, hι⟩ := exists_onto i₀ hV
  obtain ⟨z₀, hz₀, hdot⟩ := exists_siluDot_eq_zero
  let y : d → ℝ := fun i => if i = i₀ then z₀ else 0
  let r : Chan G H K V → ℝ := fun
    | .v _ _ => -1
    | _ => 1
  refine ⟨(chanWts (H ⊕ F.C) (ontoCoord i₀ ι) r, (firstTap c _, 0)), oneRow t y, fun x hx => ?_⟩
  funext i
  obtain ⟨⟨h, j⟩, rfl⟩ := hι i
  have h1 := hx (h, j)
  simp only [deltaCore_special hc] at h1
  -- the arguments along the line, and their motions
  let z : ℝ → Fin n → OneHead.Slot K V → ℝ := fun s q =>
    slotArg grp (ontoCoord i₀ ι) r h ((oneRow t y + s • oneRow t x) q)
  have hlin : ∀ a b ρ : ℝ, HasDerivAt (fun s : ℝ => (a + s * b) * ρ) (b * ρ) 0 := fun a b ρ => by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).mul_const ρ
  let z' : Fin n → OneHead.Slot K V → ℝ := fun q =>
    slotArg grp (ontoCoord i₀ ι) r h (oneRow t x q)
  have hline : ∀ q ch, HasDerivAt (fun s : ℝ => (oneRow t y + s • oneRow t x) q
      (ontoCoord i₀ ι ch) * r ch) (oneRow t x q (ontoCoord i₀ ι ch) * r ch) 0 := fun q ch =>
    hlin (oneRow t y q (ontoCoord i₀ ι ch)) (oneRow t x q (ontoCoord i₀ ι ch)) (r ch)
  have hz : ∀ q a, HasDerivAt (fun s => z s q a) (z' q a) 0 := by
    intro q a
    cases a with
    | q l => exact hline q _
    | k l => exact hline q _
    | v j => exact hline q _
    | b => exact hasDerivAt_const _ _
  have hzero : ∀ (w : d → ℝ) (q : Fin n), q ≠ t → oneRow t w q = 0 := fun w q hq =>
    ite_eq_right hq
  -- only the token `t` writes, to first order
  have h2 := (OneHead.hasDerivAt_headOut_first (hq (grp h)) (hk (grp h))
    (α := fun _ _ => F.α 0 0 h) (fun _ _ => differentiableAt_const _) hz t
    (fun q hqt => .inr fun j => by
      have e1 : z 0 q (.v j) = 0 := by
        show (oneRow t y + (0 : ℝ) • oneRow t x) q _ * _ = 0
        rw [line_apply, ite_eq_right hqt.ne, zero_mul]
      have e2 : z' q (.v j) = 0 := by
        show oneRow t x q _ * _ = 0
        rw [hzero x q hqt.ne, Pi.zero_apply, zero_mul]
      exact ⟨e1, e2⟩) j).2 0 h1
  -- the product of the query and the key is a function of one number, which stands still
  let P : ℝ → ℝ := fun a => Real.sigmoid 0 * ((unitRow (εq (grp h)) fun _ : K => a)
    ⬝ᵥ unitRow (εk (grp h)) fun _ : K => a)
  have hP : DifferentiableAt ℝ P (Skips.silu z₀) := by
    refine AnalyticAt.differentiableAt (analyticAt_const.fun_mul
      (Finset.analyticAt_fun_sum _ fun l _ => AnalyticAt.fun_mul ?_ ?_))
    · exact OneHead.analyticAt_unitRow (hq _) (fun _ => analyticAt_id) l
    · exact OneHead.analyticAt_unitRow (hk _) (fun _ => analyticAt_id) l
  have hP0 : P (Skips.silu z₀) ≠ 0 := by
    have h3 : Skips.silu z₀ ≠ 0 := by
      rw [silu_eq]
      exact mul_ne_zero hz₀.ne (Real.sigmoid_pos _).ne'
    obtain ⟨m, hm, h4⟩ := OneHead.unitRow_apply (hq (grp h)) fun _ : K => Skips.silu z₀
    obtain ⟨m', hm', h5⟩ := OneHead.unitRow_apply (hk (grp h)) fun _ : K => Skips.silu z₀
    refine (mul_pos (Real.sigmoid_pos _) (Finset.sum_pos (fun l _ => ?_)
      Finset.univ_nonempty)).ne'
    rw [h4, h5]
    have h6 : 0 < Skips.silu z₀ * Skips.silu z₀ := mul_self_pos.2 h3
    calc 0 < m * m' * (Skips.silu z₀ * Skips.silu z₀) := mul_pos (mul_pos hm hm') h6
      _ = _ := by ring
  have hQ : HasDerivAt (fun s : ℝ => P (Skips.silu (z₀ + s * x i₀))) 0 0 := by
    have h3 : HasDerivAt (fun s : ℝ => z₀ + s * x i₀) (x i₀) 0 := by
      simpa using hlin z₀ (x i₀) 1
    have h4 : HasDerivAt (fun s : ℝ => Skips.silu (z₀ + s * x i₀)) 0 0 := by
      have h5 := (hasDerivAt_silu z₀).comp_of_eq (0 : ℝ) h3 (by rw [zero_mul, add_zero])
      exact h5.congr_deriv (by rw [hdot, zero_mul])
    have h5 := hP.hasDerivAt.comp_of_eq (0 : ℝ) h4 (by rw [zero_mul, add_zero])
    exact h5.congr_deriv (mul_zero _)
  -- the value moves by a nonzero multiple of the entry of `x`
  let a : ℝ := y (ι (h, j)) * -1
  have ha : 0 ≤ a := by
    show 0 ≤ (if ι (h, j) = i₀ then z₀ else 0) * -1
    split_ifs
    · linarith
    · simp
  have hU : HasDerivAt (fun s : ℝ => Skips.silu ((y (ι (h, j)) + s * x (ι (h, j))) * -1))
      ((Real.sigmoid a + a * (Real.sigmoid a * (1 - Real.sigmoid a))) * (x (ι (h, j)) * -1)) 0 :=
    (hasDerivAt_silu a).comp_of_eq (0 : ℝ) (hlin (y (ι (h, j))) (x (ι (h, j))) (-1))
      (by rw [zero_mul, add_zero])
  have e : ∀ s, OneHead.tokenOut (εq (grp h)) (εk (grp h)) (z s t) j
      = P (Skips.silu (z₀ + s * x i₀)) * Skips.silu ((y (ι (h, j)) + s * x (ι (h, j))) * -1) := by
    intro s
    have e1 : ∀ i, (oneRow t y + s • oneRow t x) t i = y i + s * x i := fun i => by
      rw [line_apply, ite_eq_left rfl]
    have e2 : y i₀ = z₀ := ite_eq_left rfl
    have e3 : ∀ l, z s t (.q l) = z₀ + s * x i₀ := fun l =>
      (mul_one _).trans ((e1 i₀).trans (by rw [e2]))
    have e4 : ∀ l, z s t (.k l) = z₀ + s * x i₀ := fun l =>
      (mul_one _).trans ((e1 i₀).trans (by rw [e2]))
    have e5 : z s t (.v j) = (y (ι (h, j)) + s * x (ι (h, j))) * -1 :=
      congrArg (· * (-1 : ℝ)) (e1 _)
    have e6 : z s t .b = 0 := rfl
    rw [OneHead.tokenOut, e5, e6]
    simp only [e3, e4]
    rfl
  have h3 := (hQ.fun_mul hU).unique (h2.congr_of_eventuallyEq (.of_forall fun s => (e s).symm))
  simp only [zero_mul, zero_add, add_zero] at h3
  have h4 := (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hP0)).resolve_left (siluDot_pos ha).ne'
  show x (ι (h, j)) = 0
  linarith

omit [DecidableEq G] [DecidableEq H] in
theorem mamba2Core_varies [Nonempty K] (hd : 2 ≤ Fintype.card d) (hc : 0 < c) (hn : 2 ≤ n) :
    (mamba2Core n c K V grp).Varies d := by
  classical
  rintro ⟨h, j⟩
  obtain ⟨i₁, i₂, hi⟩ := Fintype.exists_pair_of_one_lt_card (Nat.lt_of_succ_le hd)
  let t₀ : Fin n := ⟨0, by omega⟩
  let t₁ : Fin n := ⟨1, hn⟩
  have ht : t₀ ≠ t₁ := fun h => zero_ne_one (Fin.ext_iff.1 h)
  -- the output is a multiple of the value of the token `t₀`
  have key : ∀ b, ∃ m : ℝ, (0 < b → 0 < m) ∧ (mamba2Core n c K V grp).val
      (chanWts H (qkCoord i₁ i₂) fun _ => 1, (firstTap c _, 0, 0, 0, fun _ => 1))
      (twoRows t₀ t₁ i₁ i₂ b) t₁ (h, j) = m * Skips.silu b := by
    intro b
    rw [mamba2Core_special hc]
    let z : Fin n → OneHead.Slot K V → ℝ := fun s =>
      slotArg grp (qkCoord i₁ i₂) (fun _ => 1) h (twoRows t₀ t₁ i₁ i₂ b s)
    have hq1 : ∀ l, z t₁ (.q l) = 1 := fun l =>
      (mul_one _).trans (twoRows_second t₀ t₁ i₁ i₂ b)
    have hk0 : ∀ l, z t₀ (.k l) = b := fun l => (mul_one _).trans (twoRows_first ht i₁ i₂ b)
    have hv : ∀ s, s ≠ t₀ → ∀ j, z s (.v j) = 0 := fun s hs j =>
      (mul_one _).trans (twoRows_ne hi b hs)
    have hv0 : z t₀ (.v j) = b := (mul_one _).trans (twoRows_first ht i₁ i₂ b)
    let q : Fin n → K → ℝ := fun s l => Skips.silu (z s (.q l))
    let k : Fin n → K → ℝ := fun s l => Skips.silu (z s (.k l))
    let Δ : Fin n → ℝ := fun s => softplus (z s .b)
    let α : Fin n → ℝ := fun s => Real.exp (-(0 * Δ s))
    have h1 := readout_pair (fun s => α s • (1 : Matrix K K ℝ)) Δ q k
      (fun s j => Skips.silu (z s (.v j))) (s := t₀) (t := t₁) rfl
      (fun r hr => funext fun j => (congrArg _ (hv r hr j)).trans silu_zero') j
    refine ⟨Δ t₀ * (q t₁ ⬝ᵥ (α t₁ • (1 : Matrix K K ℝ)) *ᵥ k t₀), fun hb => ?_, ?_⟩
    · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
      refine mul_pos (Mamba2Head.softplus_pos _) (mul_pos (Real.exp_pos _)
        (Finset.sum_pos (fun l _ => ?_) Finset.univ_nonempty))
      show 0 < Skips.silu (z t₁ (.q l)) * Skips.silu (z t₀ (.k l))
      rw [hq1, hk0]
      exact mul_pos (OneHead.silu_pos one_pos) (OneHead.silu_pos hb)
    · -- the token `t₁` has the value `0`
      show readout _ Δ q k _ t₁ j + 1 * Skips.silu (z t₁ (.v j)) = _
      rw [h1, hv t₁ ht.symm, silu_zero', mul_zero, add_zero, hv0]
  obtain ⟨m, -, h0⟩ := key 0
  obtain ⟨m', hm', h1⟩ := key 1
  refine ⟨_, t₁, twoRows t₀ t₁ i₁ i₂ 0, twoRows t₀ t₁ i₁ i₂ 1, ?_, h0.trans ?_, ?_⟩
  · funext k
    simp only [twoRows, Matrix.of_apply, ite_true]
  · rw [silu_zero', mul_zero]
  · rw [h1]
    exact (mul_pos (hm' one_pos) (OneHead.silu_pos one_pos)).ne'

omit [DecidableEq G] [DecidableEq H] in
theorem mamba2Core_causal : (mamba2Core n c K V grp).Causal := by
  intro Z Z' e t h
  funext hj
  -- the core, head by head
  have e1 : ∀ Z, (mamba2Core n c K V grp).p Z e t hj
      = Mamba2Head.headOut (e.2.2.2.1 hj.1) (e.2.2.2.2 hj.1)
        (headArg grp hj.1 (Matrix.of fun s ch =>
          conv e.1 (Matrix.of fun s ch => Z s (.inl ch)) s ch + e.2.1 ch)
          fun s => Z s (.inr hj.1) + e.2.2.1 hj.1) t hj.2 := fun Z => rfl
  rw [e1, e1]
  refine mamba2Head_congr (fun s hs => headArg_congr (fun ch => ?_) ?_) hj.2
  · exact congrArg (· + e.2.1 ch)
      (conv_congr _ (fun r hr => funext fun ch => congrFun (h r (hr.trans hs)) (.inl ch)) ch)
  · rw [h s hs]

omit [DecidableEq G] [DecidableEq H] in
/-- With `W_Q = 0` and `δ = 1` the outputs are the values. -/
theorem mamba2Core_sees (hc : 0 < c)
    (hV : Fintype.card d ≤ Fintype.card H * Fintype.card V) :
    (mamba2Core n c K V grp).Sees d := by
  classical
  intro t
  rcases isEmpty_or_nonempty d with hd | ⟨⟨i₀⟩⟩
  · exact ⟨0, 0, fun x _ => Subsingleton.elim _ _⟩
  obtain ⟨ι, hι⟩ := exists_onto i₀ hV
  -- the columns of the queries are zero
  let r : Chan G H K V → ℝ := fun
    | .q _ _ => 0
    | _ => 1
  refine ⟨(chanWts H (ontoCoord i₀ ι) r, (firstTap c _, 0, 0, 0, fun _ => 1)), oneRow t 0,
    fun x hx => ?_⟩
  funext i
  obtain ⟨⟨h, j⟩, rfl⟩ := hι i
  have h1 := hx (h, j)
  simp only [mamba2Core_special hc] at h1
  -- the output is the value
  have h2 : ∀ s : ℝ, Mamba2Head.headOut 0 1 (fun q => slotArg grp (ontoCoord i₀ ι) r h
      ((oneRow t (0 : d → ℝ) + s • oneRow t x) q)) t j = Skips.silu (s * x (ι (h, j))) := by
    intro s
    have e1 : (fun l => Skips.silu (slotArg grp (ontoCoord i₀ ι) r h
        ((oneRow t (0 : d → ℝ) + s • oneRow t x) t) (.q l : OneHead.Slot K V))) = 0 :=
      funext fun l => (congrArg Skips.silu (mul_zero _)).trans silu_zero'
    show ((fun l => Skips.silu (slotArg grp (ontoCoord i₀ ι) r h
        ((oneRow t (0 : d → ℝ) + s • oneRow t x) t) (.q l : OneHead.Slot K V))) ᵥ* _) j
      + 1 * Skips.silu ((oneRow t (0 : d → ℝ) + s • oneRow t x) t (ι (h, j)) * 1) = _
    rw [e1, zero_vecMul, Pi.zero_apply, zero_add, one_mul, mul_one, line_apply, ite_eq_left rfl,
      Pi.zero_apply, zero_add]
  simp only [h2] at h1
  have h3 : HasDerivAt (fun s : ℝ => s * x (ι (h, j))) (x (ι (h, j))) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (x (ι (h, j)))
  have h4 := ((hasDerivAt_silu 0).comp_of_eq (0 : ℝ) h3 (zero_mul _).symm).unique h1
  exact (mul_eq_zero.1 h4).resolve_left (siluDot_pos le_rfl).ne'

end Convolutions

/-! ### Mamba-3 and softmax attention -/

theorem mamba3Core_varies {H R U V : Type} [Fintype H] [Fintype R] [Fintype U] [Fintype V]
    [DecidableEq H] [DecidableEq R] [DecidableEq U] [DecidableEq V] {εq εk : ℝ} [Nonempty d]
    [Nonempty (RotChan R U)] (hn : 2 ≤ n) : (mamba3Core n H R U V εq εk).Varies d := by
  classical
  rintro ⟨h, j⟩
  obtain ⟨i₀⟩ := ‹Nonempty d›
  let t₀ : Fin n := ⟨0, zero_lt_two.trans_le hn⟩
  let t₁ : Fin n := ⟨1, hn⟩
  have ht : t₁ ≠ t₀ := fun h => one_ne_zero (Fin.ext_iff.1 h)
  -- the columns of the values are the unit row at `i₀`, and the biases of queries and keys are `1`
  let W : Matrix d (Mamba3Col H R U V) ℝ := Matrix.of fun k a => match a with
    | .v _ _ => if k = i₀ then 1 else 0
    | _ => 0
  let e : Mamba3Params H R U := (0, 0, fun _ _ => 1, fun _ _ => 1, 0, 0)
  let y : d → ℝ := fun k => if k = i₀ then 1 else 0
  have hrow : ∀ x : d → ℝ, oneRow t₀ x t₁ = 0 := fun x =>
    show (if t₁ = t₀ then x else 0) = 0 from ite_eq_right ht
  have hrow₀ : ∀ x : d → ℝ, oneRow t₀ x t₀ = x := fun x =>
    show (if t₀ = t₀ then x else 0) = x from ite_eq_left rfl
  -- the output of the second token
  have key : ∀ x : d → ℝ, (mamba3Core n H R U V εq εk).val (W, e) (oneRow t₀ x) t₁ (h, j)
      = Mamba3Head.firstWeight εq εk 0 (x ᵥ* W) e h * (x ᵥ* W) (.v h j) := by
    intro x
    refine (val_second hn (W, e) (oneRow t₀ x) h j).trans ?_
    show Mamba3Head.firstWeight εq εk (oneRow t₀ x t₁ ᵥ* W) (oneRow t₀ x t₀ ᵥ* W) e h
      * (oneRow t₀ x t₀ ᵥ* W) (.v h j) + Mamba3Head.ownWeight εq εk (oneRow t₀ x t₁ ᵥ* W) e h
        * (oneRow t₀ x t₁ ᵥ* W) (.v h j) = _
    rw [hrow, hrow₀, zero_vecMul, Pi.zero_apply, mul_zero, add_zero]
  have hy : (y ᵥ* W) (.v h j) = 1 := by
    show ∑ k, (if k = i₀ then (1 : ℝ) else 0) * (if k = i₀ then 1 else 0) = 1
    simp
  -- the queries and keys are `1`, and nothing is rotated
  have hq : Mamba3Head.queries εq (0 : Mamba3Col H R U V → ℝ) e h = fun _ => 1 := funext fun l => by
    show 0 * _ + (1 : ℝ) = 1
    rw [zero_mul, zero_add]
  have hk : ∀ z : Mamba3Col H R U V → ℝ, Mamba3Head.keys εk z e h = fun _ => 1 :=
      fun z => funext fun l => by
    show 0 * _ + (1 : ℝ) = 1
    rw [zero_mul, zero_add]
  have hpos : 0 < Mamba3Head.firstWeight εq εk 0 (y ᵥ* W) e h := by
    have h1 : (Mamba3Head.stepSize (0 : Mamba3Col H R U V → ℝ) e h
        • fun m => (0 : Mamba3Col H R U V → ℝ) (.angle m)) = 0 := smul_zero _
    rw [Mamba3Head.firstWeight, hq, hk, h1, SoftmaxHead.rot_zero, vecMul_one]
    have h2 : ∀ z : Mamba3Col H R U V → ℝ, 0 < Mamba3Head.stepSize z e h := fun z =>
      Mamba2Head.softplus_pos _
    refine mul_pos (mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg
      (mul_pos (Real.sigmoid_pos _) (h2 _))
      (mul_nonneg (sub_nonneg.2 (Real.sigmoid_lt_one _).le) (h2 _).le))) ?_
    exact Finset.sum_pos (fun _ _ => by norm_num) Finset.univ_nonempty
  refine ⟨(W, e), t₁, oneRow t₀ 0, oneRow t₀ y, by rw [hrow, hrow], ?_, ?_⟩
  · rw [key, zero_vecMul, Pi.zero_apply, mul_zero]
  · rw [key, hy, mul_one]
    exact hpos.ne'

theorem softmaxCore_varies {G H R U V : Type} [Fintype G] [Fintype H] [Fintype R] [Fintype U]
    [Fintype V] [DecidableEq G] [DecidableEq H] [DecidableEq R] [DecidableEq U] [DecidableEq V]
    {grp : H → G} {ϑ : R → ℝ} {εq : H → ℝ} {εk : G → ℝ} [Nonempty d] (hn : 2 ≤ n) :
    (softmaxCore n R U V grp ϑ εq εk).Varies d := by
  classical
  rintro ⟨h, j⟩
  obtain ⟨i₀⟩ := ‹Nonempty d›
  let t₀ : Fin n := ⟨0, zero_lt_two.trans_le hn⟩
  let t₁ : Fin n := ⟨1, hn⟩
  have ht : t₁ ≠ t₀ := fun h => one_ne_zero (Fin.ext_iff.1 h)
  -- the columns of the values are the unit row at `i₀`
  let W : Matrix d (SoftmaxCol G H (RotChan R U) V) ℝ := Matrix.of fun k a => match a with
    | .v _ _ => if k = i₀ then 1 else 0
    | _ => 0
  let y : d → ℝ := fun k => if k = i₀ then 1 else 0
  have hW : ∀ (x : d → ℝ) (s : Fin n), (oneRow t₀ x * W) s (.v (grp h) j)
      = if s = t₀ then x i₀ else 0 := by
    intro x s
    show ∑ k, (if s = t₀ then x else 0) k * (if k = i₀ then (1 : ℝ) else 0) = _
    split_ifs <;> simp
  -- the output is the value of the first token, times a weight of the softmax
  have key : ∀ x : d → ℝ, ∃ π : ℝ, 0 < π ∧ (softmaxCore n R U V grp ϑ εq εk).val
      (W, (0, 0)) (oneRow t₀ x) t₁ (h, j) = π * x i₀ := by
    intro x
    obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, (softmaxCore n R U V grp ϑ εq εk).val
        (W, (0, 0)) (oneRow t₀ x) t₁ (h, j)
          = ∑ s, causalSoftmax e t₁ s * (oneRow t₀ x * W) s (.v (grp h) j) := ⟨_, rfl⟩
    refine ⟨causalSoftmax e t₁ t₀, ?_, ?_⟩
    · have h1 : t₀ ≤ t₁ := Fin.le_def.2 (Nat.zero_le _)
      rw [causalSoftmax, ite_eq_left h1]
      exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _)
        ⟨t₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩⟩)
    · rw [he]
      simp only [hW, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  obtain ⟨π₀, -, h0⟩ := key 0
  obtain ⟨π₁, hπ, h1⟩ := key y
  refine ⟨(W, (0, 0)), t₁, oneRow t₀ 0, oneRow t₀ y, ?_, ?_, ?_⟩
  · show (if t₁ = t₀ then (0 : d → ℝ) else 0) = if t₁ = t₀ then y else 0
    rw [ite_eq_right ht, ite_eq_right ht]
  · rw [h0, Pi.zero_apply, mul_zero]
  · rw [h1]
    exact mul_ne_zero hπ.ne' ((ite_eq_left rfl : y i₀ = 1).trans_ne one_ne_zero)

end LinearHybrid
