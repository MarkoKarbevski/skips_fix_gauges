import Diffusion.Exact.FreeNumbers
import Diffusion.Exact.Good
import Diffusion.Exact.States

/-!
# Theorem 5: no combination of scores is constant, for almost all weights

Paper, Appendix B.5, "Small writes and free variables": "Its proof only needs that, for almost all
weights, no rational combination of the scores and of the numbers `v c_j` vanishes at all inputs.
For each combination the weights at which it does are the zeros of analytic functions, so it
suffices to find other weights. For the later layers let `W_O = 0` in the first layer. They then
read the embedded tokens, and the rows of the text tokens are free."

* `ae_freeAt`: the property `FreeAt` holds for almost all weights, for every layout and every
  timestep.
-/

namespace Diffusion.Qwen21.Design

open Matrix MeasureTheory
open Skips (rmsRow)
open scoped Matrix.Norms.Elementwise

variable {N : Design} [NeZero N.B]

/-! ### Special weights -/

/-- The row with the entry `1` at the coordinate `m`, the entry `-1` at `m + 1` and zeros. -/
private def dif (d m : ℕ) : Fin d → ℝ :=
  fun j => if (j : ℕ) = m then 1 else if (j : ℕ) = m + 1 then -1 else 0

/-- The special weights: `x E = x_0 f_0 + x_1 f_2` for the rows `f_m = dif d m`; the queries of the
head `i₀` are the first coordinate times `e`, those of the other heads are zero; the keys are the
third coordinate times `k`; the gate columns are the first unit vector times `c j`; and the text
projection is as simple as possible. All other matrices are zero. -/
private def special (N : Design) (i₀ : Fin N.H) (e k : N.Head → ℝ) (c : Fin N.hid → ℝ) : N.Wts
  | .gain _ => 1
  | .T₁ a j => if (a : ℕ) = j then 1 else 0
  | .T₂ i j => if i = j then 1 else 0
  | .E a j => if (a : ℕ) = 0 then dif N.d 0 j else if (a : ℕ) = 1 then dif N.d 2 j else 0
  | .WQ _ i a x => if i = i₀ then (if (a : ℕ) = 0 then e x else 0) else 0
  | .WK _ _ a x => if (a : ℕ) = 2 then k x else 0
  | .gQ _ _ => 1
  | .gK _ _ => 1
  | .gate _ a j => if (a : ℕ) = 0 then c j else 0
  | _ => 0

/-- The hidden states `X r f_0 + Y r f_2` of all tokens `r`. -/
private def plane (d : ℕ) {n : ℕ} (X Y : Fin n → ℝ) : Fin n → Fin d → ℝ :=
  fun r => X r • dif d 0 + Y r • dif d 2

/-- The entries of `f_m` add up to zero. -/
private theorem sum_dif {d m : ℕ} (hm : m + 1 < d) : ∑ j, dif d m j = 0 := by
  have h1 : ∀ j : Fin d, dif d m j = (if j = ⟨m, by omega⟩ then (1 : ℝ) else 0)
      + if j = ⟨m + 1, hm⟩ then (-1 : ℝ) else 0 := fun j => by
    simp only [dif, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-- RMSNorm multiplies a row by a positive number. -/
private theorem exists_rmsRow {d : Type*} [Fintype d] {ε : ℝ} (hε : 0 < ε) (v : d → ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ rmsRow ε v = ρ • v := by
  refine ⟨_, inv_pos.2 (Real.sqrt_pos.2 ?_), rfl⟩
  exact add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    (Nat.cast_nonneg _)) hε

/-- LayerNorm multiplies the hidden states `X r f_0 + Y r f_2` by positive numbers. -/
private theorem exists_lnRow_plane {d : ℕ} (hd : 4 ≤ d) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (X Y : Fin n → ℝ) (r : Fin n) :
    ∃ ρ : ℝ, 0 < ρ ∧ lnRow ε (plane d X Y r) = ρ • plane d X Y r := by
  obtain ⟨ρ, hρ, h⟩ := exists_rmsRow hε (plane d X Y r)
  refine ⟨ρ, hρ, ?_⟩
  -- the row has the mean zero
  have h0 : ∑ j, plane d X Y r j = 0 := by
    simp only [plane, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_dif (show 0 + 1 < d by omega), sum_dif (show 2 + 1 < d by omega),
      mul_zero, add_zero]
  rw [← h, lnRow, h0]
  simp only [zero_div, sub_zero]

/-- The first and the third coordinate of `X r f_0 + Y r f_2`. -/
private theorem plane_apply {d : ℕ} (hd : 4 ≤ d) {n : ℕ} (X Y : Fin n → ℝ) (r : Fin n) :
    plane d X Y r ⟨0, by omega⟩ = X r ∧ plane d X Y r ⟨2, by omega⟩ = Y r := by
  constructor <;> simp [plane, dif]

/-- A row times a matrix with only one row that is not zero. -/
private theorem vecMul_single_row {d : ℕ} {m : Type*} (a : ℕ) (ha : a < d) (v : Fin d → ℝ)
    (e : m → ℝ) :
    v ᵥ* (Matrix.of fun (b : Fin d) x => if (b : ℕ) = a then e x else 0) = v ⟨a, ha⟩ • e := by
  funext x
  simp only [vecMul, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · simp
  · have : (b : ℕ) ≠ a := fun h => hb (Fin.ext h)
    simp [this]

section Special

variable (i₀ : Fin N.H) (e k : N.Head → ℝ) (c : Fin N.hid → ℝ)

omit [NeZero N.B] in
/-- All scales are `1` at the special weights. -/
private theorem scale_special (l : Fin 5) (t : ℝ) : scale (special N i₀ e k c) l t = 1 := by
  have h1 : mod (special N i₀ e k c) l t = 0 := vecMul_zero _
  funext j
  show 1 + mod (special N i₀ e k c) l t j = 1
  rw [h1, Pi.zero_apply, add_zero]

/-- At the special weights the first layer writes nothing. -/
private theorem state₁_special (Λ : Layout) (u : Tokens N Λ.n) (t : ℝ)
    (π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ) :
    state₁ (special N i₀ e k c) Λ u t π = rows (special N i₀ e k c) Λ u := by
  funext r
  have h1 : ∀ i (v : Fin N.d → ℝ), headOut (special N i₀ e k c) 0 i v = 0 :=
    fun i v => vecMul_zero _
  simp only [state₁, heads, h1, smul_zero, Finset.sum_const_zero, zero_mul, add_zero]

omit [NeZero N.B] in
/-- **The scores at the special weights:** those of the head `i₀` are the products of the first
coordinate of the query and the third one of the key, up to positive factors and the number
`e 𝓡 k^⊤`; those of the other heads are zero. -/
private theorem exists_score_special (hN : N.InScope) (Λ : Layout) (b : Fin N.B) (i : Fin N.H)
    (v : Fin Λ.n → Fin N.d → ℝ) (r q : Fin Λ.n) :
    ∃ ρ : ℝ, 0 < ρ ∧ score (special N i₀ e k c) Λ b i v r q = if i = i₀ then
      ρ * (v r ⟨0, by have := hN.le_d; omega⟩ * v q ⟨2, by have := hN.le_d; omega⟩)
        * ((e ᵥ* rotPlanes (angles N.axis N.freq (Λ.pos q - Λ.pos r))) ⬝ᵥ k) else 0 := by
  have hd := hN.le_d
  have hp : 0 < Real.sqrt (2 * N.p : ℕ) := by
    have := hN.p_pos
    exact Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < 2 * N.p))
  set R := rotPlanes (angles N.axis N.freq (Λ.pos q - Λ.pos r)) with hR
  have hK : v q ᵥ* (scoreWts (special N i₀ e k c) b i).1.2 = v q ⟨2, by omega⟩ • k :=
    vecMul_single_row 2 (by omega) (v q) k
  have hg : (scoreWts (special N i₀ e k c) b i).2 = (1, 1) := rfl
  obtain ⟨ρ', hρ', h'⟩ := exists_rmsRow hN.εq_pos (v q ⟨2, by omega⟩ • k)
  by_cases hi : i = i₀
  · have hQ : v r ᵥ* (scoreWts (special N i₀ e k c) b i).1.1 = v r ⟨0, by omega⟩ • e := by
      rw [← vecMul_single_row 0 (by omega) (v r) e]
      congr 1
      ext a x
      show (if i = i₀ then _ else _) = _
      rw [ite_eq_left hi]
      rfl
    obtain ⟨ρ, hρ, h⟩ := exists_rmsRow hN.εq_pos (v r ⟨0, by omega⟩ • e)
    refine ⟨ρ * ρ' / Real.sqrt (2 * N.p : ℕ), by positivity, ?_⟩
    rw [ite_eq_left hi, score, qkScore, ← hR, hQ, hK, hg, h, h']
    simp only [mul_one, smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  · have hQ : v r ᵥ* (scoreWts (special N i₀ e k c) b i).1.1 = 0 := by
      rw [← vecMul_zero (v r)]
      congr 1
      ext a x
      show (if i = i₀ then _ else _) = _
      rw [ite_eq_right hi]
      rfl
    obtain ⟨ρ, hρ, h⟩ := exists_rmsRow hN.εq_pos (0 : N.Head → ℝ)
    refine ⟨1, one_pos, ?_⟩
    rw [ite_eq_right hi, score, qkScore, ← hR, hQ, h]
    simp

omit [NeZero N.B] in
/-- **The rows of all tokens are free:** a smooth function of the hidden states that takes two
values at rows of the form `X r f_0 + Y r f_2` takes two values at the embedded tokens. -/
private theorem exists_rows_ne (hN : N.InScope) (Λ : Layout)
    {G : (Fin Λ.n → Fin N.d → ℝ) → ℝ} (hG : ContDiff ℝ ⊤ G) {X Y : Fin Λ.n → ℝ}
    (h : G (plane N.d X Y) ≠ 0) (h0 : G 0 = 0) :
    ∃ u u' : Tokens N Λ.n,
      G (rows (special N i₀ e k c) Λ u) ≠ G (rows (special N i₀ e k c) Λ u') := by
  classical
  by_contra hall
  push Not at hall
  have hd := hN.le_d
  have hdt := hN.d_le_text
  have hin := hN.two_le_dIn
  set θ := special N i₀ e k c with hθ
  -- the rows of the text tokens fill an open set
  have hT₂ : mT₂ θ = 1 := by
    ext i j
    show (if i = j then (1 : ℝ) else 0) = _
    rw [Matrix.one_apply]
  obtain ⟨O, hO, ⟨c₀, hc₀⟩, htext⟩ := exists_open_text (θ := θ) hN (fun y => by
    refine ⟨fun a => if ha : (a : ℕ) < N.d then y ⟨a, ha⟩ else 0, funext fun j => ?_⟩
    have h1 : diagonal (fun a => θ (.gain a)) = 1 := diagonal_one
    simp only [h1, Matrix.one_mul, vecMul, dotProduct]
    rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin N.text) (fun a _ ha => ?_)
      (fun h => absurd (Finset.mem_univ _) h)]
    · have h2 : mT₁ θ ⟨j, by omega⟩ j = 1 := ite_eq_left rfl
      rw [h2]
      simp
    · have h2 : mT₁ θ a j = 0 := ite_eq_right fun h => ha (Fin.ext h)
      rw [h2, mul_zero]) (by rw [hT₂]; exact isUnit_one)
  -- the rows of the image tokens are arbitrary combinations of `f_0` and `f_2`
  have himage : ∀ x y : ℝ, imageRow θ (fun a => if (a : ℕ) = 0 then x else if (a : ℕ) = 1 then y
      else 0) = x • dif N.d 0 + y • dif N.d 2 := by
    intro x y
    funext j
    have h1 : ∀ a : Fin N.dIn, (if (a : ℕ) = 0 then x else if (a : ℕ) = 1 then y else 0)
        * (if (a : ℕ) = 0 then dif N.d 0 j else if (a : ℕ) = 1 then dif N.d 2 j else 0)
        = (if a = ⟨0, by omega⟩ then x * dif N.d 0 j else 0)
          + if a = ⟨1, by omega⟩ then y * dif N.d 2 j else 0 := fun a => by
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | simp
    show ∑ a : Fin N.dIn, (if (a : ℕ) = 0 then x else if (a : ℕ) = 1 then y else 0)
        * (if (a : ℕ) = 0 then dif N.d 0 j else if (a : ℕ) = 1 then dif N.d 2 j else 0) = _
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  -- for given rows of the image tokens, `G` is constant in the rows of the text tokens
  have key : ∀ X' Y' : Fin Λ.n → ℝ, G (plane N.d X' Y') = G (rows θ Λ 0) := by
    intro X' Y'
    let A : (Fin Λ.n → Fin N.d → ℝ) → Fin Λ.n → Fin N.d → ℝ :=
      fun z r => if Λ.kind r = .text then z r else plane N.d X' Y' r
    have hA : ContDiff ℝ ⊤ A := contDiff_pi.2 fun r => by
      by_cases hr : Λ.kind r = .text
      · simp only [A, hr, ite_true]
        exact contDiff_apply _ _ r
      · simp only [A, hr, ite_false]
        exact contDiff_const
    have h1 : (fun z => G (A z)) = fun _ => G (rows θ Λ 0) := by
      refine AnalyticOnNhd.eq_of_eventuallyEq (hG.comp hA).analyticOnNhd analyticOnNhd_const
        (z₀ := fun _ => c₀) ?_
      -- near `c₀` the rows of the text tokens are embedded texts
      filter_upwards [(isOpen_set_pi Set.finite_univ fun (_ : Fin Λ.n) _ => hO).mem_nhds
        (fun _ _ => hc₀)] with z hz
      choose f hf using fun r => htext (z r) (hz r (Set.mem_univ r))
      refine (congrArg G (funext fun r => ?_)).trans
        (hall (fun r => (f r, fun a => if (a : ℕ) = 0 then X' r else if (a : ℕ) = 1 then Y' r
          else 0)) 0)
      by_cases hr : Λ.kind r = .text
      · simp only [A, rows, hr, ite_true, hf]
      · simp only [A, rows, hr, ite_false, himage]
        rfl
    refine (congrArg G (funext fun r => ?_)).trans (congrFun h1 (plane N.d X' Y'))
    exact (ite_self _).symm
  -- so the two values are equal
  have h2 : plane N.d (0 : Fin Λ.n → ℝ) 0 = 0 := by
    funext r
    simp [plane]
  exact h (by rw [key X Y, ← key 0 0, h2, h0])

end Special

/-! ### The combinations -/

/-- A combination of the scores of the block `b` at the hidden states `h`. -/
private noncomputable def scoreSum (Λ : Layout) (t : ℝ) (b : Fin N.B)
    (κ : Fin N.H → Fin Λ.n → Fin Λ.n → ℤ) (θ : N.Wts) (h : Fin Λ.n → Fin N.d → ℝ) : ℝ :=
  ∑ i, ∑ r, ∑ q, (κ i r q : ℝ) * score θ Λ b i (attRead θ Λ t h) r q

/-- A combination of the arguments of the gates of the block `b` at the hidden states `h`. -/
private noncomputable def gateSum (Λ : Layout) (t : ℝ) (b : Fin N.B)
    (κ : Fin Λ.n → Fin N.hid → ℤ) (θ : N.Wts) (h : Fin Λ.n → Fin N.d → ℝ) : ℝ :=
  ∑ r, ∑ j, (κ r j : ℝ) * (mlpRead θ (time Λ t r) (h r) ⬝ᵥ (mGate θ b)ᵀ j)

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Θ : E → N.Wts} {Λ : Layout}
  {h : E → Fin Λ.n → Fin N.d → ℝ}

omit [NeZero N.B] in
/-- What an attention layer reads is smooth in the weights and the hidden states. -/
private theorem contDiff_attRead_of (hN : N.InScope) (hΘ : ContDiff ℝ ⊤ Θ) (hh : ContDiff ℝ ⊤ h)
    (t : ℝ) : ContDiff ℝ ⊤ fun x => attRead (Θ x) Λ t (h x) :=
  contDiff_pi.2 fun q => (contDiff_lnRow_of hN.ε_pos (contDiff_pi.1 hh q)).mul
    (contDiff_scale_of hΘ 0 _)

omit [NeZero N.B] in
/-- A combination of scores is smooth in the weights and the hidden states. -/
private theorem contDiff_scoreSum_of (hN : N.InScope) (hΘ : ContDiff ℝ ⊤ Θ)
    (hh : ContDiff ℝ ⊤ h) (t : ℝ) (b : Fin N.B) (κ : Fin N.H → Fin Λ.n → Fin Λ.n → ℤ) :
    ContDiff ℝ ⊤ fun x => scoreSum Λ t b κ (Θ x) (h x) :=
  ContDiff.sum fun i _ => ContDiff.sum fun r _ => ContDiff.sum fun q _ => contDiff_const.mul
    (contDiff_score_of hN.εq_pos hΘ Λ b i (contDiff_attRead_of hN hΘ hh t) r q)

omit [NeZero N.B] in
/-- A combination of the arguments of the gates is smooth in the weights and the hidden states. -/
private theorem contDiff_gateSum_of (hN : N.InScope) (hΘ : ContDiff ℝ ⊤ Θ)
    (hh : ContDiff ℝ ⊤ h) (t : ℝ) (b : Fin N.B) (κ : Fin Λ.n → Fin N.hid → ℤ) :
    ContDiff ℝ ⊤ fun x => gateSum Λ t b κ (Θ x) (h x) :=
  ContDiff.sum fun r _ => ContDiff.sum fun j _ => contDiff_const.mul (contDiff_dotProduct_of
    ((contDiff_lnRow_of hN.ε_pos (contDiff_pi.1 hh r)).mul (contDiff_scale_of hΘ 2 _))
    (contDiff_pi.2 fun a => contDiff_pi.1 hΘ (.gate b a j)))

omit [NeZero N.B] in
/-- The embedded rows are smooth in the weights. -/
private theorem contDiff_rows (hN : N.InScope) (u : Tokens N Λ.n) :
    ContDiff ℝ ⊤ fun θ : N.Wts => rows θ Λ u :=
  contDiff_pi.2 fun r => contDiff_pi.1
    (contDiff_embed_of (Θ := fun θ => θ) hN.act.analytic.contDiff contDiff_id (input Λ u 0 r)) r

/-- The state after the first layer is smooth in the weights. -/
private theorem contDiff_state₁ (hN : N.InScope) (u : Tokens N Λ.n) (t : ℝ)
    (π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ) :
    ContDiff ℝ ⊤ fun θ : N.Wts => state₁ θ Λ u t π := by
  have hv := contDiff_attRead_of (Θ := fun θ : N.Wts => θ) hN contDiff_id (contDiff_rows hN u) t
  refine contDiff_pi.2 fun r => (contDiff_pi.1 (contDiff_rows hN u) r).add
    (ContDiff.mul (ContDiff.sum fun i _ => ContDiff.sum fun q _ => ?_)
      (contDiff_gates_of contDiff_id 1 _))
  exact (contDiff_const (c := π r i q)).smul
    (contDiff_headOut_of (Θ := fun θ => θ) contDiff_id 0 i (contDiff_pi.1 hv q))

end Smooth

/-! ### One combination at the special weights -/

omit [NeZero N.B] in
/-- **For every combination of the scores of a layer** there are special weights at which it is not
constant in the embedded tokens. -/
private theorem exists_scoreSum_ne (hN : N.InScope) (Λ : Layout) (t : ℝ) (b : Fin N.B)
    {κ : Fin N.H → Fin Λ.n → Fin Λ.n → ℤ} (hκ : κ ≠ 0) :
    ∃ (i₀ : Fin N.H) (e k : N.Head → ℝ) (u u' : Tokens N Λ.n),
      scoreSum Λ t b κ (special N i₀ e k 0) (rows (special N i₀ e k 0) Λ u)
        ≠ scoreSum Λ t b κ (special N i₀ e k 0) (rows (special N i₀ e k 0) Λ u') := by
  classical
  have hd := hN.le_d
  -- a head and a pair of tokens with a coefficient that is not zero
  obtain ⟨i₀, r₀, q₀, h0⟩ : ∃ i r q, κ i r q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hκ (funext fun i => funext fun r => funext fun q => hall i r q)
  -- the query `e` is a unit vector, and the key `k` is the rotated query for this pair
  let R : Fin Λ.n → Fin Λ.n → Matrix N.Head N.Head ℝ :=
    fun r q => rotPlanes (angles N.axis N.freq (Λ.pos q - Λ.pos r))
  let e : N.Head → ℝ := Pi.single (⟨0, hN.p_pos⟩, 0) 1
  let k : N.Head → ℝ := e ᵥ* R r₀ q₀
  have hk : 0 < (e ᵥ* R r₀ q₀) ⬝ᵥ k := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun x _ => mul_self_nonneg _) fun h => ?_
    have h1 : k = 0 := dotProduct_self_eq_zero.1 h.symm
    have h2 : ∀ x, k x = R r₀ q₀ (⟨0, hN.p_pos⟩, 0) x := fun x => by
      simp only [k, e, single_one_vecMul]
      rfl
    have h3 := (h2 (⟨0, hN.p_pos⟩, 0)).symm.trans (congrFun h1 _)
    have h4 := (h2 (⟨0, hN.p_pos⟩, 1)).symm.trans (congrFun h1 _)
    simp only [R, rotPlanes, Matrix.of_apply, ite_true, Pi.zero_apply] at h3 h4
    simp only [Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ite_false, neg_eq_zero] at h4
    have h5 := Real.sin_sq_add_cos_sq (angles N.axis N.freq (Λ.pos q₀ - Λ.pos r₀) ⟨0, hN.p_pos⟩)
    rw [h3, h4] at h5
    norm_num at h5
  -- the combination at the states of the plane
  have hsum : ∀ X Y : Fin Λ.n → ℝ, ∃ ρ : Fin N.H → Fin Λ.n → Fin Λ.n → ℝ,
      (∀ i r q, 0 < ρ i r q) ∧ scoreSum Λ t b κ (special N i₀ e k 0) (plane N.d X Y)
        = ∑ i, ∑ r, ∑ q, (κ i r q : ℝ) * if i = i₀ then
          ρ i r q * (X r * Y q) * ((e ᵥ* R r q) ⬝ᵥ k) else 0 := by
    intro X Y
    choose σ hσ hln using exists_lnRow_plane (show 4 ≤ N.d by omega) hN.ε_pos X Y
    choose ρ hρ hs using fun i => exists_score_special i₀ e k 0 hN Λ b i
      (attRead (special N i₀ e k 0) Λ t (plane N.d X Y))
    refine ⟨fun i r q => ρ i r q * (σ r * σ q), fun i r q =>
      mul_pos (hρ i r q) (mul_pos (hσ r) (hσ q)), ?_⟩
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun q _ => ?_
    have hv : ∀ q, attRead (special N i₀ e k 0) Λ t (plane N.d X Y) q
        = σ q • plane N.d X Y q := fun q => by
      rw [attRead, scale_special, mul_one, hln]
    rw [hs i r q, hv r, hv q, Pi.smul_apply, Pi.smul_apply,
      (plane_apply (show 4 ≤ N.d by omega) X Y r).1, (plane_apply (by omega) X Y q).2]
    by_cases hi : i = i₀
    · rw [ite_eq_left hi, ite_eq_left hi, smul_eq_mul, smul_eq_mul]
      ring
    · rw [ite_eq_right hi, ite_eq_right hi]
  refine ⟨i₀, e, k, exists_rows_ne i₀ e k 0 hN Λ (contDiff_scoreSum_of (h := fun h => h) hN
    contDiff_const contDiff_id t b κ) (X := Pi.single r₀ 1) (Y := Pi.single q₀ 1) ?_ ?_⟩
  · -- only the term of the head `i₀` and the pair `(r₀, q₀)` is not zero
    obtain ⟨ρ, hρ, hs⟩ := hsum (Pi.single r₀ 1) (Pi.single q₀ 1)
    rw [hs, Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi]) (by simp),
      Finset.sum_eq_single r₀ (fun r _ hr => by simp [hr]) (by simp),
      Finset.sum_eq_single q₀ (fun q _ hq => by simp [hq]) (by simp)]
    simp only [ite_true, Pi.single_eq_same, mul_one]
    exact mul_ne_zero (Int.cast_ne_zero.2 h0) (mul_pos (hρ _ _ _) hk).ne'
  · -- at the state zero all scores vanish
    obtain ⟨ρ, -, hs⟩ := hsum 0 0
    have h2 : plane N.d (0 : Fin Λ.n → ℝ) 0 = 0 := by
      funext r
      simp [plane]
    rw [h2] at hs
    rw [hs]
    simp

omit [NeZero N.B] in
/-- **For every combination of the arguments of the gates of a layer** there are special weights at
which it is not constant in the embedded tokens. -/
private theorem exists_gateSum_ne (hN : N.InScope) (Λ : Layout) (t : ℝ) (b : Fin N.B)
    {κ : Fin Λ.n → Fin N.hid → ℤ} (hκ : κ ≠ 0) :
    ∃ (i₀ : Fin N.H) (c : Fin N.hid → ℝ) (u u' : Tokens N Λ.n),
      gateSum Λ t b κ (special N i₀ 0 0 c) (rows (special N i₀ 0 0 c) Λ u)
        ≠ gateSum Λ t b κ (special N i₀ 0 0 c) (rows (special N i₀ 0 0 c) Λ u') := by
  classical
  have hd := hN.le_d
  -- a token and a hidden unit with a coefficient that is not zero
  obtain ⟨r₀, j₀, h0⟩ : ∃ r j, κ r j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hκ (funext fun r => funext fun j => hall r j)
  let i₀ : Fin N.H := ⟨0, by have := hN.two_le_H; omega⟩
  -- the gate columns are the first unit vector times the coefficients at this token
  let c : Fin N.hid → ℝ := fun j => κ r₀ j
  have hsum : ∀ X Y : Fin Λ.n → ℝ, ∃ ρ : Fin Λ.n → ℝ, (∀ r, 0 < ρ r) ∧
      gateSum Λ t b κ (special N i₀ 0 0 c) (plane N.d X Y)
        = ∑ r, ρ r * X r * ∑ j, (κ r j : ℝ) * c j := by
    intro X Y
    choose σ hσ hln using exists_lnRow_plane (show 4 ≤ N.d by omega) hN.ε_pos X Y
    refine ⟨σ, hσ, Finset.sum_congr rfl fun r _ => ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ v : Fin N.d → ℝ, v ⬝ᵥ (mGate (special N i₀ 0 0 c) b)ᵀ j = v ⟨0, by omega⟩ * c j :=
      fun v => congrFun (vecMul_single_row 0 (by omega) v c) j
    rw [h1, mlpRead, scale_special, mul_one, hln, Pi.smul_apply,
      (plane_apply (show 4 ≤ N.d by omega) X Y r).1, smul_eq_mul]
    ring
  refine ⟨i₀, c, exists_rows_ne i₀ 0 0 c hN Λ (contDiff_gateSum_of (h := fun h => h) hN
    contDiff_const contDiff_id t b κ) (X := Pi.single r₀ 1) (Y := 0) ?_ ?_⟩
  · -- only the token `r₀` contributes, with a sum of squares
    obtain ⟨ρ, hρ, hs⟩ := hsum (Pi.single r₀ 1) 0
    have hpos : 0 < ∑ j, (κ r₀ j : ℝ) * c j :=
      Finset.sum_pos' (fun j _ => mul_self_nonneg (κ r₀ j : ℝ))
        ⟨j₀, Finset.mem_univ _, mul_self_pos.2 (Int.cast_ne_zero.2 h0)⟩
    rw [hs, Finset.sum_eq_single r₀ (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same,
      mul_one]
    exact (mul_pos (hρ r₀) hpos).ne'
  · -- at the state zero all arguments vanish
    obtain ⟨ρ, -, hs⟩ := hsum 0 0
    have h2 : plane N.d (0 : Fin Λ.n → ℝ) 0 = 0 := by
      funext r
      simp [plane]
    rw [h2] at hs
    rw [hs]
    simp

/-! ### Almost all weights -/

/-- There are attention weights for every mask. -/
private theorem exists_isWeights (H : ℕ) (Λ : Layout) :
    ∃ π : Fin Λ.n → Fin H → Fin Λ.n → ℝ, ∀ r i, IsWeights (Λ.sees r) (π r i) := by
  classical
  have h1 : ∀ r, ∃ w : Fin Λ.n → ℝ, IsWeights (Λ.sees r) w := fun r => by
    by_cases hr : ∃ q, Λ.sees r q
    · -- the weight one on one token that is seen
      obtain ⟨q, hq⟩ := hr
      refine ⟨Pi.single q 1, fun q' hq' => ?_, fun _ => by simp⟩
      exact Pi.single_eq_of_ne (fun h => hq' (by rwa [h])) 1
    · exact ⟨0, fun _ _ => rfl, fun h => absurd h hr⟩
  choose w hw using h1
  exact ⟨fun r _ => w r, fun r _ => hw r⟩

omit [NeZero N.B] in
/-- Two smooth functions of the weights that differ at some weights differ at almost all weights. -/
private theorem ae_ne (μ : Measure N.Wts) [μ.IsAddHaarMeasure] {F G : N.Wts → ℝ}
    (hF : ContDiff ℝ ⊤ F) (hG : ContDiff ℝ ⊤ G) {θ₀ : N.Wts} (h : F θ₀ ≠ G θ₀) :
    ∀ᵐ θ ∂μ, F θ ≠ G θ :=
  ((generically_ne_zero (hF.sub hG) (sub_ne_zero.2 h)).ae μ).mono fun _ hθ => sub_ne_zero.1 hθ

/-- **For almost all weights no combination of the scores of a layer, or of the arguments of the
gates of a layer, with integer coefficients is constant.** -/
theorem ae_freeAt (hN : N.InScope) (Λ : Layout) (t : ℝ) (μ : Measure N.Wts) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, FreeAt θ Λ t := by
  obtain ⟨π, hπ⟩ := exists_isWeights N.H Λ
  -- the combinations of the scores of the first layer; there are countably many
  have h1 : ∀ᵐ θ ∂μ, ∀ κ : Fin N.H → Fin Λ.n → Fin Λ.n → ℤ, κ ≠ 0 → ∃ u u' : Tokens N Λ.n,
      scoreSum Λ t 0 κ θ (rows θ Λ u) ≠ scoreSum Λ t 0 κ θ (rows θ Λ u') := by
    refine ae_all_iff.2 fun κ => ?_
    by_cases hκ : κ = 0
    · exact .of_forall fun θ h => absurd hκ h
    obtain ⟨i₀, e, k, u, u', h⟩ := exists_scoreSum_ne hN Λ t 0 hκ
    have hs := fun u => contDiff_scoreSum_of (Θ := fun θ => θ) hN contDiff_id
      (contDiff_rows hN u) t 0 κ
    exact (ae_ne μ (hs u) (hs u') h).mono fun θ hθ _ => ⟨u, u', hθ⟩
  -- those of all layers, at the states after the first layer
  have h2 : ∀ᵐ θ ∂μ, ∀ (b : Fin N.B) (κ : Fin N.H → Fin Λ.n → Fin Λ.n → ℤ), κ ≠ 0 →
      ∃ u u' : Tokens N Λ.n,
        scoreSum Λ t b κ θ (state₁ θ Λ u t π) ≠ scoreSum Λ t b κ θ (state₁ θ Λ u' t π) := by
    refine ae_all_iff.2 fun b => ae_all_iff.2 fun κ => ?_
    by_cases hκ : κ = 0
    · exact .of_forall fun θ h => absurd hκ h
    obtain ⟨i₀, e, k, u, u', h⟩ := exists_scoreSum_ne hN Λ t b hκ
    rw [← state₁_special i₀ e k 0 Λ u t π, ← state₁_special i₀ e k 0 Λ u' t π] at h
    have hs := fun u => contDiff_scoreSum_of (Θ := fun θ => θ) hN contDiff_id
      (contDiff_state₁ hN u t π) t b κ
    exact (ae_ne μ (hs u) (hs u') h).mono fun θ hθ _ => ⟨u, u', hθ⟩
  -- the combinations of the arguments of the gates
  have h3 : ∀ᵐ θ ∂μ, ∀ (b : Fin N.B) (κ : Fin Λ.n → Fin N.hid → ℤ), κ ≠ 0 →
      ∃ u u' : Tokens N Λ.n,
        gateSum Λ t b κ θ (state₁ θ Λ u t π) ≠ gateSum Λ t b κ θ (state₁ θ Λ u' t π) := by
    refine ae_all_iff.2 fun b => ae_all_iff.2 fun κ => ?_
    by_cases hκ : κ = 0
    · exact .of_forall fun θ h => absurd hκ h
    obtain ⟨i₀, c, u, u', h⟩ := exists_gateSum_ne hN Λ t b hκ
    rw [← state₁_special i₀ 0 0 c Λ u t π, ← state₁_special i₀ 0 0 c Λ u' t π] at h
    have hs := fun u => contDiff_gateSum_of (Θ := fun θ => θ) hN contDiff_id
      (contDiff_state₁ hN u t π) t b κ
    exact (ae_ne μ (hs u) (hs u') h).mono fun θ hθ _ => ⟨u, u', hθ⟩
  filter_upwards [h1, h2, h3] with θ h1 h2 h3
  refine ⟨fun κ _ _ hκ => h1 κ hκ, fun b _ κ _ _ hκ => ?_, fun b κ hκ => ?_⟩
  · obtain ⟨u, u', h⟩ := h2 b κ hκ
    exact ⟨u, u', π, π, hπ, hπ, h⟩
  · obtain ⟨u, u', h⟩ := h3 b κ hκ
    exact ⟨u, u', π, π, hπ, hπ, h⟩

end Diffusion.Qwen21.Design
