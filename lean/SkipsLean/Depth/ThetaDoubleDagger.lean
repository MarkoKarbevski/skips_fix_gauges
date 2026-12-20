import SkipsLean.Depth.ThetaDagger
import SkipsLean.Depth.FrozenMlp

/-!
# The parameters `θ‡` for GELU blocks without normalization

Note of 21 December 2026 ("GELU networks: the two cases left open"), Section 2.1: "Let `λ = 3`.
For each block `ℓ`, with `q_ℓ ≥ d_model` hidden units, choose `q_ℓ − d_model` distinct numbers
`μ_{ℓ,1}, …, μ_{ℓ,q_ℓ−d_model}` in the open interval `(1/(2 d_model), 1/d_model)`. […] These are
the parameters `θ†` of the dimension paper with the reads multiplied by `λ` and with the numbers
`μ` in a narrower interval. […] So the active hidden units are `1, …, d_model`, and the block
with its gates frozen is `g°_ℓ(n) = λ n`." And, in the proof of Lemma 2.2: "The set `𝒪` is open.
It is not empty: at `ξ = 𝟏^⊤`, `r̄_{k+1} = λ² max(1, μ²_max d²) = λ²` because every `μ d < 1`, and
(1) `ρ_{k+1}(λ 𝟏^⊤) ≥ λ⁴/4 = 81/4 > 9 = λ²` because every `μ d > 1/2`; so (b) holds near `𝟏^⊤`,
and (a) fails there only on finitely many quadrics, since the `μ_{k+1,m}` are distinct."

Defined here: `θ‡` (`thetaDDaggerMlp`), as `thetaDaggerMlp` of `Depth/ThetaDagger.lean` with every
read multiplied by `lam`. Stated: it is good for the positive orthants when `lam > 0`; its frozen
blocks are `n ↦ lam n`; for `lam = 3` and admissible `μ`, every block has a matrix `Ξ` with (a)
and (b) of Lemma 2.2 (the hypothesis of `claim_castSucc_gelu_of_rates`); and admissible `μ` exist.
-/

namespace Skips

open Matrix

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ} {hid : Fin L → Type}
  [∀ ℓ, Fintype (hid ℓ)]

/-- **The parameters `θ‡` of the note of 21 December 2026:** `θ†` of Lemma D.13 for MLP blocks
(`thetaDaggerMlp`) with every read multiplied by `lam`. -/
noncomputable def thetaDDaggerMlp (ιE : d ↪ dIn) (ιD : d ↪ dOut) (c : ∀ ℓ, d ↪ hid ℓ)
    (μ : ∀ ℓ, hid ℓ → ℝ) (lam : ℝ) : Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut where
  E := (thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).E
  read ℓ := lam • (thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).read ℓ
  write := (thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).write
  D := (thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).D


omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- The reads of `θ‡` are those of `θ†` times `lam`. -/
private theorem thetaDDaggerMlp_read_tdd2 (ιE : d ↪ dIn) (ιD : d ↪ dOut) (c : ∀ ℓ, d ↪ hid ℓ)
    (μ : ∀ ℓ, hid ℓ → ℝ) (lam : ℝ) (ℓ : Fin L) :
    (thetaDDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ lam).read ℓ
      = lam • (thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).read ℓ := rfl

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- A slope of `θ‡` is `lam` times the slope of `θ†`. -/
private theorem dot_read_tdd2 (ιE : d ↪ dIn) (ιD : d ↪ dOut) (c : ∀ ℓ, d ↪ hid ℓ)
    (μ : ∀ ℓ, hid ℓ → ℝ) (lam : ℝ) (ℓ : Fin L) (n : d → ℝ) (j : hid ℓ) :
    n ⬝ᵥ ((thetaDDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ lam).read ℓ)ᵀ j
      = lam * (n ⬝ᵥ ((thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).read ℓ)ᵀ j) := by
  rw [thetaDDaggerMlp_read_tdd2, transpose_smul]
  exact dotProduct_smul lam n _

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- The frozen block of `θ‡` is `lam` times that of `θ†` (it is linear in the reads). -/
private theorem frozenMlp_tdd2 (ιE : d ↪ dIn) (ιD : d ↪ dOut) (c : ∀ ℓ, d ↪ hid ℓ)
    (μ : ∀ ℓ, hid ℓ → ℝ) (lam : ℝ) (ℓ : Fin L) (A : Finset (hid ℓ)) (n : d → ℝ) :
    frozenMlp (thetaDDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ lam) ℓ A n
      = lam • frozenMlp (thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ) ℓ A n := by
  simp only [frozenMlp, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dot_read_tdd2]
  rfl

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- The frozen block of `θ‡` at the active sets `range c_ℓ` is `n ↦ lam n`. -/
private theorem frozenMlp_eq_smul_tdd2 (ιE : d ↪ dIn) (ιD : d ↪ dOut) (c : ∀ ℓ, d ↪ hid ℓ)
    (μ : ∀ ℓ, hid ℓ → ℝ) (lam : ℝ) (ℓ : Fin L) (n : d → ℝ) :
    frozenMlp (thetaDDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ lam) ℓ
      (Finset.univ.map (c ℓ)) n = lam • n := by
  -- `θ†` has the frozen block `n ↦ n`, and the frozen block is linear in the reads
  rw [frozenMlp_tdd2, frozenMlp_thetaDaggerMlp]

omit [Fintype T] in
/-- **`θ‡` is good** for the positive orthants with the active sets `A_ℓ` = the image of `c ℓ`,
for every `lam > 0` and all numbers `μ > 0`. -/
theorem goodForConesMlp_thetaDDaggerMlp [Nonempty d] (ιE : d ↪ dIn) (ιD : d ↪ dOut)
    (c : ∀ ℓ, d ↪ hid ℓ) {μ : ∀ ℓ, hid ℓ → ℝ} (hμ : ∀ ℓ, ∀ j ∉ Set.range (c ℓ), 0 < μ ℓ j)
    {lam : ℝ} (hlam : 0 < lam) :
    GoodForConesMlp (fun _ => posOrthant d) (fun ℓ => Finset.univ.map (c ℓ))
      (thetaDDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ lam) := by
  -- `θ†` is good; `θ‡` has the same `E`, `D`, write rows, and its reads are `lam` times those
  have G := goodForConesMlp_thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c hμ
  refine ⟨G.cone, G.rank_E, G.rank_D, G.rank_write, fun ℓ n hn j hj => ?_,
    fun ℓ n hn j hj => ?_, fun ℓ n hn => ?_, fun ℓ => ⟨0, ?_⟩, G.write_ne_zero⟩
  · -- (K1): multiplying by `lam > 0` keeps the signs
    rw [dot_read_tdd2]
    exact mul_pos hlam (G.gate_pos ℓ n hn j hj)
  · rw [dot_read_tdd2]
    exact mul_neg_of_pos_of_neg hlam (G.gate_neg ℓ n hn j hj)
  · -- (K2): the frozen block is `n ↦ lam n`, which keeps the orthant
    rw [frozenMlp_eq_smul_tdd2]
    exact (G.cone ℓ.succ).smul_mem n hn lam hlam
  · -- (K2): its derivative is `lam • id`, injective
    have hf : frozenMlp (thetaDDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ lam) ℓ
        (Finset.univ.map (c ℓ)) = fun n => lam • n :=
      funext fun n => frozenMlp_eq_smul_tdd2 ιE ιD c μ lam ℓ n
    have hd : HasFDerivAt (fun n : d → ℝ => lam • n) (lam • ContinuousLinearMap.id ℝ (d → ℝ))
        (0 : d → ℝ) := (hasFDerivAt_id (0 : d → ℝ)).const_smul lam
    rw [hf, hd.fderiv]
    intro v w h
    exact smul_right_injective _ hlam.ne' h

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- **The frozen block of `θ‡`:** `g°_ℓ(n) = lam n`, for every `μ`. -/
theorem frozenMlp_thetaDDaggerMlp (ιE : d ↪ dIn) (ιD : d ↪ dOut) (c : ∀ ℓ, d ↪ hid ℓ)
    (μ : ∀ ℓ, hid ℓ → ℝ) (lam : ℝ) (ℓ : Fin L) (n : d → ℝ) :
    frozenMlp (thetaDDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ lam) ℓ
      (Finset.univ.map (c ℓ)) n = lam • n :=
  frozenMlp_eq_smul_tdd2 ιE ιD c μ lam ℓ n

open Classical in
omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- The read column of the unit `c ℓ i` of `θ†` is the unit column `e_i`: its slope is `r_i`. -/
private theorem dot_daggerRead_emb_tdd2 (ιE : d ↪ dIn) (ιD : d ↪ dOut) (c : ∀ ℓ, d ↪ hid ℓ)
    (μ : ∀ ℓ, hid ℓ → ℝ) (ℓ : Fin L) (r : d → ℝ) (i : d) :
    r ⬝ᵥ ((thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).read ℓ)ᵀ (c ℓ i) = r i := by
  have h : ((thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).read ℓ)ᵀ (c ℓ i)
      = Pi.single i 1 := by
    funext k
    simp [thetaDaggerMlp, Matrix.transpose_apply, Pi.single_apply, (c ℓ).injective.eq_iff,
      eq_comm]
  rw [h, dotProduct_single, mul_one]

open Classical in
omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- The read column of a unit `j` of `θ†` outside the image of `c ℓ` is `−μ_j 𝟙`: its slope is
`−μ_j ∑_i r_i`. -/
private theorem dot_daggerRead_out_tdd2 (ιE : d ↪ dIn) (ιD : d ↪ dOut) (c : ∀ ℓ, d ↪ hid ℓ)
    (μ : ∀ ℓ, hid ℓ → ℝ) (ℓ : Fin L) (r : d → ℝ) {j : hid ℓ} (hj : j ∉ Set.range (c ℓ)) :
    r ⬝ᵥ ((thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).read ℓ)ᵀ j
      = -μ ℓ j * ∑ i, r i := by
  have h : ((thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).read ℓ)ᵀ j
      = fun _ => -μ ℓ j := by
    funext k
    simp only [thetaDaggerMlp, Matrix.transpose_apply, Matrix.of_apply]
    exact ite_eq_right hj
  rw [h, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- **The bounds on the slopes of `θ†` near `𝟙`:** for a row `r` with entries in `[1, 11/10]`
and numbers `μ` in `(1/(2d), 1/d)`, every squared slope `(r c_j)²` of `θ†` lies in
`(1/4, 121/100]`: it is `r_i²` or `(μ_j ∑ r)²`, with `1/2 < μ_j ∑ r < 11/10`. -/
private theorem slope_bounds_tdd2 [Nonempty d] (ιE : d ↪ dIn) (ιD : d ↪ dOut)
    (c : ∀ ℓ, d ↪ hid ℓ) {μ : ∀ ℓ, hid ℓ → ℝ}
    (hμ : ∀ ℓ, ∀ j ∉ Set.range (c ℓ),
      1 / (2 * (Fintype.card d : ℝ)) < μ ℓ j ∧ μ ℓ j < 1 / (Fintype.card d : ℝ))
    (ℓ : Fin L) (j : hid ℓ) (r : d → ℝ) (hr1 : ∀ i, 1 ≤ r i) (hr2 : ∀ i, r i ≤ 11 / 10) :
    1 / 4 < (r ⬝ᵥ ((thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).read ℓ)ᵀ j) ^ 2 ∧
      (r ⬝ᵥ ((thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).read ℓ)ᵀ j) ^ 2
        ≤ 121 / 100 := by
  by_cases hj : j ∈ Set.range (c ℓ)
  · -- a unit `c i`: the slope is `r_i ∈ [1, 11/10]`
    obtain ⟨i, rfl⟩ := hj
    rw [dot_daggerRead_emb_tdd2]
    have h1 := hr1 i
    have h2 := hr2 i
    constructor <;> nlinarith
  · -- another unit: the slope is `−μ_j ∑ r`, with `1/2 < μ_j ∑ r < 11/10`
    rw [dot_daggerRead_out_tdd2 ιE ιD c μ ℓ r hj]
    have hn : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
    have hsum1 : ∑ _i : d, (1 : ℝ) = Fintype.card d := by simp
    have hS1 : (Fintype.card d : ℝ) ≤ ∑ i, r i :=
      hsum1 ▸ Finset.sum_le_sum fun i _ => hr1 i
    have hS2 : ∑ i, r i ≤ 11 / 10 * (Fintype.card d : ℝ) := by
      rw [← hsum1, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by linarith [hr2 i]
    obtain ⟨hμ1, hμ2⟩ := hμ ℓ j hj
    have hμ1' : 1 < μ ℓ j * (2 * (Fintype.card d : ℝ)) := (div_lt_iff₀ (by positivity)).1 hμ1
    have hμ2' : μ ℓ j * (Fintype.card d : ℝ) < 1 := (lt_div_iff₀ hn).1 hμ2
    have hμ0 : 0 < μ ℓ j := lt_trans (by positivity) hμ1
    have hp1 : 1 / 2 < μ ℓ j * ∑ i, r i := by nlinarith
    have hp2 : μ ℓ j * ∑ i, r i < 11 / 10 := by nlinarith
    have hsq : (-μ ℓ j * ∑ i, r i) ^ 2 = (μ ℓ j * ∑ i, r i) ^ 2 := by ring
    rw [hsq]
    constructor <;> nlinarith

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- **The frozen ray of `θ‡`:** every row along it is a power of `lam` times the start. -/
private theorem frozenFrom_pow_tdd2 (ιE : d ↪ dIn) (ιD : d ↪ dOut) (c : ∀ ℓ, d ↪ hid ℓ)
    (μ : ∀ ℓ, hid ℓ → ℝ) (lam : ℝ) (k : Fin (L + 1)) (ξ : d → ℝ) (j : Fin (L + 1)) :
    ∃ m : ℕ, frozenFrom (thetaDDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ lam)
      (fun ℓ => Finset.univ.map (c ℓ)) k ξ j = lam ^ m • ξ := by
  induction j using Fin.induction with
  | zero => exact ⟨0, by rw [frozenFrom_zero, pow_zero, one_smul]⟩
  | succ ℓ ih =>
    obtain ⟨m, hm⟩ := ih
    rw [frozenFrom_succ]
    split_ifs
    · -- one more frozen block multiplies by `lam`
      exact ⟨m + 1, by rw [hm, frozenMlp_eq_smul_tdd2, smul_smul, pow_succ']⟩
    · exact ⟨0, by rw [pow_zero, one_smul]⟩

/-- A root of a nonconstant affine function `α + β ε` is `−α/β`. -/
private theorem eq_root_tdd2 {α β ε : ℝ} (h : α + β * ε = 0) (hne : α ≠ 0 ∨ β ≠ 0) :
    ε = -α / β := by
  have hβ : β ≠ 0 := by
    rintro rfl
    exact hne.elim (fun ha => ha (by simpa using h)) fun hb => hb rfl
  field_simp
  linarith

omit [Fintype dIn] [Fintype dOut] in
/-- **The rates at `θ‡` (proof of Lemma 2.2, the set `𝒪` is not empty):** for `lam = 3` and
distinct numbers `μ ℓ j` in `(1/(2d), 1/d)` for the units outside the image of `c ℓ`, every
block `k` has a matrix `Ξ` with its rows in the positive orthant, with (a) pairwise distinct
squared slopes `(Ξ_t c_j)²` over its rows and the hidden units of block `k`, and (b) each of them
smaller than the squared slope of every hidden unit of every block `ℓ > k` at the row that it
reads along the frozen ray from `g°_k(Ξ_{t'})`, for every row `t'`. -/
theorem exists_rates_thetaDDaggerMlp [Nonempty d] (ιE : d ↪ dIn) (ιD : d ↪ dOut)
    (c : ∀ ℓ, d ↪ hid ℓ) {μ : ∀ ℓ, hid ℓ → ℝ}
    (hμ : ∀ ℓ, ∀ j ∉ Set.range (c ℓ),
      1 / (2 * (Fintype.card d : ℝ)) < μ ℓ j ∧ μ ℓ j < 1 / (Fintype.card d : ℝ))
    (hμi : ∀ ℓ, Set.InjOn (μ ℓ) (Set.range (c ℓ))ᶜ) (k : Fin L) :
    ∃ Ξ : Matrix T d ℝ, (∀ t, Ξ t ∈ posOrthant d) ∧
      Function.Injective (fun i : T × hid k =>
        (Ξ i.1 ⬝ᵥ ((thetaDDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ 3).read k)ᵀ i.2) ^ 2) ∧
      ∀ (t t' : T) (j : hid k) (ℓ : Fin L), k.succ ≤ ℓ.castSucc → ∀ j' : hid ℓ,
        (Ξ t ⬝ᵥ ((thetaDDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ 3).read k)ᵀ j) ^ 2
          < (frozenFrom (thetaDDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ 3)
                (fun ℓ => Finset.univ.map (c ℓ)) k.succ
                (frozenMlp (thetaDDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ 3) k
                  (Finset.univ.map (c k)) (Ξ t')) ℓ.castSucc
              ⬝ᵥ ((thetaDDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ 3).read ℓ)ᵀ j') ^ 2 := by
  classical
  have hn : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  -- the read columns of block `k` of `θ†`, and the slopes at `𝟙` and at a direction `x`
  set col := fun j : hid k =>
    ((thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).read k)ᵀ j with hcol
  -- the direction `x_{ti} = e(t, i)`, an enumeration of `T × d` by `0, …, |T| |d| − 1`
  set x : T → d → ℝ := fun t i =>
    ((finProdFinEquiv (Fintype.equivFin T t, Fintype.equivFin d i) : ℕ) : ℝ) with hx
  have hx0 : ∀ t i, 0 ≤ x t i := fun t i => Nat.cast_nonneg _
  have hxN : ∀ t i, x t i < (Fintype.card T * Fintype.card d : ℕ) := fun t i =>
    Nat.cast_lt.2 (finProdFinEquiv (Fintype.equivFin T t, Fintype.equivFin d i)).isLt
  have hxinj : ∀ t t' i i', x t i = x t' i' → t = t' ∧ i = i' := by
    intro t t' i i' h
    have h' := finProdFinEquiv.injective (Fin.val_injective (Nat.cast_injective h))
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h'
    exact h'
  -- the row sums of `x` are `C + |d|² e_T(t)`, pairwise distinct
  have hXsum : ∀ t, ∑ i, x t i = ∑ i, ((Fintype.equivFin d i : ℕ) : ℝ)
      + (Fintype.card d : ℝ) * (Fintype.card d : ℝ) * ((Fintype.equivFin T t : ℕ) : ℝ) := by
    intro t
    simp only [hx, finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hXinj : ∀ t t', ∑ i, x t i = ∑ i, x t' i → t = t' := by
    intro t t' h
    rw [hXsum, hXsum, add_right_inj, mul_right_inj' (by positivity), Nat.cast_inj,
      Fin.val_inj] at h
    exact (Fintype.equivFin T).injective h
  -- the slopes along `Ξ_ε = 𝟙 + ε x` are affine in `ε`: `a_j + ε b_{tj}`
  set a := fun j : hid k => (fun _ : d => (1 : ℝ)) ⬝ᵥ col j with ha
  set b := fun (t : T) (j : hid k) => x t ⬝ᵥ col j with hb
  have hslope : ∀ (ε : ℝ) t j, (fun i => 1 + ε * x t i) ⬝ᵥ col j = a j + ε * b t j := by
    intro ε t j
    simp only [ha, hb, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  -- the values of `a` and `b`
  have ha_in : ∀ i, a (c k i) = 1 := fun i => by
    simp only [ha, hcol]; rw [dot_daggerRead_emb_tdd2]
  have hb_in : ∀ t i, b t (c k i) = x t i := fun t i => by
    simp only [hb, hcol]; rw [dot_daggerRead_emb_tdd2]
  have ha_out : ∀ j ∉ Set.range (c k), a j = -μ k j * Fintype.card d := fun j hj => by
    simp only [ha, hcol]; rw [dot_daggerRead_out_tdd2 ιE ιD c μ k _ hj]; simp
  have hb_out : ∀ t, ∀ j ∉ Set.range (c k), b t j = -μ k j * ∑ i, x t i := fun t j hj => by
    simp only [hb, hcol]; rw [dot_daggerRead_out_tdd2 ιE ιD c μ k _ hj]
  -- the sign `s = ±1` of a comparison of two slopes
  set sg := fun s : Bool => if s then (1 : ℝ) else -1 with hsg
  -- **no comparison of two slopes is identically zero in `ε`**
  have hnd : ∀ (p q : T × hid k) (s : Bool), p ≠ q →
      a p.2 - sg s * a q.2 ≠ 0 ∨ b p.1 p.2 - sg s * b q.1 q.2 ≠ 0 := by
    rintro ⟨t, j⟩ ⟨t', j'⟩ s hpq
    by_contra hcon
    simp only [not_or, not_not] at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply hpq
    have hμd : ∀ j ∉ Set.range (c k), 0 < μ k j * Fintype.card d ∧ μ k j * Fintype.card d < 1 :=
      fun j hj => by
        obtain ⟨hμ1, hμ2⟩ := hμ k j hj
        have hμ0 : 0 < μ k j := lt_trans (by positivity) hμ1
        exact ⟨by positivity, (lt_div_iff₀ hn).1 hμ2⟩
    by_cases hj : j ∈ Set.range (c k) <;> by_cases hj' : j' ∈ Set.range (c k)
    · -- two units `c i`, `c i'`: the sign is `+` and `x_{ti} = x_{t'i'}`
      obtain ⟨i, rfl⟩ := hj
      obtain ⟨i', rfl⟩ := hj'
      cases s
      · simp only [hsg, ha_in] at h1
        norm_num at h1
      · simp only [hsg, hb_in, ↓reduceIte, one_mul, sub_eq_zero] at h2
        obtain ⟨rfl, rfl⟩ := hxinj t t' i i' h2
        rfl
    · -- `c i` against an outside unit: `1 = ± μ d` is impossible
      obtain ⟨i, rfl⟩ := hj
      have := hμd j' hj'
      simp only [ha_in, ha_out j' hj'] at h1
      cases s <;> simp only [hsg] at h1 <;> norm_num at h1 <;> nlinarith
    · obtain ⟨i', rfl⟩ := hj'
      have := hμd j hj
      simp only [ha_in, ha_out j hj] at h1
      cases s <;> simp only [hsg] at h1 <;> norm_num at h1 <;> nlinarith
    · -- two outside units: the sign is `+`, `μ_j = μ_{j'}`, so `j = j'`, then the row sums
      have h3 := hμd j hj
      have h4 := hμd j' hj'
      rw [ha_out j hj, ha_out j' hj'] at h1
      cases s
      · simp only [hsg] at h1
        norm_num at h1
        nlinarith
      · simp only [hsg, ↓reduceIte, one_mul, sub_eq_zero] at h1
        have hjj : μ k j = μ k j' := mul_right_cancel₀ hn.ne' (by linarith)
        obtain rfl := hμi k hj hj' hjj
        simp only [hsg, ↓reduceIte, one_mul, sub_eq_zero, hb_out t j hj, hb_out t' j hj] at h2
        have hμ0 : μ k j ≠ 0 := fun h0 => by simp [h0] at h3
        obtain rfl := hXinj t t' (mul_left_cancel₀ (neg_ne_zero.2 hμ0) h2)
        rfl
  -- the finitely many bad values of `ε`
  set B : Finset ℝ := Finset.univ.image fun z : (T × hid k) × (T × hid k) × Bool =>
    -(a z.1.2 - sg z.2.2 * a z.2.1.2) / (b z.1.1 z.1.2 - sg z.2.2 * b z.2.1.1 z.2.1.2) with hB
  set N : ℝ := ((Fintype.card T * Fintype.card d : ℕ) : ℝ) with hN
  obtain ⟨ε, ⟨hε0, hε1⟩, hεB⟩ := (Set.Ioo_infinite
    (show (0 : ℝ) < 1 / (10 * (N + 1)) by positivity)).exists_notMem_finset B
  -- the entries of `Ξ_ε` lie in `[1, 11/10]`
  have hεx : ∀ t i, 0 ≤ ε * x t i ∧ ε * x t i ≤ 1 / 10 := by
    intro t i
    refine ⟨mul_nonneg hε0.le (hx0 t i), ?_⟩
    have h1 : ε * (N + 1) < 1 / 10 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 10 * (N + 1))] at hε1
      linarith
    have h2 : x t i ≤ N + 1 := by linarith [hxN t i]
    nlinarith
  refine ⟨fun t i => 1 + ε * x t i, fun t => mem_posOrthant.2 fun i => ?_, ?_, ?_⟩
  · linarith [(hεx t i).1]
  · -- (a): two equal squared slopes give a root `ε ∈ B` unless the units are the same
    rintro p q hpq
    simp only at hpq
    rw [dot_read_tdd2, dot_read_tdd2] at hpq
    have hpq2 : (3 * ((fun i => 1 + ε * x p.1 i) ⬝ᵥ col p.2)) ^ 2
        = (3 * ((fun i => 1 + ε * x q.1 i) ⬝ᵥ col q.2)) ^ 2 := hpq
    have hpq' : (a p.2 + ε * b p.1 p.2) ^ 2 = (a q.2 + ε * b q.1 q.2) ^ 2 := by
      rw [← hslope, ← hslope]
      rw [mul_pow, mul_pow] at hpq2
      linarith
    by_contra hne
    have hroot : ∀ s : Bool, (a p.2 - sg s * a q.2) + (b p.1 p.2 - sg s * b q.1 q.2) * ε = 0 →
        False := fun s hs =>
      hεB (Finset.mem_image.2 ⟨(p, q, s), Finset.mem_univ _,
        (eq_root_tdd2 hs (hnd p q s hne)).symm⟩)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hpq' with h | h
    · exact hroot true (by simp only [hsg, ↓reduceIte]; linarith)
    · exact hroot false (by simp only [hsg]; norm_num; linarith)
  · -- (b): block `k` has squared slopes `9 (Ξ_t c_j)² ≤ 9 · 121/100`, block `ℓ` at least
    -- `81 (Ξ_{t'} c'_{j'})² > 81/4`, since the row it reads is `3^{m+1} Ξ_{t'}`
    intro t t' j ℓ _ j'
    have hr1 : ∀ t i, 1 ≤ (fun t i => 1 + ε * x t i : Matrix T d ℝ) t i := fun t i => by
      simp only; linarith [(hεx t i).1]
    have hr2 : ∀ t i, (fun t i => 1 + ε * x t i : Matrix T d ℝ) t i ≤ 11 / 10 := fun t i => by
      simp only; linarith [(hεx t i).2]
    rw [frozenMlp_eq_smul_tdd2]
    obtain ⟨m, hm⟩ := frozenFrom_pow_tdd2 (T := T) (σ := σ) (χ := χ) ιE ιD c μ 3 k.succ
      ((3 : ℝ) • (fun t i => 1 + ε * x t i : Matrix T d ℝ) t') ℓ.castSucc
    rw [hm, dot_read_tdd2, dot_read_tdd2, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]
    have hu := (slope_bounds_tdd2 (T := T) (σ := σ) (χ := χ) ιE ιD c hμ k j _ (hr1 t)
      (hr2 t)).2
    have hv := (slope_bounds_tdd2 (T := T) (σ := σ) (χ := χ) ιE ιD c hμ ℓ j' _ (hr1 t')
      (hr2 t')).1
    have hP : (1 : ℝ) ≤ ((3 : ℝ) ^ m) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    set u := (fun t i => 1 + ε * x t i : Matrix T d ℝ) t ⬝ᵥ
      ((thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).read k)ᵀ j
    set v := (fun t i => 1 + ε * x t i : Matrix T d ℝ) t' ⬝ᵥ
      ((thetaDaggerMlp (T := T) (σ := σ) (χ := χ) ιE ιD c μ).read ℓ)ᵀ j'
    have hv' : v ^ 2 ≤ ((3 : ℝ) ^ m) ^ 2 * v ^ 2 := le_mul_of_one_le_left (sq_nonneg v) hP
    have e : (3 * (3 ^ m * (3 * v))) ^ 2 = 81 * (((3 : ℝ) ^ m) ^ 2 * v ^ 2) := by ring
    rw [e, mul_pow]
    nlinarith

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- **Admissible numbers `μ` exist:** for `d ≥ 1` and embeddings `c ℓ : d ↪ hid ℓ`, there are
numbers `μ ℓ j` in `(1/(2d), 1/d)`, distinct on the units outside the image of `c ℓ`. -/
theorem exists_mu_thetaDDaggerMlp [Nonempty d] (c : ∀ ℓ, d ↪ hid ℓ) :
    ∃ μ : ∀ ℓ, hid ℓ → ℝ,
      (∀ ℓ, ∀ j ∉ Set.range (c ℓ),
        1 / (2 * (Fintype.card d : ℝ)) < μ ℓ j ∧ μ ℓ j < 1 / (Fintype.card d : ℝ)) ∧
      ∀ ℓ, Set.InjOn (μ ℓ) (Set.range (c ℓ))ᶜ := by
  have hn : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  -- `μ ℓ j = (1 + (e j + 1) / (N + 1)) / (2 d)` with an enumeration `e : hid ℓ ≃ Fin N`
  refine ⟨fun ℓ j => (1 + ((Fintype.equivFin (hid ℓ) j : ℕ) + 1 : ℝ) /
      ((Fintype.card (hid ℓ) : ℝ) + 1)) / (2 * (Fintype.card d : ℝ)), fun ℓ j _ => ?_,
      fun ℓ => ?_⟩
  · -- `0 < (e j + 1) / (N + 1) < 1`
    have hN : ((Fintype.equivFin (hid ℓ) j : ℕ) : ℝ) + 1 ≤ Fintype.card (hid ℓ) := by
      exact_mod_cast (Fintype.equivFin (hid ℓ) j).isLt
    have h0 : (0 : ℝ) < (((Fintype.equivFin (hid ℓ) j : ℕ) : ℝ) + 1) /
        ((Fintype.card (hid ℓ) : ℝ) + 1) := by positivity
    have h1 : (((Fintype.equivFin (hid ℓ) j : ℕ) : ℝ) + 1) /
        ((Fintype.card (hid ℓ) : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    constructor
    · rw [div_lt_div_iff_of_pos_right (by positivity)]
      linarith
    · rw [div_lt_div_iff₀ (by positivity) hn]
      nlinarith
  · -- injective: `e` is, and so is the affine map
    intro j _ j' _ h
    have hpos : (0 : ℝ) < (Fintype.card (hid ℓ) : ℝ) + 1 := by positivity
    simp only at h
    rw [div_left_inj₀ (by positivity), add_right_inj, div_left_inj₀ hpos.ne', add_left_inj,
      Nat.cast_inj, Fin.val_inj] at h
    exact (Fintype.equivFin (hid ℓ)).injective h

end Skips
