import NanoRecord.Lemmas.Signs
import SkipsLean.Generic.AnalyticZeroSet

/-!
# Rows with signs, part (iv): two sign rows at one point

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix C, Lemma
"Rows with signs", part (iv).

"Let `k = 2`, let `s¹ ⊙ s²` have `n₊ ≥ 1` entries `+1` and `n₋ ≥ 1` entries `−1`, and let
`ρ₁, …, ρₙ ∈ ℝᵈ`. Let `𝒴` be the space of the antisymmetric `d × d` matrices `Y` with
`((ρ_r ⊙ s¹) Y) ⊙ s¹ = ((ρ_r ⊙ s²) Y) ⊙ s²` for all `r`, and `𝒴₀` the space of the
antisymmetric `Y` with `Y_ij = 0` for all `i, j` that are told apart. Then `𝒴₀ ⊆ 𝒴`, and for
almost all `(ρ₁, …, ρₙ)`: `dim 𝒴 − dim 𝒴₀ = max(n₊ − n, 0) · max(n₋ − n, 0)`."

The two sign rows are `s 0` and `s 1`, and the rows `ρ_r` are indexed by a finite type `r`.
"Almost all" is for the Lebesgue measure on the entries of the rows.

* `signsTwoY s ρ`: the space `𝒴`. `signsTwoY₀ s`: the space `𝒴₀`.
* `signsTwoY₀_le`: `𝒴₀ ⊆ 𝒴`.
* `ae_finrank_signsTwoY`: the dimension formula, with the differences of natural numbers cut
  off at zero. It is stated without the hypotheses `n₊ ≥ 1` and `n₋ ≥ 1` of the paper, which
  the proof does not use.
-/

namespace NanoRecord

open Matrix MeasureTheory

variable {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r]

/-- The space `𝒴`: the antisymmetric matrices `Y` with
`((ρ_a ⊙ s¹) Y) ⊙ s¹ = ((ρ_a ⊙ s²) Y) ⊙ s²` for all rows `ρ_a`. -/
def signsTwoY (s : Fin 2 → d → ℝ) (ρ : r → d → ℝ) : Submodule ℝ (Matrix d d ℝ) where
  carrier := {Y | Yᵀ = -Y ∧ ∀ a, ((ρ a * s 0) ᵥ* Y) * s 0 = ((ρ a * s 1) ᵥ* Y) * s 1}
  add_mem' := by
    rintro Y Z ⟨hY, hY'⟩ ⟨hZ, hZ'⟩
    refine ⟨by rw [transpose_add, hY, hZ, neg_add], fun a => ?_⟩
    rw [vecMul_add, vecMul_add, add_mul, add_mul, hY' a, hZ' a]
  zero_mem' := ⟨by simp, fun a => by simp⟩
  smul_mem' := by
    rintro c Y ⟨hY, hY'⟩
    refine ⟨by rw [transpose_smul, hY, smul_neg], fun a => ?_⟩
    rw [vecMul_smul, vecMul_smul, smul_mul_assoc, smul_mul_assoc, hY' a]

/-- The space `𝒴₀`: the antisymmetric matrices `Y` with `Y_ij = 0` for all `i, j` that are told
apart. -/
def signsTwoY₀ (s : Fin 2 → d → ℝ) : Submodule ℝ (Matrix d d ℝ) where
  carrier := {Y | Yᵀ = -Y ∧ ∀ i j, ToldApart s i j → Y i j = 0}
  add_mem' := by
    rintro Y Z ⟨hY, hY'⟩ ⟨hZ, hZ'⟩
    refine ⟨by rw [transpose_add, hY, hZ, neg_add], fun i j h => ?_⟩
    simp only [Matrix.add_apply, hY' i j h, hZ' i j h, add_zero]
  zero_mem' := ⟨by simp, fun i j _ => rfl⟩
  smul_mem' := by
    rintro c Y ⟨hY, hY'⟩
    refine ⟨by rw [transpose_smul, hY, smul_neg], fun i j h => ?_⟩
    simp only [Matrix.smul_apply, hY' i j h, smul_zero]

omit [Fintype d] [DecidableEq d] in
/-- Step 1 of the proof: if the rows are rows of signs, two channels are told apart if and only if
the products `σ = s¹ ⊙ s²` differ at them. -/
private theorem toldApart_iff {s : Fin 2 → d → ℝ} (hs : IsSigns s) (i j : d) :
    ToldApart s i j ↔ s 0 i * s 1 i ≠ s 0 j * s 1 j := by
  simp only [ToldApart, Fin.exists_fin_two]
  rcases hs 0 i with h0 | h0 <;> rcases hs 1 i with h1 | h1 <;>
    rcases hs 0 j with h2 | h2 <;> rcases hs 1 j with h3 | h3 <;>
    rw [h0, h1, h2, h3] <;> norm_num

omit [DecidableEq d] [Fintype r] in
/-- **Lemma "Rows with signs", (iv), the inclusion.** `𝒴₀ ⊆ 𝒴` for all rows `ρ`, also for rows
`s` that are not rows of signs. -/
theorem signsTwoY₀_le (s : Fin 2 → d → ℝ) (ρ : r → d → ℝ) :
    signsTwoY₀ s ≤ signsTwoY s ρ := by
  rintro Y ⟨hY, h0⟩
  refine ⟨hY, fun a => ?_⟩
  funext j
  simp only [Matrix.vecMul, dotProduct, Pi.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hij : ToldApart s i j
  · rw [h0 i j hij, mul_zero, mul_zero, zero_mul, zero_mul]
  · have h1 : s 0 i * s 0 j = s 1 i * s 1 j := by
      by_contra hne
      exact hij ⟨0, 1, hne⟩
    calc ρ a i * s 0 i * Y i j * s 0 j = ρ a i * Y i j * (s 0 i * s 0 j) := by ring
      _ = ρ a i * s 1 i * Y i j * s 1 j := by rw [h1]; ring

omit [DecidableEq d] [Fintype r] in
/-- Step 1 of the proof: the equations of `𝒴` in entries, with `w_a = ρ_a ⊙ s¹` and
`σ = s¹ ⊙ s²`. -/
private theorem mem_signsTwoY_iff {s : Fin 2 → d → ℝ} (hs : IsSigns s) (ρ : r → d → ℝ)
    (Y : Matrix d d ℝ) :
    Y ∈ signsTwoY s ρ ↔ Yᵀ = -Y ∧ ∀ a j,
      ∑ i, ρ a i * s 0 i * Y i j * (1 - s 0 i * s 1 i * (s 0 j * s 1 j)) = 0 := by
  have sq : ∀ c i, s c i * s c i = 1 := fun c i => by
    rcases hs c i with h | h <;> rw [h] <;> norm_num
  refine and_congr_right fun _ => forall_congr' fun a => ?_
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  have key : s 0 j * ((((ρ a * s 0) ᵥ* Y) * s 0) j - (((ρ a * s 1) ᵥ* Y) * s 1) j)
      = ∑ i, ρ a i * s 0 i * Y i j * (1 - s 0 i * s 1 i * (s 0 j * s 1 j)) := by
    simp only [Matrix.vecMul, dotProduct, Pi.mul_apply, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (ρ a i * s 0 i * Y i j) * sq 0 j
      + (ρ a i * s 1 i * Y i j * s 0 j * s 1 j) * sq 0 i
  have hne : s 0 j ≠ 0 := fun h => by simpa [h] using sq 0 j
  rw [← key, mul_eq_zero, or_iff_right hne, sub_eq_zero]

omit [DecidableEq d] in
/-- A sum with weights `2` on the indices with `p` and `0` on the others. -/
private theorem sum_weight (p : d → Prop) [DecidablePred p] (f g : d → ℝ)
    (h2 : ∀ i, p i → g i = 2) (h0 : ∀ i, ¬ p i → g i = 0) :
    ∑ i, f i * g i = 2 * ∑ i : {i // p i}, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype p (fun i => f i * g i), Finset.mul_sum]
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {i // ¬ p i}))
    fun i _ => by rw [h0 i i.2, mul_zero], add_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [h2 i i.2, mul_comm]

omit [DecidableEq d] [Fintype r] in
/-- Steps 1 and 3 of the proof: the equations of `𝒴` for the two blocks of `Y`. -/
private theorem mem_signsTwoY_iff_blocks {s : Fin 2 → d → ℝ} (hs : IsSigns s) (ρ : r → d → ℝ)
    (Y : Matrix d d ℝ) :
    Y ∈ signsTwoY s ρ ↔ Yᵀ = -Y ∧
      (∀ a j, s 0 j * s 1 j = -1 →
        ∑ i : {i // s 0 i * s 1 i = 1}, ρ a i * s 0 i * Y i j = 0) ∧
      (∀ a j, s 0 j * s 1 j = 1 →
        ∑ i : {i // s 0 i * s 1 i = -1}, ρ a i * s 0 i * Y i j = 0) := by
  have hσ : ∀ i, s 0 i * s 1 i = 1 ∨ s 0 i * s 1 i = -1 := fun i => by
    rcases hs 0 i with h | h <;> rcases hs 1 i with h' | h' <;> rw [h, h'] <;> norm_num
  have hm : ∀ a j, s 0 j * s 1 j = -1 →
      ∑ i, ρ a i * s 0 i * Y i j * (1 - s 0 i * s 1 i * (s 0 j * s 1 j))
        = 2 * ∑ i : {i // s 0 i * s 1 i = 1}, ρ a i * s 0 i * Y i j := fun a j hj =>
    sum_weight (fun i => s 0 i * s 1 i = 1) (fun i => ρ a i * s 0 i * Y i j) _
      (fun i hi => by rw [hi, hj]; norm_num)
      (fun i hi => by rw [(hσ i).resolve_left hi, hj]; norm_num)
  have hp : ∀ a j, s 0 j * s 1 j = 1 →
      ∑ i, ρ a i * s 0 i * Y i j * (1 - s 0 i * s 1 i * (s 0 j * s 1 j))
        = 2 * ∑ i : {i // s 0 i * s 1 i = -1}, ρ a i * s 0 i * Y i j := fun a j hj =>
    sum_weight (fun i => s 0 i * s 1 i = -1) (fun i => ρ a i * s 0 i * Y i j) _
      (fun i hi => by rw [hi, hj]; norm_num)
      (fun i hi => by rw [(hσ i).resolve_right hi, hj]; norm_num)
  rw [mem_signsTwoY_iff hs]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun a j hj => ?_, fun a j hj => ?_⟩, fun h a j => ?_⟩
  · have := h a j
    rw [hm a j hj] at this
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  · have := h a j
    rw [hp a j hj] at this
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  · rcases hσ j with hj | hj
    · rw [hp a j hj, h.2 a j hj, mul_zero]
    · rw [hm a j hj, h.1 a j hj, mul_zero]

/-- The space `𝒞` of Step 3: the matrices `C` with `A C = 0` and `C Bᵀ = 0`. -/
private def blockSpace {p m : Type*} [Fintype p] [Fintype m] (A : Matrix r p ℝ)
    (B : Matrix r m ℝ) : Submodule ℝ (Matrix p m ℝ) where
  carrier := {C | A * C = 0 ∧ C * Bᵀ = 0}
  add_mem' := by
    rintro C D ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [Matrix.mul_add, h1, h3, add_zero], by rw [Matrix.add_mul, h2, h4, add_zero]⟩
  zero_mem' := ⟨Matrix.mul_zero _, Matrix.zero_mul _⟩
  smul_mem' := by
    rintro c C ⟨h1, h2⟩
    exact ⟨by rw [Matrix.mul_smul, h1, smul_zero], by rw [Matrix.smul_mul, h2, smul_zero]⟩

/-- Step 4 of the proof: a matrix `C` with `A C = 0` and `C Bᵀ = 0` is a linear map from the
quotient by the row space of `B` to the kernel of `A`. -/
private theorem finrank_blockSpace {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (A : Matrix r p ℝ) (B : Matrix r m ℝ) :
    Module.finrank ℝ (blockSpace A B)
      = (Fintype.card p - A.rank) * (Fintype.card m - B.rank) := by
  classical
  let K : Submodule ℝ (p → ℝ) := LinearMap.ker A.mulVecLin
  let L : Submodule ℝ (m → ℝ) := LinearMap.range Bᵀ.mulVecLin
  let Ψ : (((m → ℝ) ⧸ L) →ₗ[ℝ] K) →ₗ[ℝ] Matrix p m ℝ :=
    { toFun := fun f => LinearMap.toMatrix' (K.subtype ∘ₗ f ∘ₗ L.mkQ)
      map_add' := fun f g => by
        rw [LinearMap.add_comp, LinearMap.comp_add, map_add]
      map_smul' := fun c f => by
        rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul, RingHom.id_apply] }
  have hΨ : ∀ f v, Ψ f *ᵥ v = (f (L.mkQ v) : p → ℝ) := fun f v =>
    LinearMap.toMatrix'_mulVec _ v
  have hinj : Function.Injective Ψ := by
    intro f g h
    refine LinearMap.ext fun q => Subtype.ext ?_
    obtain ⟨v, rfl⟩ := L.mkQ_surjective q
    rw [← hΨ, ← hΨ, h]
  have hrange : LinearMap.range Ψ = blockSpace A B := by
    ext C
    constructor
    · rintro ⟨f, rfl⟩
      constructor
      · refine Matrix.ext_of_mulVec_single fun i => ?_
        rw [← Matrix.mulVec_mulVec, hΨ, Matrix.zero_mulVec]
        exact LinearMap.mem_ker.mp (f _).2
      · refine Matrix.ext_of_mulVec_single fun i => ?_
        rw [← Matrix.mulVec_mulVec, hΨ, Matrix.zero_mulVec]
        have : L.mkQ (Bᵀ *ᵥ Pi.single i 1) = 0 :=
          (Submodule.Quotient.mk_eq_zero L).mpr ⟨Pi.single i 1, rfl⟩
        rw [this, map_zero]
        rfl
    · rintro ⟨h1, h2⟩
      have hK : ∀ v, C.mulVecLin v ∈ K := fun v => by
        change A *ᵥ (C *ᵥ v) = 0
        rw [Matrix.mulVec_mulVec, h1, Matrix.zero_mulVec]
      have hL : L ≤ LinearMap.ker (C.mulVecLin.codRestrict K hK) := by
        rintro _ ⟨u, rfl⟩
        refine LinearMap.mem_ker.mpr (Subtype.ext ?_)
        change C *ᵥ (Bᵀ *ᵥ u) = 0
        rw [Matrix.mulVec_mulVec, h2, Matrix.zero_mulVec]
      refine ⟨L.liftQ _ hL, Matrix.ext_of_mulVec_single fun i => ?_⟩
      rw [hΨ]
      rfl
  have hK : Module.finrank ℝ K = Fintype.card p - A.rank := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h
    change A.rank + Module.finrank ℝ K = _ at h
    omega
  have hL : Module.finrank ℝ ((m → ℝ) ⧸ L) = Fintype.card m - B.rank := by
    have h := Submodule.finrank_quotient_add_finrank L
    rw [Module.finrank_fintype_fun_eq_card] at h
    have h' : Module.finrank ℝ L = B.rank := by
      rw [← Matrix.rank_transpose B]
      rfl
    omega
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_linearMap, hK, hL, mul_comm]

omit [DecidableEq d] in
/-- Steps 5 and 6 of the proof: a matrix whose rows are parts of the rows `ρ_a`, with signs, has
the largest possible rank for almost all `ρ`. -/
private theorem ae_rank_part {q : Type*} [Fintype q] (t : d → ℝ) (ht : ∀ i, t i ≠ 0) (g : q → d)
    (hg : Function.Injective g) :
    ∀ᵐ ρ : r → d → ℝ, (Matrix.of fun a k => ρ a (g k) * t (g k)).rank
      = min (Fintype.card r) (Fintype.card q) := by
  classical
  -- every matrix occurs
  have hsurj : ∀ A : Matrix r q ℝ, ∃ ρ : r → d → ℝ,
      (Matrix.of fun a k => ρ a (g k) * t (g k)) = A := fun A => by
    refine ⟨fun a => Function.extend g (fun k => A a k / t (g k)) 0, ?_⟩
    ext a k
    change Function.extend g (fun k => A a k / t (g k)) 0 (g k) * t (g k) = A a k
    rw [hg.extend_apply, div_mul_cancel₀ _ (ht _)]
  -- the entries are analytic
  have hent : ∀ a k, AnalyticOnNhd ℝ (fun ρ : r → d → ℝ => ρ a (g k) * t (g k)) Set.univ :=
    fun a k => AnalyticOnNhd.mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) (g k)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : r => d → ℝ) a)).analyticOnNhd Set.univ)
      analyticOnNhd_const
  rcases le_total (Fintype.card r) (Fintype.card q) with hc | hc
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    obtain ⟨ρ₀, hρ₀⟩ := hsurj (Matrix.of fun a k => if e a = k then 1 else 0)
    have han : AnalyticOnNhd ℝ (fun ρ : r → d → ℝ =>
        ((Matrix.of fun a k => ρ a (g k) * t (g k)) *
          (Matrix.of fun a k => ρ a (g k) * t (g k))ᵀ).det) Set.univ := by
      simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
        (Finset.analyticOnNhd_fun_prod _ fun i _ =>
          Finset.analyticOnNhd_fun_sum _ fun k _ => (hent _ k).mul (hent _ k))
    have h1 : (Matrix.of fun a k => if e a = k then (1 : ℝ) else 0) *
        (Matrix.of fun a k => if e a = k then (1 : ℝ) else 0)ᵀ = (1 : Matrix r r ℝ) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.one_apply,
        e.injective.eq_iff]
      simp only [eq_comm]
    have hnull := Skips.measure_zeroSet_of_analytic volume han
      ⟨ρ₀, by rw [hρ₀, h1, Matrix.det_one]; exact one_ne_zero⟩
    have hae : ∀ᵐ ρ : r → d → ℝ, ((Matrix.of fun a k => ρ a (g k) * t (g k)) *
          (Matrix.of fun a k => ρ a (g k) * t (g k))ᵀ).det ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using hnull
    filter_upwards [hae] with ρ hρ
    rw [min_eq_left hc, ← Matrix.rank_self_mul_transpose]
    exact Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hρ))
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    obtain ⟨ρ₀, hρ₀⟩ := hsurj (Matrix.of fun a k => if e k = a then 1 else 0)
    have han : AnalyticOnNhd ℝ (fun ρ : r → d → ℝ =>
        ((Matrix.of fun a k => ρ a (g k) * t (g k))ᵀ *
          (Matrix.of fun a k => ρ a (g k) * t (g k))).det) Set.univ := by
      simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
        (Finset.analyticOnNhd_fun_prod _ fun i _ =>
          Finset.analyticOnNhd_fun_sum _ fun k _ => (hent k _).mul (hent k _))
    have h1 : (Matrix.of fun a k => if e k = a then (1 : ℝ) else 0)ᵀ *
        (Matrix.of fun a k => if e k = a then (1 : ℝ) else 0) = (1 : Matrix q q ℝ) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.one_apply,
        e.injective.eq_iff]
      simp only [eq_comm]
    have hnull := Skips.measure_zeroSet_of_analytic volume han
      ⟨ρ₀, by rw [hρ₀, h1, Matrix.det_one]; exact one_ne_zero⟩
    have hae : ∀ᵐ ρ : r → d → ℝ, ((Matrix.of fun a k => ρ a (g k) * t (g k))ᵀ *
          (Matrix.of fun a k => ρ a (g k) * t (g k))).det ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using hnull
    filter_upwards [hae] with ρ hρ
    rw [min_eq_right hc, ← Matrix.rank_transpose_mul_self]
    exact Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hρ))

omit [DecidableEq d] [Fintype r] in
/-- Steps 2 and 3 of the proof: `dim 𝒴 = dim 𝒴₀ + dim 𝒞`, for all rows `ρ`. -/
private theorem finrank_signsTwoY_eq {s : Fin 2 → d → ℝ} (hs : IsSigns s) (ρ : r → d → ℝ) :
    Module.finrank ℝ (signsTwoY s ρ) = Module.finrank ℝ (signsTwoY₀ s)
      + Module.finrank ℝ (blockSpace
        (Matrix.of fun a (k : {i // s 0 i * s 1 i = 1}) => ρ a k * s 0 k)
        (Matrix.of fun a (k : {i // s 0 i * s 1 i = -1}) => ρ a k * s 0 k)) := by
  have hσ : ∀ i, s 0 i * s 1 i = 1 ∨ s 0 i * s 1 i = -1 := fun i => by
    rcases hs 0 i with h | h <;> rcases hs 1 i with h' | h' <;> rw [h, h'] <;> norm_num
  have h11 : (1 : ℝ) ≠ -1 := by norm_num
  have h11' : (-1 : ℝ) ≠ 1 := by norm_num
  have hanti : ∀ {Y : Matrix d d ℝ}, Yᵀ = -Y → ∀ i j, Y j i = -Y i j := fun h i j =>
    congrFun (congrFun h i) j
  -- the block `C` of `Y`
  let Φ : signsTwoY s ρ →ₗ[ℝ] Matrix {i // s 0 i * s 1 i = 1} {i // s 0 i * s 1 i = -1} ℝ :=
    { toFun := fun Y => Y.1.submatrix Subtype.val Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : (LinearMap.ker Φ).map (signsTwoY s ρ).subtype = signsTwoY₀ s := by
    ext Y
    constructor
    · rintro ⟨⟨Z, hZ⟩, hZ0, rfl⟩
      have h0 : ∀ i j, s 0 i * s 1 i = 1 → s 0 j * s 1 j = -1 → Z i j = 0 := fun i j hi hj =>
        congrFun (congrFun (show Φ ⟨Z, hZ⟩ = 0 from hZ0) ⟨i, hi⟩) ⟨j, hj⟩
      refine ⟨hZ.1, fun i j hij => ?_⟩
      change Z i j = 0
      rw [toldApart_iff hs] at hij
      rcases hσ i with hi | hi <;> rcases hσ j with hj | hj
      · exact absurd (hi.trans hj.symm) hij
      · exact h0 i j hi hj
      · rw [hanti hZ.1 j i, h0 j i hj hi, neg_zero]
      · exact absurd (hi.trans hj.symm) hij
    · intro hY
      refine ⟨⟨Y, signsTwoY₀_le s ρ hY⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      ext i j
      refine hY.2 i j ((toldApart_iff hs _ _).mpr ?_)
      rw [i.2, j.2]
      exact h11
  have hrange : LinearMap.range Φ = blockSpace
      (Matrix.of fun a (k : {i // s 0 i * s 1 i = 1}) => ρ a k * s 0 k)
      (Matrix.of fun a (k : {i // s 0 i * s 1 i = -1}) => ρ a k * s 0 k) := by
    ext C
    constructor
    · rintro ⟨⟨Y, hY⟩, rfl⟩
      obtain ⟨hY1, hY2, hY3⟩ := (mem_signsTwoY_iff_blocks hs ρ Y).mp hY
      constructor
      · ext a j
        exact hY2 a j j.2
      · ext i a
        have h := hY3 a i i.2
        rw [Matrix.mul_apply, Matrix.zero_apply, ← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        change -(Y i k * (ρ a k * s 0 k)) = _
        rw [hanti hY1 i k]
        ring
    · rintro ⟨hC1, hC2⟩
      let Y : Matrix d d ℝ := fun i j =>
        if h : s 0 i * s 1 i = 1 ∧ s 0 j * s 1 j = -1 then C ⟨i, h.1⟩ ⟨j, h.2⟩
        else if h : s 0 j * s 1 j = 1 ∧ s 0 i * s 1 i = -1 then -C ⟨j, h.1⟩ ⟨i, h.2⟩ else 0
      have hpm : ∀ i j (hi : s 0 i * s 1 i = 1) (hj : s 0 j * s 1 j = -1),
          Y i j = C ⟨i, hi⟩ ⟨j, hj⟩ := fun i j hi hj => dite_eq_left ⟨hi, hj⟩
      have hmp : ∀ i j (hi : s 0 i * s 1 i = -1) (hj : s 0 j * s 1 j = 1),
          Y i j = -C ⟨j, hj⟩ ⟨i, hi⟩ := fun i j hi hj =>
        (dite_eq_right fun h => h11 (h.1.symm.trans hi)).trans (dite_eq_left ⟨hj, hi⟩)
      have hpp : ∀ i j (_ : s 0 i * s 1 i = 1) (_ : s 0 j * s 1 j = 1), Y i j = 0 :=
        fun i j hi hj => (dite_eq_right fun h => h11 (hj.symm.trans h.2)).trans
          (dite_eq_right fun h => h11 (hi.symm.trans h.2))
      have hmm : ∀ i j (_ : s 0 i * s 1 i = -1) (_ : s 0 j * s 1 j = -1), Y i j = 0 :=
        fun i j hi hj => (dite_eq_right fun h => h11 (h.1.symm.trans hi)).trans
          (dite_eq_right fun h => h11 (h.1.symm.trans hj))
      have hY : Y ∈ signsTwoY s ρ := by
        refine (mem_signsTwoY_iff_blocks hs ρ Y).mpr ⟨?_, fun a j hj => ?_, fun a j hj => ?_⟩
        · ext i j
          rw [Matrix.transpose_apply, Matrix.neg_apply]
          rcases hσ i with hi | hi <;> rcases hσ j with hj | hj
          · rw [hpp i j hi hj, hpp j i hj hi, neg_zero]
          · rw [hpm i j hi hj, hmp j i hj hi]
          · rw [hmp i j hi hj, hpm j i hj hi, neg_neg]
          · rw [hmm i j hi hj, hmm j i hj hi, neg_zero]
        · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (congrFun (congrFun hC1 a) ⟨j, hj⟩)
          rw [hpm i j i.2 hj]
          rfl
        · have h := congrFun (congrFun hC2 ⟨j, hj⟩) a
          rw [Matrix.mul_apply, Matrix.zero_apply] at h
          rw [← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hmp i j i.2 hj, Matrix.transpose_apply, Matrix.of_apply]
          ring
      refine ⟨⟨Y, hY⟩, ?_⟩
      ext i j
      exact hpm i j i.2 j.2
  have h := LinearMap.finrank_range_add_finrank_ker Φ
  rw [← h, hrange, ← hker, add_comm,
    LinearEquiv.finrank_eq (Submodule.equivSubtypeMap (signsTwoY s ρ) (LinearMap.ker Φ))]

/-- **Lemma "Rows with signs", (iv), the dimension.** Let `s¹ ⊙ s²` have `n₊` entries `+1` and
`n₋` entries `−1`. For almost all `n` rows `ρ`,
`dim 𝒴 = dim 𝒴₀ + max(n₊ − n, 0) · max(n₋ − n, 0)`. The proof does not use `n₊ ≥ 1` and
`n₋ ≥ 1`, which the lemma of the paper asks. -/
theorem ae_finrank_signsTwoY (s : Fin 2 → d → ℝ) (hs : IsSigns s) :
    ∀ᵐ ρ : r → d → ℝ, Module.finrank ℝ (signsTwoY s ρ)
      = Module.finrank ℝ (signsTwoY₀ s)
        + (Fintype.card {i // s 0 i * s 1 i = 1} - Fintype.card r)
          * (Fintype.card {i // s 0 i * s 1 i = -1} - Fintype.card r) := by
  have hne : ∀ i, s 0 i ≠ 0 := fun i => by
    rcases hs 0 i with h | h <;> rw [h] <;> norm_num
  filter_upwards [ae_rank_part (r := r) (s 0) hne
      (Subtype.val : {i // s 0 i * s 1 i = 1} → d) Subtype.val_injective,
    ae_rank_part (r := r) (s 0) hne
      (Subtype.val : {i // s 0 i * s 1 i = -1} → d) Subtype.val_injective] with ρ h1 h2
  have hsub : ∀ a b : ℕ, a - min b a = a - b := fun a b => by omega
  rw [finrank_signsTwoY_eq hs ρ, finrank_blockSpace, h1, h2, hsub, hsub]

end NanoRecord
