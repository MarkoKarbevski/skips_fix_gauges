import Diffusion.Exact.FirstAux
import Diffusion.Exact.Later
import Diffusion.Exact.Timesteps

/-!
# Theorem 5: the first layer, the embeddings and the readout of the network

Paper, Appendix B.5, Steps 2 to 4, for the network Qwen-Image-2.1 at good weights `θ` and a
direction `η` along which the equation of the first layer holds (`FirstFlat`), at finitely many
timesteps `t j`.

* `FirstMoves`: the direction moves the scale and the gate of the attention layers and the scale of
  the readout by one rescaling each, the first attention layer by these rescalings and by symmetries
  of its heads, and the embeddings by the symmetries of Theorem 5.
* `first_scores`: "`κ_i = 0` for all `i`": in the first layer the score of a target token for a text
  token or for another target token moves as its score for itself.
* `first_rigid`: `FirstFlat` implies `FirstMoves`.
-/

namespace Diffusion.Qwen21.Design

open Matrix FirstAux
open scoped Matrix.Norms.Elementwise

variable {N : Design} [NeZero N.B]

/-- **What a direction does to the first layer, the embeddings and the readout:** the scale `s`, the
gate `g` and the scale `s''` move by the rescalings `l`, `κ` and `l₅` at all timesteps `t j`. -/
structure FirstMoves (θ η : N.Wts) {T : Type*} (t : T → ℝ) (l κ l₅ : Fin N.d → ℝ) : Prop where
  scale : ∀ j, modDir θ η 0 (t j) = l * Design.scale θ 0 (t j)
  gate : ∀ j, gatesDir θ η 1 (t j) = κ * gates θ 1 (t j)
  readout : ∀ j, modDir θ η 4 (t j) = l₅ * Design.scale θ 4 (t j)
  WQ : ∀ i, mWQ η 0 i = -(diagonal l * mWQ θ 0 i)
  WK : ∀ i, mWK η 0 i = -(diagonal l * mWK θ 0 i)
  WV_WO : ∀ i, ∃ X : Matrix N.Head N.Head ℝ, mWV η 0 i = mWV θ 0 i * X - diagonal l * mWV θ 0 i
    ∧ mWO η 0 i = -(X * mWO θ 0 i) - mWO θ 0 i * diagonal κ
  gains : GainsMove θ η 0
  E : mE η * centering (Fin N.d) = 0
  T₁ : diagonal (fun a => η (.gain a)) * mT₁ θ + diagonal (fun a => θ (.gain a)) * mT₁ η = 0
  T₂ : mT₂ η * centering (Fin N.d) = 0
  D : mD η = -(diagonal l₅ * mD θ)

variable {θ η : N.Wts} {Λ : Layout} {T : Type*} [Nontrivial T] {t : T → ℝ}

/-- **The equation of the first layer** at a target token `r` that gives the weights `ω₁`, `ω₂` to
two tokens `q₁`, `q₂` and the others to itself. -/
private theorem normFlat_wts (hN : N.InScope) {t : ℝ} (h : FirstFlat θ η Λ t)
    (u : Tokens N Λ.n) {r q₁ q₂ : Fin Λ.n} (hr : Λ.kind r = .target) (hrr : Λ.sees r r)
    (h₁ : Λ.sees r q₁) (h₂ : Λ.sees r q₂) (ω₁ ω₂ : Fin N.H → ℝ)
    {v v' : Fin Λ.n → Fin N.d → ℝ} (hv : v = attRead θ Λ t (rows θ Λ u))
    (hv' : v' = attReadDir θ η Λ t (rows θ Λ u) (rowsDir θ η Λ u))
    {z : Fin N.H → Fin Λ.n → ℝ} (hz : z = fun i q => scoreDir θ η Λ 0 i v v' r q) :
    NormFlat (N.d * N.ε) (readout θ (scale θ 4 t)) (readoutDir θ η t)
      (rows θ Λ u r ᵥ* centering (Fin N.d) + v r ᵥ* ∑ i, outAt θ t i
        + ∑ i, ω₁ i • ((v q₁ - v r) ᵥ* outAt θ t i)
        + ∑ i, ω₂ i • ((v q₂ - v r) ᵥ* outAt θ t i))
      (rowsDir θ η Λ u r ᵥ* centering (Fin N.d)
        + v' r ᵥ* ∑ i, outAt θ t i + v r ᵥ* ∑ i, outAtDir θ η t i
        + ∑ i, ω₁ i • ((v' q₁ - v' r) ᵥ* outAt θ t i + (v q₁ - v r) ᵥ* outAtDir θ η t i)
        + ∑ i, ω₂ i • ((v' q₂ - v' r) ᵥ* outAt θ t i + (v q₂ - v r) ᵥ* outAtDir θ η t i)
        + ∑ i, ((ω₁ i * (z i q₁ - (ω₁ i * z i q₁ + ω₂ i * z i q₂ + (1 - ω₁ i - ω₂ i) * z i r)))
              • ((v q₁ - v r) ᵥ* outAt θ t i)
            + (ω₂ i * (z i q₂ - (ω₁ i * z i q₁ + ω₂ i * z i q₂ + (1 - ω₁ i - ω₂ i) * z i r)))
              • ((v q₂ - v r) ᵥ* outAt θ t i))) := by
  obtain ⟨π, hπ, hπr⟩ := exists_isWeights Λ N.H r (p := fun i => wts r q₁ q₂ (ω₁ i) (ω₂ i))
    fun i => isWeights_wts hrr h₁ h₂ _ _
  have h3 := (outDir_eq_zero_iff θ η t hN.ε_pos (by have := hN.le_d; omega) _ _).1 (h u π r hr hπ)
  rw [state₁_wts θ Λ u t hr q₁ q₂ ω₁ ω₂ hπr, state₁Dir_wts θ η Λ u t hr q₁ q₂ ω₁ ω₂ hπr hv hv' hz,
    ← hv] at h3
  exact h3

omit [NeZero N.B] [Nontrivial T] in
/-- The modulations of good weights. -/
private theorem modsAt_eq (θ : N.Wts) (t : T → ℝ) : modsAt θ t 0 none = scale θ 0 0
    ∧ ∀ j, modsAt θ t 0 (some j) = scale θ 0 (t j) ∧ modsAt θ t 1 (some j) = gates θ 1 (t j)
      ∧ modsAt θ t 4 (some j) = scale θ 4 (t j) := by
  simp [modsAt, modAt]

/-- The target tokens of a rich layout are different. -/
private theorem rich_target_ne (R : Rich Λ) {a a' : Fin 3} (h : a' ≠ a) : R.r a' ≠ R.r a := by
  intro h1
  have h2 := congrArg Λ.pos h1
  have h3 := congrFun h2 1
  have h4 := congrFun h2 2
  fin_cases a <;> fin_cases a' <;> simp [R.pos_height, R.pos_width] at h h3 h4

/-- What the head `i` adds to the state of the token `r` for the token `q`, behind the readout. -/
private noncomputable def readHead (θ : N.Wts) (Λ : Layout) (t : ℝ) (r q : Fin Λ.n) (i : Fin N.H)
    (u : Tokens N Λ.n) : Fin N.dOut → ℝ :=
  ((attRead θ Λ t (rows θ Λ u) q - attRead θ Λ t (rows θ Λ u) r) ᵥ* outAt θ t i)
    ᵥ* readout θ (scale θ 4 t)

/-- This row is analytic in the inputs. -/
private theorem contDiff_readHead (hN : N.InScope) (θ : N.Wts) (t : ℝ) (r q : Fin Λ.n)
    (i : Fin N.H) : ContDiff ℝ ⊤ (readHead θ Λ t r q i) :=
  contDiff_vecMul_of (contDiff_vecMul_of ((contDiff_attRead θ hN Λ t q).sub
    (contDiff_attRead θ hN Λ t r)) fun _ _ => contDiff_const) fun _ _ => contDiff_const

/-- For a target token with the input zero it depends on the other token only. -/
private theorem readHead_of_zero {t : ℝ} {r : Fin Λ.n} (hr : Λ.kind r = .target) (q : Fin Λ.n)
    (i : Fin N.H) {u : Tokens N Λ.n} (hu : (u r).2 = 0) : readHead θ Λ t r q i u
      = (attRead θ Λ t (rows θ Λ u) q ᵥ* headGate θ 0 i (gates θ 1 t))
        ᵥ* readout θ (scale θ 4 t) := by
  have h1 : rows θ Λ u r = 0 := by
    rw [rows, hr, ite_eq_right (by decide), hu]
    exact zero_vecMul _
  have h2 : attRead θ Λ t (rows θ Λ u) r = 0 := by rw [attRead, h1, lnRow_zero, zero_mul]
  rw [readHead, h2, sub_zero, vecMul_vecMul, vecMul_vecMul, outAt_mul_readout]

omit [NeZero N.B] in
/-- What the first layer reads at a text token. -/
private theorem attRead_text {q : Fin Λ.n} (hq : Λ.kind q = .text) (t : ℝ) (u : Tokens N Λ.n) :
    attRead θ Λ t (rows θ Λ u) q = lnRow N.ε (textRow θ (u q).1) * scale θ 0 0 := by
  simp only [attRead, rows, time, hq, ite_true, reduceCtorEq, ite_false]

omit [NeZero N.B] in
/-- What the first layer reads at a target token. -/
private theorem attRead_target {q : Fin Λ.n} (hq : Λ.kind q = .target) (t : ℝ) (u : Tokens N Λ.n) :
    attRead θ Λ t (rows θ Λ u) q = lnRow N.ε (imageRow θ (u q).2) * scale θ 0 t := by
  simp only [attRead, rows, time, hq, ite_true, reduceCtorEq, ite_false]

/-- Independent rows stay independent, if both are multiplied by a positive number. -/
private theorem independent_smul {o : Type*} {A B : o → ℝ} (h : LinearIndependent ℝ ![A, B]) {c : ℝ}
    (hc : 0 < c) : LinearIndependent ℝ ![c • A, c • B] := by
  have h1 := h.units_smul ![Units.mk0 c hc.ne', Units.mk0 c hc.ne']
  convert h1 using 1
  funext x
  fin_cases x <;> simp [Units.smul_def]

omit [Nontrivial T] in
/-- **Some input of the text token** tells the head `i` from another head. -/
private theorem exists_independent_text (hN : N.InScope) (R : Rich Λ) (good : Good θ t) (j : T)
    (a : Fin 3) (k : Fin 2) (i : Fin N.H) : ∃ i', i ≠ i' ∧ ∃ u₀,
      LinearIndependent ℝ ![readHead θ Λ (t j) (R.r a) (R.s k) i u₀,
        readHead θ Λ (t j) (R.r a) (R.s k) i' u₀] := by
  obtain ⟨hm₀, hm⟩ := modsAt_eq θ t
  obtain ⟨hs, hg, hs''⟩ := hm j
  obtain ⟨i', hi', y, hy⟩ := good.text_pair j i
  rw [hm₀, hg, hs''] at hy
  -- the embedded rows of texts fill an open set
  obtain ⟨O, hO, hne, hO'⟩ := exists_open_text (θ := θ) hN good.T_onto good.T₂_unit
  let A : Fin N.H → (Fin N.d → ℝ) → Fin N.dOut → ℝ := fun i' c =>
    ((lnRow N.ε c * scale θ 0 0) ᵥ* headGate θ 0 i' (gates θ 1 (t j)))
      ᵥ* readout θ (scale θ 4 (t j))
  have hA : ∀ i', ContDiff ℝ ⊤ (A i') := fun i' =>
    contDiff_vecMul_of (contDiff_vecMul_of ((contDiff_lnRow_of hN.ε_pos contDiff_id).mul
      contDiff_const) fun _ _ => contDiff_const) fun _ _ => contDiff_const
  obtain ⟨c, hc, hyc⟩ := exists_lnRow_eq_smul hN.ε_pos y
  have hA0 : LinearIndependent ℝ ![A i y, A i' y] := by
    simp only [A, hyc, smul_mul_assoc, smul_vecMul]
    exact independent_smul hy hc
  obtain ⟨c₁, hc₁, h1⟩ := exists_independent_mem (hA i) (hA i') hA0 hO hne
  obtain ⟨e, rfl⟩ := hO' c₁ hc₁
  refine ⟨i', hi', fun _ => (e, 0), ?_⟩
  rw [readHead_of_zero (R.target a) _ _ rfl, readHead_of_zero (R.target a) _ _ rfl,
    attRead_text (R.text k)]
  exact h1

omit [Nontrivial T] in
/-- **Some input of another target token** tells the head `i` from another head. -/
private theorem exists_independent_target (hN : N.InScope) (R : Rich Λ) (good : Good θ t) (j : T)
    {a a' : Fin 3} (ha : a' ≠ a) (i : Fin N.H) : ∃ i', i ≠ i' ∧ ∃ u₀,
      LinearIndependent ℝ ![readHead θ Λ (t j) (R.r a) (R.r a') i u₀,
        readHead θ Λ (t j) (R.r a) (R.r a') i' u₀] := by
  obtain ⟨hs, hg, hs''⟩ := (modsAt_eq θ t).2 j
  obtain ⟨i', hi', w, hw⟩ := good.image_pair j i
  rw [hs, hg, hs''] at hw
  obtain ⟨c, hc, hwc⟩ := exists_lnRow_eq_smul hN.ε_pos (imageRow θ w)
  refine ⟨i', hi', fun p => (0, if p = R.r a then 0 else w), ?_⟩
  rw [readHead_of_zero (R.target a) _ _ (ite_eq_left rfl),
    readHead_of_zero (R.target a) _ _ (ite_eq_left rfl), attRead_target (R.target a')]
  simp only [ite_eq_right (rich_target_ne R ha), hwc, smul_mul_assoc, smul_vecMul]
  exact independent_smul hw hc

/-- **The equation of the first layer** at a target token `r` that gives the weights `ω` to the
token `q` and the others to itself. -/
private theorem normFlat_one (hN : N.InScope) {t : ℝ} (h : FirstFlat θ η Λ t)
    (u : Tokens N Λ.n) {r q : Fin Λ.n} (hr : Λ.kind r = .target) (hrr : Λ.sees r r)
    (hq : Λ.sees r q) (ω : Fin N.H → ℝ)
    {v v' : Fin Λ.n → Fin N.d → ℝ} (hv : v = attRead θ Λ t (rows θ Λ u))
    (hv' : v' = attReadDir θ η Λ t (rows θ Λ u) (rowsDir θ η Λ u)) :
    NormFlat (N.d * N.ε) (readout θ (scale θ 4 t)) (readoutDir θ η t)
      ((rows θ Λ u r ᵥ* centering (Fin N.d) + v r ᵥ* ∑ i, outAt θ t i)
        + ∑ i, ω i • ((v q - v r) ᵥ* outAt θ t i))
      ((rowsDir θ η Λ u r ᵥ* centering (Fin N.d)
        + v' r ᵥ* ∑ i, outAt θ t i + v r ᵥ* ∑ i, outAtDir θ η t i)
        + ∑ i, ω i • ((v' q - v' r) ᵥ* outAt θ t i + (v q - v r) ᵥ* outAtDir θ η t i)
        + ∑ i, (ω i * (1 - ω i) * (scoreDir θ η Λ 0 i v v' r q - scoreDir θ η Λ 0 i v v' r r))
              • ((v q - v r) ᵥ* outAt θ t i)) := by
  have h1 := normFlat_wts hN h u hr hrr hq hrr ω 0 hv hv' rfl
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, zero_mul, sub_zero] at h1
  have h2 : ∀ i, ω i * (scoreDir θ η Λ 0 i v v' r q - (ω i * scoreDir θ η Λ 0 i v v' r q
      + (1 - ω i) * scoreDir θ η Λ 0 i v v' r r)) = ω i * (1 - ω i)
        * (scoreDir θ η Λ 0 i v v' r q - scoreDir θ η Λ 0 i v v' r r) := fun i => by ring
  simp only [h2] at h1
  exact h1

set_option linter.unusedSectionVars false in
/-- **The scores of the first layer:** the score of the target token `R.r a` for a text token, and
for another target token, moves as its score for itself, for all inputs and all heads. -/
theorem first_scores (hN : N.InScope) (R : Rich Λ) (good : Good θ t) {j : T}
    (h : FirstFlat θ η Λ (t j)) (a : Fin 3) {q : Fin Λ.n}
    (hq : (∃ i, q = R.s i) ∨ ∃ a', a' ≠ a ∧ q = R.r a') (i : Fin N.H) (u : Tokens N Λ.n) :
    scoreDir θ η Λ 0 i (attRead θ Λ (t j) (rows θ Λ u))
        (attReadDir θ η Λ (t j) (rows θ Λ u) (rowsDir θ η Λ u)) (R.r a) q
      = scoreDir θ η Λ 0 i (attRead θ Λ (t j) (rows θ Λ u))
        (attReadDir θ η Λ (t j) (rows θ Λ u) (rowsDir θ η Λ u)) (R.r a) (R.r a) := by
  have hc : 0 < (N.d : ℝ) * N.ε :=
    mul_pos (Nat.cast_pos.2 (by have := hN.le_d; omega)) hN.ε_pos
  -- the target token sees the token `q`
  have hsees : Λ.sees (R.r a) q := by
    rcases hq with ⟨i, rfl⟩ | ⟨a', -, rfl⟩
    · exact R.sees_text a i
    · exact R.sees_target a a'
  -- some input at which the head `i` and another head add independent rows
  obtain ⟨i', hii', u₀, hu₀⟩ : ∃ i', i ≠ i' ∧ ∃ u₀, LinearIndependent ℝ
      ![readHead θ Λ (t j) (R.r a) q i u₀, readHead θ Λ (t j) (R.r a) q i' u₀] := by
    rcases hq with ⟨k, rfl⟩ | ⟨a', ha', rfl⟩
    · exact exists_independent_text hN R good j a k i
    · exact exists_independent_target hN R good j ha' i
  -- the identity theorem: it is enough to consider the inputs with independent rows
  have hκ := (contDiff_scoreDir θ η hN Λ (t j) i (R.r a) q).sub
    (contDiff_scoreDir θ η hN Λ (t j) i (R.r a) (R.r a))
  refine sub_eq_zero.1 (eq_zero_of_independent hκ (contDiff_readHead hN θ (t j) _ q i)
    (contDiff_readHead hN θ (t j) _ q i') hu₀ (fun u hu => ?_) u)
  exact score_eq_zero hc (fun ω => normFlat_one hN h u (R.target a) (R.sees_target a a) hsees ω
    rfl rfl) hii' hu

/-! ### The first layer at all timesteps -/

omit [NeZero N.B] in
/-- **The rows that the first layer reads at a text token** contain a nonempty relatively open
subset of the hyperplane of `1/s_0`. -/
private theorem exists_open_txtRead (hN : N.InScope) {θ : N.Wts}
    (h₁ : Function.Surjective fun u : Fin N.text → ℝ =>
      u ᵥ* (diagonal (fun a => θ (.gain a)) * mT₁ θ)) (h₂ : IsUnit (mT₂ θ))
    (hs : ∀ i, scale θ 0 0 i ≠ 0) :
    ∃ O : Set (hyper (scale θ 0 0)⁻¹), IsOpen O ∧ O.Nonempty ∧ ∀ z ∈ O, ∃ e, txtRead θ e = z := by
  have : Nonempty (Fin N.d) := ⟨⟨0, by have := hN.le_d; omega⟩⟩
  obtain ⟨O₀, hO₀, hne, h⟩ := exists_open_text hN h₁ h₂
  obtain ⟨O, hO, hne', h'⟩ := exists_open_hyper hN.ε_pos hs hO₀ hne
  refine ⟨O, hO, hne', fun z hz => ?_⟩
  obtain ⟨c, hc, hcz⟩ := h' z hz
  obtain ⟨e, rfl⟩ := h c hc
  exact ⟨e, hcz⟩

/-- **One rotation at the timestep `t j`,** `exists_rotation` for the first layer. -/
private theorem exists_rotation_first (hN : N.InScope) (R : Rich Λ) (good : Good θ t) {j : T}
    (h : FirstFlat θ η Λ (t j)) : ∃ Y : Matrix (Fin N.d) (Fin N.d) ℝ, Yᵀ = -Y
      ∧ centering (Fin N.d) * Y = Y
      ∧ readoutDir θ η (t j) = -(Y * readout θ (scale θ 4 (t j)))
      ∧ (∀ x, x ᵥ* mE η ᵥ* centering (Fin N.d)
          + imgReadDir θ η (t j) x ᵥ* ∑ i, outAt θ (t j) i
          + imgRead θ (t j) x ᵥ* ∑ i, outAtDir θ η (t j) i
        = (x ᵥ* mE θ ᵥ* centering (Fin N.d) + imgRead θ (t j) x ᵥ* ∑ i, outAt θ (t j) i) ᵥ* Y)
      ∧ ∀ x e i, (txtReadDir θ η e - imgReadDir θ η (t j) x) ᵥ* outAt θ (t j) i
          + (txtRead θ e - imgRead θ (t j) x) ᵥ* outAtDir θ η (t j) i
        = ((txtRead θ e - imgRead θ (t j) x) ᵥ* outAt θ (t j) i) ᵥ* Y := by
  obtain ⟨hm₀, hm⟩ := modsAt_eq θ t
  obtain ⟨hs, hg, hs''⟩ := hm j
  have hd : 0 < N.d := by have := hN.le_d; omega
  have hc : 0 < (N.d : ℝ) * N.ε := mul_pos (Nat.cast_pos.2 hd) hN.ε_pos
  have : Nontrivial (Fin N.H) := Fin.nontrivial_iff_two_le.2 hN.two_le_H
  obtain ⟨i₀⟩ : Nonempty (Fin N.H) := inferInstance
  have hs₀ : ∀ i, scale θ 0 0 i ≠ 0 := fun i => hm₀ ▸ good.mod_ne 0 none i
  have hg₀ : ∀ i, gates θ 1 (t j) i ≠ 0 := fun i => hg ▸ good.mod_ne 1 (some j) i
  -- the texts and the heads
  obtain ⟨O, hO, hne, hOb⟩ := exists_open_txtRead hN good.T_onto good.T₂_unit hs₀
  obtain ⟨U, hU, hU1⟩ := good.WV_unit
  obtain ⟨S, -, hS1⟩ := good.WO_unit
  have hV := exists_mem_hyper hU hU1 (u := (scale θ 0 0)⁻¹) (hm₀ ▸ good.inv_scale_heads)
  have hC : ∀ w : Fin N.d → ℝ, ∃ z : Fin N.H → Fin N.d → ℝ, (∀ i, z i ∈ hyper (scale θ 0 0)⁻¹)
      ∧ w ᵥ* centering (Fin N.d) = ∑ i, z i ᵥ* outAt θ (t j) i := exists_sum_outMat hV hS1 hg₀
  have hPP : ∀ A : Matrix (Fin N.d) (Fin N.dOut) ℝ,
      centering (Fin N.d) * (centering (Fin N.d) * A) = centering (Fin N.d) * A := fun A => by
    rw [← Matrix.mul_assoc, centering_mul_self]
  -- the readout sees the head `i₀`
  have hD : ∃ z ∈ hyper (scale θ 0 0)⁻¹,
      (z ᵥ* outAt θ (t j) i₀) ᵥ* readout θ (scale θ 4 (t j)) ≠ 0 := by
    have h1 := good.head_out j i₀
    rw [hg, hs''] at h1
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h1
    obtain ⟨z, hz, hzx⟩ := hV i₀ (Pi.single x 1)
    refine ⟨z, hz, fun h2 => hx ?_⟩
    rw [vecMul_vecMul, outAt_mul_readout, headGate] at h2
    simp only [Matrix.mul_assoc] at h2
    rw [← vecMul_vecMul, hzx, single_one_vecMul, ← Matrix.mul_assoc] at h2
    exact h2
  have hD0 : readout θ (scale θ 4 (t j)) ≠ 0 := by
    rintro h0
    obtain ⟨z, -, hz⟩ := hD
    exact hz (by rw [h0, vecMul_zero])
  -- the equation of the first layer for the two text tokens
  have key : ∀ x e₁ e₂ (ω₁ ω₂ : Fin N.H → ℝ), NormFlat (N.d * N.ε) (readout θ (scale θ 4 (t j)))
      (readoutDir θ η (t j))
      (x ᵥ* mE θ ᵥ* centering (Fin N.d) + imgRead θ (t j) x ᵥ* ∑ i, outAt θ (t j) i
        + ∑ i, ω₁ i • ((txtRead θ e₁ - imgRead θ (t j) x) ᵥ* outAt θ (t j) i)
        + ∑ i, ω₂ i • ((txtRead θ e₂ - imgRead θ (t j) x) ᵥ* outAt θ (t j) i))
      (x ᵥ* mE η ᵥ* centering (Fin N.d) + imgReadDir θ η (t j) x ᵥ* ∑ i, outAt θ (t j) i
          + imgRead θ (t j) x ᵥ* ∑ i, outAtDir θ η (t j) i
        + ∑ i, ω₁ i • ((txtReadDir θ η e₁ - imgReadDir θ η (t j) x) ᵥ* outAt θ (t j) i
          + (txtRead θ e₁ - imgRead θ (t j) x) ᵥ* outAtDir θ η (t j) i)
        + ∑ i, ω₂ i • ((txtReadDir θ η e₂ - imgReadDir θ η (t j) x) ᵥ* outAt θ (t j) i
          + (txtRead θ e₂ - imgRead θ (t j) x) ᵥ* outAtDir θ η (t j) i)) := by
    intro x e₁ e₂ ω₁ ω₂
    have hne : R.s 1 ≠ R.s 0 := by
      intro h1
      have h2 := R.pos_text 0
      rw [h1] at h2
      omega
    let u : Tokens N Λ.n := fun q => (if q = R.s 0 then e₁ else e₂, x)
    have h1 := normFlat_wts hN h u (R.target 0) (R.sees_target 0 0) (R.sees_text 0 0)
      (R.sees_text 0 1) ω₁ ω₂ rfl rfl rfl
    -- the scores move by the same number
    simp only [first_scores hN R good h 0 (Or.inl ⟨0, rfl⟩),
      first_scores hN R good h 0 (Or.inl ⟨1, rfl⟩)] at h1
    have h2 : ∀ a b c : ℝ, a * (c - (a * c + b * c + (1 - a - b) * c)) = 0 := fun a b c => by ring
    have h3 : ∀ a b c : ℝ, b * (c - (a * c + b * c + (1 - a - b) * c)) = 0 := fun a b c => by ring
    simp only [h2, h3, zero_smul, add_zero, Finset.sum_const_zero] at h1
    obtain ⟨e1, e2, e3, e4⟩ := reads_target (θ := θ) (η := η) (R.target 0) (t j) u
    obtain ⟨e5, e6⟩ := reads_text (θ := θ) (η := η) (R.text 0) (t j) u
    obtain ⟨e7, e8⟩ := reads_text (θ := θ) (η := η) (R.text 1) (t j) u
    rw [e1, e2, e3, e4, e5, e6, e7, e8] at h1
    simp only [u, ite_true, ite_eq_right hne] at h1
    exact h1
  obtain ⟨Y, hY, hPY, -, hDY, hα, hΔ⟩ := exists_rotation hc
    (fun x : Fin N.dIn → ℝ => x ᵥ* mE θ ᵥ* centering (Fin N.d))
    (fun x => x ᵥ* mE η ᵥ* centering (Fin N.d)) (imgRead θ (t j)) (imgReadDir θ η (t j))
    (txtRead θ) (txtReadDir θ η) (outAt θ (t j)) (outAtDir θ η (t j))
    (readout θ (scale θ 4 (t j))) (readoutDir θ η (t j))
    (fun x => vecMul_centering_centering _) (fun x => vecMul_centering_centering _)
    (fun i => by rw [outAt, outMat, Matrix.mul_assoc _ (centering _), centering_mul_self])
    (fun i => by
      rw [outAtDir, outMatDir, Matrix.add_mul, Matrix.mul_assoc _ (centering _), centering_mul_self,
        Matrix.mul_assoc _ (centering _), centering_mul_self])
    (by rw [readout, Matrix.mul_assoc, hPP]) (by rw [readoutDir, hPP]) hD0 key
    (fun x z => mem_span_heads_visible hO hne hOb hC hD (imgRead θ (t j) x) z)
    (mem_span_heads hO hne hOb hC)
  exact ⟨Y, hY, hPY, hDY, hα, hΔ⟩

/-- **The rescalings:** `exists_common` and `exists_rescaling` for the first layer. All rows that it
reads move by one rescaling `l`, and its gate by one rescaling `κ`. -/
private theorem exists_rescalings (hN : N.InScope) (R : Rich Λ) (good : Good θ t)
    (h : ∀ j, FirstFlat θ η Λ (t j)) : ∃ l κ : Fin N.d → ℝ, (∀ j, readoutDir θ η (t j) = 0)
      ∧ mE η * centering (Fin N.d) = 0
      ∧ (∀ j, modDir θ η 0 (t j) = l * scale θ 0 (t j))
      ∧ (∀ j, gatesDir θ η 1 (t j) = κ * gates θ 1 (t j))
      ∧ (∀ j x, imgReadDir θ η (t j) x = imgRead θ (t j) x * l)
      ∧ (∀ e, txtReadDir θ η e = txtRead θ e * l)
      ∧ ∀ i, mWV η 0 i * mWO θ 0 i + mWV θ 0 i * mWO η 0 i
        = -(diagonal l * (mWV θ 0 i * mWO θ 0 i)) - mWV θ 0 i * mWO θ 0 i * diagonal κ := by
  obtain ⟨hm₀, hm⟩ := modsAt_eq θ t
  have : Nontrivial (Fin N.H) := Fin.nontrivial_iff_two_le.2 hN.two_le_H
  have : Nontrivial (Fin N.d) := Fin.nontrivial_iff_two_le.2 (by have := hN.le_d; omega)
  have hs₀ : ∀ i, scale θ 0 0 i ≠ 0 := fun i => hm₀ ▸ good.mod_ne 0 none i
  have hg₀ : ∀ j i, gates θ 1 (t j) i ≠ 0 := fun j i => (hm j).2.1 ▸ good.mod_ne 1 (some j) i
  obtain ⟨O, hO, hne, hOb⟩ := exists_open_txtRead hN good.T_onto good.T₂_unit hs₀
  choose Y hY hPY hDY hα hΔ using fun j => exists_rotation_first hN R good (h j)
  -- all timesteps
  obtain ⟨M, κ, hY0, hE, hκ, ha, hb, hW⟩ := exists_common
    (by rw [Fintype.card_fin]; have := hN.le_d; omega) hY hPY hα hΔ good.WV_unit good.WO_unit
    (fun e => lnRow_mul_mem_hyper hN.ε_pos hs₀ (textRow θ e))
    (fun z hz => mem_span_sub hO hne hOb hz) (hm₀ ▸ good.inv_scale_heads) hg₀ (by
      obtain ⟨j₁, j₂, hj⟩ := exists_pair_ne T
      have h1 := good.inv_gate j₁ j₂ hj
      rw [(hm j₁).2.1, (hm j₂).2.1] at h1
      exact ⟨j₁, j₂, h1⟩)
    (fun j => by
      have h1 := good.gate_row j
      rw [(hm j).2.1] at h1
      exact h1)
    (by
      have h1 := good.gate_mono
      simp only [fun j => (hm j).2.1] at h1
      exact h1)
  -- the embedding moves by a constant row, so the normalized rows do not move
  have ha' : ∀ j x, imgReadDir θ η (t j) x
      = lnRow N.ε (x ᵥ* mE θ) * modDir θ η 0 (t j) := by
    intro j x
    rw [imgReadDir, lnDir_eq_zero hN.ε_pos _ (by rw [vecMul_vecMul, hE, vecMul_zero]), zero_mul,
      zero_add]
  -- the scale
  obtain ⟨l, rfl, hl⟩ := exists_rescaling (Z := mE θ * centering (Fin N.d))
    (s := fun j => scale θ 0 (t j)) (s' := fun j => modDir θ η 0 (t j)) (M := M) good.E_cols
    (by
      have h1 := good.scale_span
      simp only [fun j => (hm j).1] at h1
      exact h1)
    (fun j => by
      refine Matrix.ext_of_single_vecMul fun i => ?_
      set x : Fin N.dIn → ℝ := Pi.single i 1
      obtain ⟨c, hc, hx⟩ := exists_lnRow_eq_smul hN.ε_pos (x ᵥ* mE θ)
      have h1 := ha j x
      have h2 : ∀ y c : Fin N.d → ℝ, y * c = y ᵥ* diagonal c := fun y c =>
        funext fun k => (vecMul_diagonal _ _ _).symm
      rw [ha', imgRead, hx, smul_mul_assoc, smul_mul_assoc, smul_vecMul] at h1
      have h3 := smul_right_injective _ hc.ne' h1
      rw [h2, h2] at h3
      rw [vecMul_zero, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_sub, ← vecMul_vecMul _ _ M, h3,
        sub_self])
  have hdiag : ∀ y : Fin N.d → ℝ, y ᵥ* diagonal l = y * l := fun y =>
    funext fun k => vecMul_diagonal _ _ _
  refine ⟨l, κ, fun j => ?_, hE, hl, hκ, fun j x => (ha j x).trans (hdiag _),
    fun e => (hb e).trans (hdiag _), hW⟩
  rw [hDY, hY0, Matrix.zero_mul, neg_zero]

/-- **The readout:** one rescaling `l₅` moves the scale `s''` and the matrix `D`. -/
private theorem exists_readout_rescaling (hN : N.InScope) (good : Good θ t)
    (h : ∀ j, readoutDir θ η (t j) = 0) : ∃ l₅ : Fin N.d → ℝ,
      (∀ j, modDir θ η 4 (t j) = l₅ * scale θ 4 (t j)) ∧ mD η = -(diagonal l₅ * mD θ) := by
  have hm := fun j => ((modsAt_eq θ t).2 j).2.2
  have hs : ∀ j i, scale θ 4 (t j) i ≠ 0 := fun j i => hm j ▸ good.mod_ne 4 (some j) i
  have key : ∀ j₁ j₂, j₁ ≠ j₂ → ∃ l : Fin N.d → ℝ, modDir θ η 4 (t j₁) = l * scale θ 4 (t j₁)
      ∧ modDir θ η 4 (t j₂) = l * scale θ 4 (t j₂) ∧ mD η = -(diagonal l * mD θ) := by
    intro j₁ j₂ hj
    have hr := good.ratio 4 j₁ j₂ hj
    rw [hm, hm] at hr
    exact diagonals (by rw [Fintype.card_fin]; have := hN.le_d; omega) good.D_rows (hs j₁) (hs j₂)
      hr (h j₁) (h j₂)
  -- fix one timestep, and compare the others with it
  obtain ⟨j₀, j₁, hj⟩ := exists_pair_ne T
  obtain ⟨l₅, h₀, -, hD⟩ := key j₀ j₁ hj
  refine ⟨l₅, fun j => ?_, hD⟩
  by_cases hj₀ : j₀ = j
  · rw [← hj₀, h₀]
  · obtain ⟨l, h1, h2, -⟩ := key j₀ j hj₀
    have h3 : l = l₅ := funext fun i =>
      mul_right_cancel₀ (hs j₀ i) (congrFun (h1.symm.trans h₀) i)
    rw [h2, h3]

omit [NeZero N.B] in
/-- **The text projection:** if the rows that the first layer reads at the text tokens move by a
rescaling, the direction there is a symmetry. -/
private theorem text_flat (hN : N.InScope) {l : Fin N.d → ℝ}
    (h₁ : Function.Surjective fun u : Fin N.text → ℝ =>
      u ᵥ* (diagonal (fun a => θ (.gain a)) * mT₁ θ)) (h₂ : IsUnit (mT₂ θ))
    (h₃ : ∀ p : Fin N.d → ℝ, p ᵥ* mT₂ θ = 1 → ∀ j, p j ≠ 0) (hs : ∀ i, scale θ 0 0 i ≠ 0)
    (h : ∀ e, txtReadDir θ η e = txtRead θ e * l) :
    diagonal (fun a => η (.gain a)) * mT₁ θ + diagonal (fun a => θ (.gain a)) * mT₁ η = 0
      ∧ mT₂ η * centering (Fin N.d) = 0 := by
  have hd : 0 < N.d := by have := hN.le_d; omega
  have hdR : (0 : ℝ) < N.d := Nat.cast_pos.2 hd
  have hc : 0 < (N.d : ℝ) * N.ε := mul_pos hdR hN.ε_pos
  -- the rows `u` in the ball `‖u‖² < d_text`
  let O : Set (Fin N.text → ℝ) := {u | u ⬝ᵥ u < (Fintype.card (Fin N.text) : ℝ)}
  have hO : IsOpen O := isOpen_lt (by simp only [dotProduct]; fun_prop) continuous_const
  have hne : O.Nonempty := ⟨0, by
    show (0 : Fin N.text → ℝ) ⬝ᵥ 0 < _
    rw [zero_dotProduct, Fintype.card_fin]
    exact Nat.cast_pos.2 (hd.trans_le hN.d_le_text)⟩
  refine (text_rigid hN.act (by rw [Fintype.card_fin]; have := hN.le_d; omega) hc h₁ h₂ h₃ hO hne
    (θ := l - modDir θ η 0 0 * (scale θ 0 0)⁻¹) fun u hu y y' hy hy' => ?_).2
  -- the text `e` whose normalized row is `u`
  set e := invFactor N.εt u • u with he
  have hu' : Skips.rmsRow N.εt e = u := rmsRow_invFactor hN.εt_pos hu
  have hdiag : ∀ (u : Fin N.text → ℝ) (c : Fin N.text → ℝ) (A : Matrix (Fin N.text) (Fin N.d) ℝ),
      u ᵥ* (diagonal c * A) = (u * c) ᵥ* A := fun u c A => by
    rw [← vecMul_vecMul]
    congr 1
    exact funext fun k => vecMul_diagonal _ _ _
  have hy1 : textRow θ e ᵥ* centering (Fin N.d) = y := by
    rw [hy, hdiag, ← hu']
    rfl
  have hy2 : textRowDir θ η e ᵥ* centering (Fin N.d) = y' := by
    rw [hy', vecMul_add, hdiag, hdiag, hdiag, ← hu']
    rfl
  -- divide the hypothesis by the scale
  have h1 : lnDir N.ε (textRow θ e) (textRowDir θ η e)
      = lnRow N.ε (textRow θ e) * (l - modDir θ η 0 0 * (scale θ 0 0)⁻¹) := by
    funext i
    have h2 := congrFun (h e) i
    simp only [txtReadDir, txtRead, Pi.add_apply, Pi.mul_apply] at h2
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.inv_apply]
    have h3 := hs i
    field_simp
    linear_combination h2
  -- the closed form of the derivative
  have hn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hq : 0 < y ⬝ᵥ y / (N.d : ℝ) + N.ε := add_pos_of_nonneg_of_pos (by positivity) hN.ε_pos
  rw [lnDir_eq hN.ε_pos, lnRow_eq_centering, Skips.rmsRow, hy1, hy2, Fintype.card_fin,
    smul_mul_assoc] at h1
  have h2 := smul_right_injective _ (inv_pos.2 (Real.sqrt_pos.2 hq)).ne' h1
  have h3 : y ⬝ᵥ y + N.d * N.ε = N.d * (y ⬝ᵥ y / (N.d : ℝ) + N.ε) := by field_simp
  have h4 : (N.d * (y ⬝ᵥ y / (N.d : ℝ) + N.ε)) * (y ⬝ᵥ y' / N.d / (y ⬝ᵥ y / (N.d : ℝ) + N.ε))
      = y ⬝ᵥ y' := by
    have := hq.ne'
    field_simp
  rw [h3, ← h2]
  simp only [smul_sub, smul_smul, h4]

/-- **The rows** `(w E P) ⊙ s` that the first layer reads at a target token, up to a factor. -/
private noncomputable def readSpace (θ : N.Wts) (t : ℝ) : Submodule ℝ (Fin N.d → ℝ) :=
  LinearMap.range (vecMulLinear (mE θ * centering (Fin N.d) * diagonal (scale θ 0 t)))

omit [NeZero N.B] in
/-- The rows in this subspace. -/
private theorem mem_readSpace {t : ℝ} {a : Fin N.d → ℝ} : a ∈ readSpace θ t ↔
    ∃ w : Fin N.dIn → ℝ, w ᵥ* mE θ ᵥ* centering (Fin N.d) * scale θ 0 t = a := by
  have h1 : ∀ w : Fin N.dIn → ℝ, w ᵥ* (mE θ * centering (Fin N.d) * diagonal (scale θ 0 t))
      = w ᵥ* mE θ ᵥ* centering (Fin N.d) * scale θ 0 t := fun w => by
    rw [← vecMul_vecMul, ← vecMul_vecMul]
    exact funext fun k => vecMul_diagonal _ _ _
  simp only [← h1]
  rfl

omit [NeZero N.B] in
/-- The small rows in this subspace are read at some input. -/
private theorem exists_imgRead (hN : N.InScope) {t : ℝ} (hs : ∀ i, scale θ 0 t i ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ readSpace θ t, ‖a‖ < r → ∃ x, imgRead θ t x = a := by
  have : Nonempty (Fin N.d) := ⟨⟨0, by have := hN.le_d; omega⟩⟩
  obtain ⟨r, hr, h⟩ := exists_radius hN.ε_pos hs
  refine ⟨r, hr, fun a ha har => ?_⟩
  obtain ⟨w, rfl⟩ := mem_readSpace.1 ha
  obtain ⟨c, hc⟩ := h _ har
  refine ⟨c • w, ?_⟩
  rw [imgRead, lnRow_eq_centering, smul_vecMul, smul_vecMul, hc]

/-- The weights in the score of the head `i` of the first layer, and the direction there that
accounts for the rescaling `l` of the rows. -/
private def scoreDirWts (θ η : N.Wts) (l : Fin N.d → ℝ) (i : Fin N.H) :
    ScoreWts (Fin N.d) N.Head :=
  (((scoreWts η 0 i).1.1 + diagonal l * (scoreWts θ 0 i).1.1,
    (scoreWts η 0 i).1.2 + diagonal l * (scoreWts θ 0 i).1.2), (scoreWts η 0 i).2)

/-- **The scores of the first layer** for fixed rows, along the direction that accounts for the
rescaling: the score for the token `q` moves as the score of the token for itself. -/
private theorem scores_eq (hN : N.InScope) (R : Rich Λ) (good : Good θ t) {j : T}
    (h : FirstFlat θ η Λ (t j)) {l : Fin N.d → ℝ}
    (ha : ∀ x, imgReadDir θ η (t j) x = imgRead θ (t j) x * l)
    (hb : ∀ e, txtReadDir θ η e = txtRead θ e * l) (a : Fin 3) {q : Fin Λ.n}
    (hq : (∃ i, q = R.s i) ∨ ∃ a', a' ≠ a ∧ q = R.r a') (i : Fin N.H) (u : Tokens N Λ.n) :
    fderiv ℝ (fun w => qkScore N.εq (rotPlanes (angles N.axis N.freq (Λ.pos q - Λ.pos (R.r a)))) w
        (attRead θ Λ (t j) (rows θ Λ u) (R.r a)) (attRead θ Λ (t j) (rows θ Λ u) q))
        (scoreWts θ 0 i) (scoreDirWts θ η l i)
      = fderiv ℝ (fun w => qkScore N.εq
        (rotPlanes (angles N.axis N.freq (Λ.pos (R.r a) - Λ.pos (R.r a)))) w
        (attRead θ Λ (t j) (rows θ Λ u) (R.r a)) (attRead θ Λ (t j) (rows θ Λ u) (R.r a)))
        (scoreWts θ 0 i) (scoreDirWts θ η l i) := by
  have hp : Real.sqrt (2 * N.p : ℕ) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.2 (by have := hN.p_pos; omega))).ne'
  -- the rows move by the rescaling
  have hr : ∀ a', attReadDir θ η Λ (t j) (rows θ Λ u) (rowsDir θ η Λ u) (R.r a')
      = attRead θ Λ (t j) (rows θ Λ u) (R.r a') * l := fun a' => by
    obtain ⟨-, -, e1, e2⟩ := reads_target (θ := θ) (η := η) (R.target a') (t j) u
    rw [e1, e2, ha]
  have hq' : attReadDir θ η Λ (t j) (rows θ Λ u) (rowsDir θ η Λ u) q
      = attRead θ Λ (t j) (rows θ Λ u) q * l := by
    rcases hq with ⟨k, rfl⟩ | ⟨a', -, rfl⟩
    · obtain ⟨e1, e2⟩ := reads_text (θ := θ) (η := η) (R.text k) (t j) u
      rw [e1, e2, hb]
    · exact hr a'
  have h1 := (div_left_inj₀ hp).1 (first_scores hN R good h a hq i u)
  rw [hr, hq', fderiv_qkScore_rescaled hN.εq_pos, fderiv_qkScore_rescaled hN.εq_pos] at h1
  exact h1

/-- **Queries, keys and gains of the first layer.** -/
private theorem first_queries (hN : N.InScope) (R : Rich Λ) (good : Good θ t)
    (h : ∀ j, FirstFlat θ η Λ (t j)) {l : Fin N.d → ℝ}
    (ha : ∀ j x, imgReadDir θ η (t j) x = imgRead θ (t j) x * l)
    (hb : ∀ e, txtReadDir θ η e = txtRead θ e * l) (i : Fin N.H) :
    mWQ η 0 i = -(diagonal l * mWQ θ 0 i) ∧ mWK η 0 i = -(diagonal l * mWK θ 0 i)
      ∧ GainsMove θ η 0 := by
  obtain ⟨hm₀, hm⟩ := modsAt_eq θ t
  have hs₀ : ∀ i, scale θ 0 0 i ≠ 0 := fun i => hm₀ ▸ good.mod_ne 0 none i
  have hs : ∀ j i, scale θ 0 (t j) i ≠ 0 := fun j i => (hm j).1 ▸ good.mod_ne 0 (some j) i
  obtain ⟨O, hO, hne, hOb⟩ := exists_open_txtRead hN good.T_onto good.T₂_unit hs₀
  have hne01 : R.r 0 ≠ R.r 1 := rich_target_ne R (by decide)
  -- the scores for the text tokens do not move
  have htext : ∀ j, ∀ a ∈ readSpace θ (t j), ∀ b ∈ hyper (scale θ 0 0)⁻¹, ∀ a' k,
      fderiv ℝ (fun w => qkScore N.εq
        (rotPlanes (angles N.axis N.freq (Λ.pos (R.s k) - Λ.pos (R.r a')))) w a b)
        (scoreWts θ 0 i) (scoreDirWts θ η l i) = 0 := by
    intro j a haV b hbB a' k
    obtain ⟨r, hr, hrx⟩ := exists_imgRead (θ := θ) hN (hs j)
    refine (scores_of_self hN.εq_pos _
      (rotPlanes (angles N.axis N.freq (Λ.pos (R.r a') - Λ.pos (R.r a')))) (scoreWts θ 0 i)
      (scoreDirWts θ η l i) (readSpace θ (t j)) (hyper (scale θ 0 0)⁻¹) hr hO hne
      fun a ha' har b hbO => ?_).1 a haV b hbB
    obtain ⟨x, rfl⟩ := hrx a ha' har
    obtain ⟨e, he⟩ := hOb b hbO
    have h1 := scores_eq hN R good (h j) (ha j) hb a' (Or.inl ⟨k, rfl⟩) i fun _ => (e, x)
    rw [(reads_target (θ := θ) (η := η) (R.target a') (t j) _).2.2.1,
      (reads_text (θ := θ) (η := η) (R.text k) (t j) _).1] at h1
    rw [← he]
    exact h1
  -- the scores for another target token do not move
  have htarget : ∀ j, ∀ a ∈ readSpace θ (t j), ∀ b ∈ readSpace θ (t j),
      fderiv ℝ (fun w => qkScore N.εq
        (rotPlanes (angles N.axis N.freq (Λ.pos (R.r 1) - Λ.pos (R.r 0)))) w a b)
        (scoreWts θ 0 i) (scoreDirWts θ η l i) = 0 := by
    intro j a haV b hbB
    obtain ⟨r, hr, hrx⟩ := exists_imgRead (θ := θ) hN (hs j)
    refine (scores_of_self hN.εq_pos _
      (rotPlanes (angles N.axis N.freq (Λ.pos (R.r 0) - Λ.pos (R.r 0)))) (scoreWts θ 0 i)
      (scoreDirWts θ η l i) (readSpace θ (t j)) (readSpace θ (t j)) hr
      (O := Metric.ball 0 r) Metric.isOpen_ball ⟨0, Metric.mem_ball_self hr⟩
      fun a ha' har b hbO => ?_).1 a haV b hbB
    obtain ⟨x, rfl⟩ := hrx a ha' har
    obtain ⟨x', hx'⟩ := hrx b b.2 (by simpa using hbO)
    have h1 := scores_eq hN R good (h j) (ha j) hb 0 (Or.inr ⟨1, by decide, rfl⟩) i
      fun q => (0, if q = R.r 0 then x else x')
    rw [(reads_target (θ := θ) (η := η) (R.target 0) (t j) _).2.2.1,
      (reads_target (θ := θ) (η := η) (R.target 1) (t j) _).2.2.1] at h1
    simp only [ite_true, ite_eq_right hne01.symm] at h1
    rw [← hx']
    exact h1
  -- the rows that are read at the target tokens span everything
  have hspan : sSup (Set.range fun j => readSpace θ (t j)) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    -- the functional is the product with a column
    have hfc : ∀ y : Fin N.d → ℝ, y ⬝ᵥ (fun i => f (Pi.single i 1)) = f y := fun y => by
      conv_rhs => rw [← Finset.univ_sum_single y, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    have h1 := good.read_span (fun i => f (Pi.single i 1)) fun j w => by
      rw [(hm j).1, hfc]
      exact hle (Submodule.mem_sSup_of_mem (Set.mem_range_self j) (mem_readSpace.2 ⟨w, rfl⟩))
    refine hf (LinearMap.ext fun y => ?_)
    rw [← hfc, h1, dotProduct_zero]
    rfl
  -- Lemma 8
  obtain ⟨h1, h2, α, hα⟩ := scores hN.εq_pos hspan (hyper (scale θ 0 0)⁻¹)
    (separatesPlanes_rich hN R) (scoreWts θ 0 i) (scoreDirWts θ η l i)
    (by
      rintro _ ⟨j, rfl⟩ a haV b hbB _ ⟨a', k, rfl⟩
      exact htext j a haV b hbB a' k)
    (Or.inr ⟨⟨(scale θ 0 0)⁻¹, fun h0 => by
        have h1 := congrFun h0 ⟨0, by have := hN.le_d; omega⟩
        exact inv_ne_zero (hs₀ _) h1, fun b => mem_hyper⟩,
      angles N.axis N.freq (Λ.pos (R.r 1) - Λ.pos (R.r 0)), by
        rintro _ ⟨j, rfl⟩ a haV
        obtain ⟨w, hw⟩ := good.read_out j
        rw [(hm j).1, hm₀] at hw
        exact ⟨_, fun h0 => hw (mem_hyper.1 h0), fun y => htarget j a haV _
          (Submodule.smul_mem _ y (mem_readSpace.2 ⟨w, rfl⟩))⟩⟩)
    (good.WQ_rank 0 i)
    (fun k => by
      obtain ⟨y, hy, hyk⟩ := good.WK_onto 0 i k
      rw [hm₀] at hy
      exact ⟨y, mem_hyper.2 hy, hyk⟩)
    (good.gQ_ne 0) (good.gK_ne 0) (good.gK_sq 0)
    (fun ξ hξ => good.read_diag i ξ fun j w => by
      rw [(hm j).1]
      exact hξ _ ⟨j, rfl⟩ _ (mem_readSpace.2 ⟨w, rfl⟩))
  exact ⟨eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2, α, hα⟩

/-- **The first layer is rigid** up to the listed symmetries and rescalings. -/
theorem first_rigid (hN : N.InScope) (R : Rich Λ) (good : Good θ t)
    (h : ∀ j, FirstFlat θ η Λ (t j)) : ∃ l κ l₅ : Fin N.d → ℝ, FirstMoves θ η t l κ l₅ := by
  -- Steps 2 and 3 and the scale: the rows and the gate move by rescalings
  obtain ⟨l, κ, hD, hE, hl, hκ, ha, hb, hW⟩ := exists_rescalings hN R good h
  -- the readout
  obtain ⟨l₅, hl₅, hD'⟩ := exists_readout_rescaling hN good hD
  -- the text projection
  obtain ⟨hT₁, hT₂⟩ := text_flat hN good.T_onto good.T₂_unit good.T₂_row
    (fun i => (modsAt_eq θ t).1 ▸ good.mod_ne 0 none i) hb
  -- queries, keys and gains; values and outputs
  have hq := first_queries hN R good h ha hb
  exact ⟨l, κ, l₅,
    { scale := hl
      gate := hκ
      readout := hl₅
      WQ := fun i => (hq i).1
      WK := fun i => (hq i).2.1
      WV_WO := fun i => exists_head_symmetry (good.WV_inj 0 i) (good.WO_surj 0 i) (hW i)
      gains := (hq ⟨0, by have := hN.two_le_H; omega⟩).2.2
      E := hE
      T₁ := hT₁
      T₂ := hT₂
      D := hD' }⟩

end Diffusion.Qwen21.Design
