import NanoRecord.Model.Propagation

/-!
# The maps that rescale the n-gram table or a state of the stream keep the function

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Proposition 1
(Symmetries of the record model), first sentence, for the lines 12 and 14 to 17 of (S5) in
Appendix B. Line 12 divides the n-gram table by `κ`; the lines 14 to 17 multiply a state of the
stream by `κ` between two gains: `c³`, the states after the layers 6 and 8, and `c⁹`.

The numbers `κ` of the maps are nonzero real numbers, where the paper has `c > 0`.
-/

namespace NanoRecord

open Matrix Skips

variable {n : ℕ} {P pl hid V NB F cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs] [Fintype cg]
  (c : Consts n P pl V NB cs cg) (θ : Params P pl hid V NB F cs cg) (z : Fin n → V)

/-- The factors on the gains `r_m`, `p_m`: `k3, k6, k8, k9` in the layers 3, 6, 8, 9. -/
private def mFac (k3 k6 k8 k9 : ℝ) : Fin 11 → ℝ := ![1, 1, 1, k3, 1, 1, k6, 1, k8, k9, 1]

/-- The factors on the gains `r_a`: `1/k3, 1/k6, 1/k8` in the layers 4, 7, 9. -/
private noncomputable def aFac (k3 k6 k8 : ℝ) : Fin 11 → ℝ :=
  ![1, 1, 1, 1, k3⁻¹, 1, 1, k6⁻¹, 1, k8⁻¹, 1]

/-- The coefficients `μ` as a function of the input of their net. -/
private noncomputable def muFun (θ : Params P pl hid V NB F cs cg) (act : ℝ → ℝ)
    (x : Chan P pl → ℝ) : Fin 14 → ℝ :=
  (0.1 : ℝ) • (feats act θ.Amu x ᵥ* θ.Bmu + θ.bmu)

/-- The weights of the final mix as a function of the input of their net. -/
private noncomputable def nuFun (θ : Params P pl hid V NB F cs cg) (act : ℝ → ℝ)
    (x : Chan P pl → ℝ) (k : Fin 10) (g : Head P × Fin 2) : ℝ :=
  0.1 * ((feats act θ.Anu x ⬝ᵥ fun f => θ.Bnu f k + θ.Δ f k g) + θ.bnu k)

/-- `θ'` differs from `θ` only by factors which cancel: the n-gram table is divided by `b` and its
coefficients are multiplied by `b`, and the states `c³`, `h⁶`, `h⁸`, `c⁹` are multiplied by
`k3, k6, k8, k9` and divided by them where they are read. -/
private structure Rescaled (c : Consts n P pl V NB cs cg) (θ θ' : Params P pl hid V NB F cs cg)
    (b k3 k6 k8 k9 : ℝ) : Prop where
  E_eq : θ'.E = θ.E
  D_eq : θ'.D = θ.D
  B_eq : ∀ r, θ'.B r = b⁻¹ • θ.B r
  Ev1_eq : θ'.Ev1 = θ.Ev1
  Ev2_eq : θ'.Ev2 = θ.Ev2
  Ev8_eq : θ'.Ev8 = θ.Ev8
  Ev10_eq : θ'.Ev10 = θ.Ev10
  a0_eq : θ'.a0 = θ.a0
  a1_eq : θ'.a1 = θ.a1
  a2_eq : θ'.a2 = θ.a2
  a3_eq : θ'.a3 = θ.a3
  a5_eq : θ'.a5 = θ.a5
  a8_eq : θ'.a8 = θ.a8
  a10_eq : θ'.a10 = θ.a10
  Wr_eq : θ'.Wr = θ.Wr
  Ww_eq : θ'.Ww = θ.Ww
  lamS_eq : θ'.lamS = θ.lamS
  lamK_eq : θ'.lamK = θ.lamK
  ws_eq : θ'.ws = θ.ws
  Γs_eq : θ'.Γs = θ.Γs
  Γu_eq : θ'.Γu = θ.Γu
  pa_eq : θ'.pa = θ.pa
  ra_eq : ∀ j, θ'.ra j = aFac k3 k6 k8 j * θ.ra j
  rm_eq : ∀ j, θ'.rm j = mFac k3 k6 k8 k9 j * θ.rm j
  pm_eq : ∀ j, θ'.pm j = mFac k3 k6 k8 k9 j * θ.pm j
  pre_l : ∀ x o, θ'.pre c.act x (Sum.inl o) = θ.pre c.act x (Sum.inl o)
  pre_r : ∀ x o, θ'.pre c.act x (Sum.inr o)
    = (![1, 1, 1, b, b] : Fin 5 → ℝ) o * θ.pre c.act x (Sum.inr o)
  post_l : ∀ x o, θ'.post c.act (k3 • x) (Sum.inl o) = θ.post c.act x (Sum.inl o)
  post_r : ∀ x o, θ'.post c.act (k3 • x) (Sum.inr o)
    = (![1, 1, 1, b, b, b, k3⁻¹] : Fin 7 → ℝ) o * θ.post c.act x (Sum.inr o)
  mu5 : ∀ x, 1 + muFun θ' c.act (k9 • x) 5 = k9⁻¹ * (1 + muFun θ c.act x 5)
  mu_eq : ∀ x k, k ≠ 5 → muFun θ' c.act (k9 • x) k
    = (![1, 1, k9⁻¹, 1, 1, 1, 1, 1, 1, 1, 1, b, 1, 1] : Fin 14 → ℝ) k * muFun θ c.act x k
  nu_eq : ∀ x k g, nuFun θ' c.act x k g
    = (![1, 1, k9⁻¹, 1, k3⁻¹, 1, 1, 1, 1, 1] : Fin 10 → ℝ) k * nuFun θ c.act x k g

omit [DecidableEq P] in
/-- Propagation for a map whose factors cancel. -/
private theorem forward_rescaled {θ θ' : Params P pl hid V NB F cs cg} {b k3 k6 k8 k9 : ℝ}
    (hb : b ≠ 0) (h3 : k3 ≠ 0) (h6' : k6 ≠ 0) (h8' : k8 ≠ 0) (h9 : k9 ≠ 0)
    (h : Rescaled c θ θ' b k3 k6 k8 k9) : forward c θ' z = forward c θ z := by
  have hx0 : x0 c θ' z = x0 c θ z := by
    unfold x0; rw [h.E_eq, h.lamS_eq, h.ws_eq]
  have hng : ∀ t, ngram c θ' z t = b⁻¹ • ngram c θ z t := by
    intro t
    unfold ngram
    rw [h.B_eq, h.B_eq, smul_mul_assoc, smul_mul_assoc, smul_add]
  have hbb : ∀ (s : ℝ) (v : Chan P pl → ℝ), (b * s) • b⁻¹ • v = s • v := by
    intro s v
    rw [smul_smul]; congr 1; field_simp
  have hprl : ∀ t o, gpre c θ' z t (Sum.inl o) = gpre c θ z t (Sum.inl o) := by
    intro t o
    change θ'.pre c.act (x0 c θ' z t) _ = θ.pre c.act (x0 c θ z t) _
    rw [hx0, h.pre_l]
  have hprr : ∀ t o, gpre c θ' z t (Sum.inr o)
      = (![1, 1, 1, b, b] : Fin 5 → ℝ) o * gpre c θ z t (Sum.inr o) := by
    intro t o
    change θ'.pre c.act (x0 c θ' z t) _ = _ * θ.pre c.act (x0 c θ z t) _
    rw [hx0, h.pre_r]
  have hpr0 : ∀ t, gpre c θ' z t (Sum.inr 0) = gpre c θ z t (Sum.inr 0) := fun t =>
    (hprr t 0).trans (one_mul _)
  have hpr1 : ∀ t, gpre c θ' z t (Sum.inr 1) = gpre c θ z t (Sum.inr 1) := fun t =>
    (hprr t 1).trans (one_mul _)
  have hpr2 : ∀ t, gpre c θ' z t (Sum.inr 2) = gpre c θ z t (Sum.inr 2) := fun t =>
    (hprr t 2).trans (one_mul _)
  have hpr3 : ∀ t, gpre c θ' z t (Sum.inr 3) = b * gpre c θ z t (Sum.inr 3) := fun t => hprr t 3
  have hpr4 : ∀ t, gpre c θ' z t (Sum.inr 4) = b * gpre c θ z t (Sum.inr 4) := fun t => hprr t 4
  have hstep : ∀ j, ∀ x : Stream n P pl, mlpStep c θ' j (θ'.rm j) (θ'.pm j) x
      = mFac k3 k6 k8 k9 j • mlpStep c θ j (θ.rm j) (θ.pm j) x := by
    intro j x
    funext t
    rw [Pi.smul_apply]
    unfold mlpStep
    rw [h.rm_eq, h.pm_eq, h.Wr_eq, h.Ww_eq, mul_smul, mul_smul, smul_add]
  have hstep1 : ∀ j, mFac k3 k6 k8 k9 j = 1 → ∀ x : Stream n P pl,
      mlpStep c θ' j (θ'.rm j) (θ'.pm j) x = mlpStep c θ j (θ.rm j) (θ.pm j) x := by
    intro j hj x
    rw [hstep, hj, one_smul]
  have hra1 : ∀ j, aFac k3 k6 k8 j = 1 → θ'.ra j = θ.ra j := by
    intro j hj
    rw [h.ra_eq, hj, one_mul]
  have hc0 : c0 c θ' z = c0 c θ z := by
    funext t
    unfold c0; rw [hx0, hng, hpr3, hbb]
  have hb0 : hbar0 c θ' z = hbar0 c θ z := by
    funext t
    unfold hbar0; rw [hc0, hx0, hpr0, hra1 0 rfl, h.a0_eq, h.pa_eq]
  have hh0 : h0 c θ' z = h0 c θ z := by
    unfold h0; rw [hb0, hstep1 0 rfl]
  have hb1 : hbar1 c θ' z = hbar1 c θ z := by
    funext t
    unfold hbar1
    simp only [hprl]
    rw [hh0, hx0, hng, hpr1, hpr4, hbb, hra1 1 rfl, h.Γs_eq, h.Γu_eq, h.Ev1_eq, h.a1_eq, h.pa_eq]
  have hh1 : h1 c θ' z = h1 c θ z := by
    unfold h1; rw [hb1, hstep1 1 rfl]
  have hb2 : hbar2 c θ' z = hbar2 c θ z := by
    funext t
    unfold hbar2
    rw [hh1, hx0, hpr2, hra1 2 rfl, h.Γs_eq, h.Γu_eq, h.Ev2_eq, h.a2_eq, h.pa_eq]
  have hh2 : h2 c θ' z = h2 c θ z := by
    unfold h2; rw [hb2, hstep1 2 rfl]
  have hb3 : hbar3 c θ' z = hbar3 c θ z := by
    funext t
    unfold hbar3
    simp only [hprl]
    rw [hh2, hra1 3 rfl, h.a3_eq, h.pa_eq]
  have hc3 : ∀ t, c3 c θ' z t = k3 • c3 c θ z t := by
    intro t
    unfold c3; rw [hb3, hstep 3]; rfl
  have hpol : ∀ t o, gpost c θ' z t (Sum.inl o) = gpost c θ z t (Sum.inl o) := by
    intro t o
    change θ'.post c.act (c3 c θ' z t) _ = θ.post c.act (c3 c θ z t) _
    rw [hc3, h.post_l]
  have hpor : ∀ t o, gpost c θ' z t (Sum.inr o)
      = (![1, 1, 1, b, b, b, k3⁻¹] : Fin 7 → ℝ) o * gpost c θ z t (Sum.inr o) := by
    intro t o
    change θ'.post c.act (c3 c θ' z t) _ = _ * θ.post c.act (c3 c θ z t) _
    rw [hc3, h.post_r]
  have hpo0 : ∀ t, gpost c θ' z t (Sum.inr 0) = gpost c θ z t (Sum.inr 0) := fun t =>
    (hpor t 0).trans (one_mul _)
  have hpo1 : ∀ t, gpost c θ' z t (Sum.inr 1) = gpost c θ z t (Sum.inr 1) := fun t =>
    (hpor t 1).trans (one_mul _)
  have hpo2 : ∀ t, gpost c θ' z t (Sum.inr 2) = gpost c θ z t (Sum.inr 2) := fun t =>
    (hpor t 2).trans (one_mul _)
  have hpo3 : ∀ t, gpost c θ' z t (Sum.inr 3) = b * gpost c θ z t (Sum.inr 3) :=
    fun t => hpor t 3
  have hpo4 : ∀ t, gpost c θ' z t (Sum.inr 4) = b * gpost c θ z t (Sum.inr 4) :=
    fun t => hpor t 4
  have hpo5 : ∀ t, gpost c θ' z t (Sum.inr 5) = b * gpost c θ z t (Sum.inr 5) :=
    fun t => hpor t 5
  have hpo6 : ∀ t, gpost c θ' z t (Sum.inr 6) = k3⁻¹ * gpost c θ z t (Sum.inr 6) :=
    fun t => hpor t 6
  have hcancel : ∀ (k : ℝ), k ≠ 0 → ∀ (s : ℝ) (v : Chan P pl → ℝ),
      (k⁻¹ * s) • k • v = s • v := by
    intro k hk s v
    rw [smul_smul]; congr 1; field_simp
  have hb4 : hbar4 c θ' z = hbar4 c θ z := by
    funext t
    unfold hbar4
    rw [hc3, hx0, hng, hpo0, hpo3, hbb, h.ra_eq 4, show aFac k3 k6 k8 4 = k3⁻¹ from rfl,
      hcancel k3 h3]
  have hh4 : h4 c θ' z = h4 c θ z := by
    unfold h4; rw [hb4, hstep1 4 rfl]
  have hb5 : hbar5 c θ' z = hbar5 c θ z := by
    funext t
    unfold hbar5
    rw [hh4, hx0, hng, hpo1, hpo4, hbb, hra1 5 rfl, h.a5_eq, h.pa_eq]
  have hh5 : h5 c θ' z = h5 c θ z := by
    unfold h5; rw [hb5, hstep1 5 rfl]
  have hb6 : hbar6 c θ' z = hbar6 c θ z := by
    funext t
    unfold hbar6
    rw [hh5, hc3, hpo6, h.lamK_eq, mul_left_comm, hcancel k3 h3]
  have hh6 : ∀ t, h6 c θ' z t = k6 • h6 c θ z t := by
    intro t
    unfold h6; rw [hb6, hstep 6]; rfl
  have hb7 : hbar7 c θ' z = hbar7 c θ z := by
    funext t
    unfold hbar7
    rw [hh6, hx0, hpo2, h.ra_eq 7, show aFac k3 k6 k8 7 = k6⁻¹ from rfl, hcancel k6 h6']
  have hc7 : c7 c θ' z = c7 c θ z := by
    unfold c7
    rw [hb7, h.rm_eq 7, show mFac k3 k6 k8 k9 7 = 1 from rfl, one_mul]
  have hb8 : hbar8 c θ' z = hbar8 c θ z := by
    unfold hbar8
    rw [hc7, hra1 8 rfl, h.Γs_eq, h.Γu_eq, h.Ev8_eq, h.a8_eq, h.pa_eq]
  have hh8 : ∀ t, h8 c θ' z t = k8 • h8 c θ z t := by
    intro t
    unfold h8
    rw [hb8, h.rm_eq 8, h.pm_eq 8, show mFac k3 k6 k8 k9 8 = k8 from rfl, h.Wr_eq, h.Ww_eq,
      mul_smul, mul_smul, smul_add k8]
  have hb9 : hbar9 c θ' z = hbar9 c θ z := by
    funext t
    unfold hbar9
    rw [hh8, hng, hpo5, hbb, h.ra_eq 9, show aFac k3 k6 k8 9 = k8⁻¹ from rfl, hcancel k8 h8']
  have hc9 : ∀ t, c9 c θ' z t = k9 • c9 c θ z t := by
    intro t
    unfold c9; rw [hb9, hstep 9]; rfl
  have hmu : ∀ t k, k ≠ 5 → muNet c θ' z t k
      = (![1, 1, k9⁻¹, 1, 1, 1, 1, 1, 1, 1, 1, b, 1, 1] : Fin 14 → ℝ) k * muNet c θ z t k := by
    intro t k hk
    change muFun θ' c.act (c9 c θ' z t) k = _ * muFun θ c.act (c9 c θ z t) k
    rw [hc9, h.mu_eq _ _ hk]
  have hmu5 : ∀ t, 1 + muNet c θ' z t 5 = k9⁻¹ * (1 + muNet c θ z t 5) := by
    intro t
    change 1 + muFun θ' c.act (c9 c θ' z t) 5 = _ * (1 + muFun θ c.act (c9 c θ z t) 5)
    rw [hc9, h.mu5]
  have hmu1 : ∀ k, k ≠ 5 →
      (![1, 1, k9⁻¹, 1, 1, 1, 1, 1, 1, 1, 1, b, 1, 1] : Fin 14 → ℝ) k = 1 →
      ∀ t, muNet c θ' z t k = muNet c θ z t k := by
    intro k hk hk1 t
    rw [hmu t k hk, hk1, one_mul]
  have hmu2 : ∀ t, muNet c θ' z t 2 = k9⁻¹ * muNet c θ z t 2 := fun t => hmu t 2 (by decide)
  have hmu11 : ∀ t, muNet c θ' z t 11 = b * muNet c θ z t 11 := fun t => hmu t 11 (by decide)
  have haux : aux10 c θ' z = aux10 c θ z := by
    funext t i e
    unfold aux10
    rw [hmu1 6 (by decide) rfl, hmu1 7 (by decide) rfl, hmu1 0 (by decide) rfl,
      hmu1 1 (by decide) rfl, hmu2, hc0, hc7, hc9, h.Ev10_eq, Pi.smul_apply, smul_eq_mul]
    congr 2
    field_simp
  have hxp : xPrime c θ' z = xPrime c θ z := by
    funext t
    unfold xPrime
    rw [hmu5, hmu1 3 (by decide) rfl, hmu1 4 (by decide) rfl, hc0, hc7, hc9, hcancel k9 h9]
  have hxs : xSecond c θ' z = xSecond c θ z := by
    funext t
    unfold xSecond
    simp only [hpol]
    rw [hmu1 8 (by decide) rfl, hmu1 9 (by decide) rfl, hmu1 10 (by decide) rfl, hmu11,
      hng, hbb, hxp, hc0, hc7, haux, h.a10_eq]
  have hn10 : n10 c θ' z = n10 c θ z := by
    unfold n10; rw [hxs]
  have hh10 : h10 c θ' z = h10 c θ z := by
    funext t
    unfold h10
    rw [hmu1 12 (by decide) rfl, hmu1 13 (by decide) rfl, hxs, hn10, h.Wr_eq, h.Ww_eq]
  have hmix : ∀ t k g, mixWeight c θ' z t k g
      = (![1, 1, k9⁻¹, 1, k3⁻¹, 1, 1, 1, 1, 1] : Fin 10 → ℝ) k * mixWeight c θ z t k g := by
    intro t k g
    change nuFun θ' c.act (h10 c θ' z t) k g = _ * nuFun θ c.act (h10 c θ z t) k g
    rw [hh10, h.nu_eq]
  have hsrc : ∀ k t ch, source c θ' z k t ch
      = (![1, 1, k9, 1, k3, 1, 1, 1, 1, 1] : Fin 10 → ℝ) k * source c θ z k t ch := by
    intro k t ch
    have e2 : c9 c θ' z t ch = k9 * c9 c θ z t ch := by rw [hc9]; rfl
    have e4 : c3 c θ' z t ch = k3 * c3 c θ z t ch := by rw [hc3]; rfl
    fin_cases k
    · change c0 c θ' z t ch = 1 * c0 c θ z t ch
      rw [hc0, one_mul]
    · change c7 c θ' z t ch = 1 * c7 c θ z t ch
      rw [hc7, one_mul]
    · exact e2
    · change rowsOf z θ'.Ev1 t ch = 1 * rowsOf z θ.Ev1 t ch
      rw [h.Ev1_eq, one_mul]
    · exact e4
    · change rowsOf z θ'.Ev2 t ch = 1 * rowsOf z θ.Ev2 t ch
      rw [h.Ev2_eq, one_mul]
    · change rowsOf z θ'.Ev10 t ch = 1 * rowsOf z θ.Ev10 t ch
      rw [h.Ev10_eq, one_mul]
    · change rowsOf z θ'.Ev8 t ch = 1 * rowsOf z θ.Ev8 t ch
      rw [h.Ev8_eq, one_mul]
    · change n10 c θ' z t ch = 1 * n10 c θ z t ch
      rw [hn10, one_mul]
    · change normS c (c7 c θ' z) t ch = 1 * normS c (c7 c θ z) t ch
      rw [hc7, one_mul]
  have hfac : ∀ k, (![1, 1, k9⁻¹, 1, k3⁻¹, 1, 1, 1, 1, 1] : Fin 10 → ℝ) k
      * (![1, 1, k9, 1, k3, 1, 1, 1, 1, 1] : Fin 10 → ℝ) k = 1 := by
    intro k
    fin_cases k
    · exact one_mul 1
    · exact one_mul 1
    · exact inv_mul_cancel₀ h9
    · exact one_mul 1
    · exact inv_mul_cancel₀ h3
    · exact one_mul 1
    · exact one_mul 1
    · exact one_mul 1
    · exact one_mul 1
    · exact one_mul 1
  have hxf : xFinal c θ' z = xFinal c θ z := by
    funext t ch
    unfold xFinal
    rw [hh10]
    refine congrArg (h10 c θ z t ch + ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [hmix, hsrc, mul_mul_mul_comm, hfac, one_mul]
  unfold forward
  rw [hxf, h.D_eq]

omit [Fintype F] [DecidableEq P] [DecidableEq pl] in
private theorem feats_cancel {κ : ℝ} (hκ : κ ≠ 0) (act : ℝ → ℝ) (A : Matrix (Chan P pl) F ℝ)
    (x : Chan P pl → ℝ) : feats act (κ⁻¹ • A) (κ • x) = feats act A x := by
  unfold feats
  rw [vecMul_smul, smul_vecMul, smul_smul, inv_mul_cancel₀ hκ, one_smul]

/-- The outputs of a net when its columns and its constants are multiplied by factors. -/
private theorem net_scale {O : Type*} (g : ℝ) (v : F → ℝ) (B : Matrix F O ℝ) (d s : O → ℝ)
    (o : O) : (g • (v ᵥ* (fun f o => B f o * s o : Matrix F O ℝ) + fun o => d o * s o)) o
      = s o * (g • (v ᵥ* B + d)) o := by
  have hv : (v ᵥ* (fun f o => B f o * s o : Matrix F O ℝ)) o = (v ᵥ* B) o * s o := by
    simp only [vecMul, dotProduct, Finset.sum_mul, mul_assoc]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hv]
  ring

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem pre_scalePre (θ : Params P pl hid V NB F cs cg) (s : OutPre P → ℝ) (act : ℝ → ℝ)
    (x : Chan P pl → ℝ) (o : OutPre P) : (θ.scalePre s).pre act x o = s o * θ.pre act x o :=
  net_scale θ.γ (feats act θ.Apre x) θ.Bpre θ.bpre s o

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem post_scalePost (θ : Params P pl hid V NB F cs cg) (s : OutPost P → ℝ)
    (act : ℝ → ℝ) (x : Chan P pl → ℝ) (o : OutPost P) :
    (θ.scalePost s).post act x o = s o * θ.post act x o :=
  net_scale θ.γ (feats act θ.Apost x) θ.Bpost θ.bpost s o

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem muFun_scaleMu (θ : Params P pl hid V NB F cs cg) (s : Fin 14 → ℝ)
    (act : ℝ → ℝ) (x : Chan P pl → ℝ) (k : Fin 14) :
    muFun (θ.scaleMu s) act x k = s k * muFun θ act x k :=
  net_scale 0.1 (feats act θ.Amu x) θ.Bmu θ.bmu s k

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem muFun_scaleMu5_of_ne (θ : Params P pl hid V NB F cs cg) (r : ℝ)
    (act : ℝ → ℝ) (x : Chan P pl → ℝ) {k : Fin 14} (hk : k ≠ 5) :
    muFun (θ.scaleMu5 r) act x k = muFun θ act x k := by
  simp only [muFun, Params.scaleMu5, Pi.smul_apply, Pi.add_apply, vecMul, dotProduct,
    ite_eq_right hk]

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem muFun_scaleMu5 (θ : Params P pl hid V NB F cs cg) (r : ℝ)
    (act : ℝ → ℝ) (x : Chan P pl → ℝ) :
    1 + muFun (θ.scaleMu5 r) act x 5 = r * (1 + muFun θ act x 5) := by
  have hv : (feats act θ.Amu x ⬝ᵥ fun f => r * θ.Bmu f 5)
      = r * (feats act θ.Amu x ⬝ᵥ fun f => θ.Bmu f 5) := by
    simp only [dotProduct, Finset.mul_sum, mul_left_comm]
  simp only [muFun, Params.scaleMu5, Pi.smul_apply, Pi.add_apply, vecMul, ite_true, smul_eq_mul]
  rw [hv]
  ring

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem nuFun_scaleNu (θ : Params P pl hid V NB F cs cg) (s : Fin 10 → ℝ)
    (act : ℝ → ℝ) (x : Chan P pl → ℝ) (k : Fin 10) (g : Head P × Fin 2) :
    nuFun (θ.scaleNu s) act x k g = s k * nuFun θ act x k g := by
  have hv : (feats act θ.Anu x ⬝ᵥ fun f => θ.Bnu f k * s k + θ.Δ f k g * s k)
      = s k * (feats act θ.Anu x ⬝ᵥ fun f => θ.Bnu f k + θ.Δ f k g) := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  simp only [nuFun, Params.scaleNu]
  rw [hv]
  ring

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem post_cancel {κ : ℝ} (hκ : κ ≠ 0) {θ₁ : Params P pl hid V NB F cs cg}
    (θ : Params P pl hid V NB F cs cg) (hA : θ₁.Apost = κ⁻¹ • θ.Apost) (hγ : θ₁.γ = θ.γ)
    (hB : θ₁.Bpost = θ.Bpost) (hd : θ₁.bpost = θ.bpost) (act : ℝ → ℝ) (x : Chan P pl → ℝ) :
    θ₁.post act (κ • x) = θ.post act x := by
  unfold Params.post
  rw [hA, feats_cancel hκ, hγ, hB, hd]

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem muFun_cancel {κ : ℝ} (hκ : κ ≠ 0) {θ₁ : Params P pl hid V NB F cs cg}
    (θ : Params P pl hid V NB F cs cg) (hA : θ₁.Amu = κ⁻¹ • θ.Amu)
    (hB : θ₁.Bmu = θ.Bmu) (hd : θ₁.bmu = θ.bmu) (act : ℝ → ℝ) (x : Chan P pl → ℝ) :
    muFun θ₁ act (κ • x) = muFun θ act x := by
  unfold muFun
  rw [hA, feats_cancel hκ, hB, hd]

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem muFun_cancel5 {κ : ℝ} (hκ : κ ≠ 0) {θ₁ : Params P pl hid V NB F cs cg}
    (θ : Params P pl hid V NB F cs cg) (hA : θ₁.Amu = κ⁻¹ • θ.Amu)
    (hB : θ₁.Bmu = θ.Bmu) (hd : θ₁.bmu = θ.bmu) (act : ℝ → ℝ) (x : Chan P pl → ℝ) :
    κ⁻¹ * (1 + muFun θ₁ act (κ • x) 5) = κ⁻¹ * (1 + muFun θ act x 5) := by
  rw [muFun_cancel hκ θ hA hB hd]

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem pre_same {θ₁ : Params P pl hid V NB F cs cg}
    (θ : Params P pl hid V NB F cs cg) (hA : θ₁.Apre = θ.Apre) (hγ : θ₁.γ = θ.γ)
    (hB : θ₁.Bpre = θ.Bpre) (hd : θ₁.bpre = θ.bpre) (act : ℝ → ℝ) (x : Chan P pl → ℝ) :
    θ₁.pre act x = θ.pre act x := by
  unfold Params.pre
  rw [hA, hγ, hB, hd]

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem post_same {θ₁ : Params P pl hid V NB F cs cg}
    (θ : Params P pl hid V NB F cs cg) (hA : θ₁.Apost = θ.Apost) (hγ : θ₁.γ = θ.γ)
    (hB : θ₁.Bpost = θ.Bpost) (hd : θ₁.bpost = θ.bpost) (act : ℝ → ℝ) (x : Chan P pl → ℝ) :
    θ₁.post act ((1 : ℝ) • x) = θ.post act x := by
  unfold Params.post
  rw [hA, hγ, hB, hd, one_smul]

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem muFun_same {θ₁ : Params P pl hid V NB F cs cg}
    (θ : Params P pl hid V NB F cs cg) (hA : θ₁.Amu = θ.Amu) (hB : θ₁.Bmu = θ.Bmu)
    (hd : θ₁.bmu = θ.bmu) (act : ℝ → ℝ) (x : Chan P pl → ℝ) :
    muFun θ₁ act ((1 : ℝ) • x) = muFun θ act x := by
  unfold muFun
  rw [hA, hB, hd, one_smul]

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem muFun_same5 {θ₁ : Params P pl hid V NB F cs cg}
    (θ : Params P pl hid V NB F cs cg) (hA : θ₁.Amu = θ.Amu) (hB : θ₁.Bmu = θ.Bmu)
    (hd : θ₁.bmu = θ.bmu) (act : ℝ → ℝ) (x : Chan P pl → ℝ) :
    1 + muFun θ₁ act ((1 : ℝ) • x) 5 = (1 : ℝ)⁻¹ * (1 + muFun θ act x 5) := by
  rw [muFun_same θ hA hB hd, inv_one, one_mul]

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem nuFun_same {θ₁ : Params P pl hid V NB F cs cg}
    (θ : Params P pl hid V NB F cs cg) (hA : θ₁.Anu = θ.Anu) (hB : θ₁.Bnu = θ.Bnu)
    (hd : θ₁.bnu = θ.bnu) (hΔ : θ₁.Δ = θ.Δ) (act : ℝ → ℝ) (x : Chan P pl → ℝ) (k : Fin 10)
    (g : Head P × Fin 2) : nuFun θ₁ act x k g = nuFun θ act x k g := by
  unfold nuFun
  rw [hA, hB, hd, hΔ]

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem pre_scalePost (θ : Params P pl hid V NB F cs cg) (s : OutPost P → ℝ) (act : ℝ → ℝ)
    (x : Chan P pl → ℝ) : (θ.scalePost s).pre act x = θ.pre act x := rfl

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem pre_scaleMu (θ : Params P pl hid V NB F cs cg) (s : Fin 14 → ℝ) (act : ℝ → ℝ)
    (x : Chan P pl → ℝ) : (θ.scaleMu s).pre act x = θ.pre act x := rfl

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem post_scaleMu (θ : Params P pl hid V NB F cs cg) (s : Fin 14 → ℝ) (act : ℝ → ℝ)
    (x : Chan P pl → ℝ) : (θ.scaleMu s).post act x = θ.post act x := rfl

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem post_scaleNu (θ : Params P pl hid V NB F cs cg) (s : Fin 10 → ℝ) (act : ℝ → ℝ)
    (x : Chan P pl → ℝ) : (θ.scaleNu s).post act x = θ.post act x := rfl

omit [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] [DecidableEq P] [DecidableEq pl] in
private theorem muFun_scaleNu (θ : Params P pl hid V NB F cs cg) (s : Fin 10 → ℝ) (act : ℝ → ℝ)
    (x : Chan P pl → ℝ) : muFun (θ.scaleNu s) act x = muFun θ act x := rfl

private theorem aFac_one (r : Fin 11 → ℝ) (j : Fin 11) : r j = aFac 1 1 1 j * r j := by
  fin_cases j <;> simp [aFac]

private theorem mFac_one (r : Fin 11 → ℝ) (j : Fin 11) : r j = mFac 1 1 1 1 j * r j := by
  fin_cases j <;> simp [mFac]

private theorem aFac_4 (κ : ℝ) (r : Fin 11 → ℝ) (j : Fin 11) :
    Function.update r 4 (κ⁻¹ * r 4) j = aFac κ 1 1 j * r j := by
  fin_cases j <;> simp [aFac, Function.update]

private theorem aFac_7 (κ : ℝ) (r : Fin 11 → ℝ) (j : Fin 11) :
    Function.update r 7 (κ⁻¹ * r 7) j = aFac 1 κ 1 j * r j := by
  fin_cases j <;> simp [aFac, Function.update]

private theorem aFac_9 (κ : ℝ) (r : Fin 11 → ℝ) (j : Fin 11) :
    Function.update r 9 (κ⁻¹ * r 9) j = aFac 1 1 κ j * r j := by
  fin_cases j <;> simp [aFac, Function.update]

private theorem mFac_3 (κ : ℝ) (r : Fin 11 → ℝ) (j : Fin 11) :
    Function.update r 3 (κ * r 3) j = mFac κ 1 1 1 j * r j := by
  fin_cases j <;> simp [mFac, Function.update]

private theorem mFac_6 (κ : ℝ) (r : Fin 11 → ℝ) (j : Fin 11) :
    Function.update r 6 (κ * r 6) j = mFac 1 κ 1 1 j * r j := by
  fin_cases j <;> simp [mFac, Function.update]

private theorem mFac_8 (κ : ℝ) (r : Fin 11 → ℝ) (j : Fin 11) :
    Function.update r 8 (κ * r 8) j = mFac 1 1 κ 1 j * r j := by
  fin_cases j <;> simp [mFac, Function.update]

private theorem mFac_9 (κ : ℝ) (r : Fin 11 → ℝ) (j : Fin 11) :
    Function.update r 9 (κ * r 9) j = mFac 1 1 1 κ j * r j := by
  fin_cases j <;> simp [mFac, Function.update]

private theorem B_one {M N : Type*} [AddCommGroup N] [Module ℝ N] (B : M → N) (r : M) :
    B r = (1 : ℝ)⁻¹ • B r := by
  rw [inv_one, one_smul]

private theorem ones5 (o : Fin 5) (a : ℝ) : a = (![1, 1, 1, 1, 1] : Fin 5 → ℝ) o * a := by
  fin_cases o <;> exact (one_mul a).symm

private theorem ones7 (o : Fin 7) (a : ℝ) :
    a = (![1, 1, 1, 1, 1, 1, 1⁻¹] : Fin 7 → ℝ) o * a := by
  rw [inv_one]; fin_cases o <;> exact (one_mul a).symm

private theorem ones14 (o : Fin 14) (a : ℝ) :
    a = (![1, 1, 1⁻¹, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : Fin 14 → ℝ) o * a := by
  rw [inv_one]; fin_cases o <;> exact (one_mul a).symm

private theorem ones10 (o : Fin 10) (a : ℝ) :
    a = (![1, 1, 1⁻¹, 1, 1⁻¹, 1, 1, 1, 1, 1] : Fin 10 → ℝ) o * a := by
  rw [inv_one]; fin_cases o <;> exact (one_mul a).symm

omit [Fintype P] [DecidableEq P] in
private theorem facPre [DecidableEq P] (κ : ℝ) (o : Fin 5) :
    (if (Sum.inr o : OutPre P) = OutPre.η0 ∨ (Sum.inr o : OutPre P) = OutPre.η1 then κ else 1)
      = (![1, 1, 1, κ, κ] : Fin 5 → ℝ) o := by
  fin_cases o <;> simp [OutPre.η0, OutPre.η1]

omit [Fintype P] [DecidableEq P] in
private theorem facPost [DecidableEq P] (κ : ℝ) (o : Fin 7) :
    (if (Sum.inr o : OutPost P) = OutPost.η4 ∨ (Sum.inr o : OutPost P) = OutPost.η5
        ∨ (Sum.inr o : OutPost P) = OutPost.η9 then κ else 1)
      = (![1, 1, 1, κ, κ, κ, 1⁻¹] : Fin 7 → ℝ) o := by
  fin_cases o <;> simp [OutPost.η4, OutPost.η5, OutPost.η9]

omit [Fintype P] [DecidableEq P] in
private theorem facPostκ [DecidableEq P] (κ : ℝ) (o : Fin 7) :
    (if (Sum.inr o : OutPost P) = OutPost.κ then κ⁻¹ else 1)
      = (![1, 1, 1, 1, 1, 1, κ⁻¹] : Fin 7 → ℝ) o := by
  fin_cases o <;> simp [OutPost.κ]

private theorem facMu11 (κ : ℝ) (k : Fin 14) : (if k = 11 then κ else 1)
    = (![1, 1, 1⁻¹, 1, 1, 1, 1, 1, 1, 1, 1, κ, 1, 1] : Fin 14 → ℝ) k := by
  fin_cases k <;> simp

private theorem facMu2 (κ : ℝ) (k : Fin 14) : (if k = 2 then κ⁻¹ else 1)
    = (![1, 1, κ⁻¹, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : Fin 14 → ℝ) k := by
  fin_cases k <;> simp

private theorem facNu4 (κ : ℝ) (k : Fin 10) : (if k = 4 then κ⁻¹ else 1)
    = (![1, 1, 1⁻¹, 1, κ⁻¹, 1, 1, 1, 1, 1] : Fin 10 → ℝ) k := by
  fin_cases k <;> simp

private theorem facNu2 (κ : ℝ) (k : Fin 10) : (if k = 2 then κ⁻¹ else 1)
    = (![1, 1, κ⁻¹, 1, 1⁻¹, 1, 1, 1, 1, 1] : Fin 10 → ℝ) k := by
  fin_cases k <;> simp

/-- **(S5), line 12:** the outputs `η⁰, η¹, η⁴, η⁵, η⁹, μ_11` times `κ`, and the n-gram table
`B` divided by `κ`. -/
theorem forward_S5_line12 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        (Params.scaleMu
          (Params.scalePost
            (Params.scalePre { θ with B := fun r => κ⁻¹ • θ.B r }
              fun o => if o = OutPre.η0 ∨ o = OutPre.η1 then κ else 1)
            fun o => if o = OutPost.η4 ∨ o = OutPost.η5 ∨ o = OutPost.η9 then κ else 1)
          fun k => if k = 11 then κ else 1) z
      = forward c θ z := by
  refine forward_rescaled c z (b := κ) (k3 := 1) (k6 := 1) (k8 := 1) (k9 := 1)
    hκ one_ne_zero one_ne_zero one_ne_zero one_ne_zero ⟨rfl, rfl, fun _ => rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    aFac_one θ.ra, mFac_one θ.rm, mFac_one θ.pm,
    fun x o => by
      rw [pre_scaleMu, pre_scalePost, pre_scalePre,
        ite_eq_right (by simp [OutPre.η0, OutPre.η1]), one_mul]
      exact congrFun (pre_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _,
    fun x o => by
      rw [pre_scaleMu, pre_scalePost, pre_scalePre]
      exact congrArg₂ (· * ·) (facPre κ o)
        (congrFun (pre_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _),
    fun x o => by
      rw [post_scaleMu, post_scalePost,
        ite_eq_right (by simp [OutPost.η4, OutPost.η5, OutPost.η9]), one_mul]
      exact congrFun (post_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _,
    fun x o => by
      rw [post_scaleMu, post_scalePost]
      exact congrArg₂ (· * ·) (facPost κ o)
        (congrFun (post_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _),
    fun x => by
      rw [muFun_scaleMu, ite_eq_right (by decide), one_mul]
      exact muFun_same5 θ (by rfl) (by rfl) (by rfl) c.act x,
    fun x k _ => by
      rw [muFun_scaleMu]
      exact congrArg₂ (· * ·) (facMu11 κ k)
        (congrFun (muFun_same θ (by rfl) (by rfl) (by rfl) c.act x) _),
    fun x k g => (nuFun_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x k g).trans
      (ones10 k _)⟩

/-- **(S5), line 14:** `r_m³` and `p_m³` times `κ`; `A_post`, `r_a⁴` and the outputs `κ` and
`ν_4` divided by `κ`. -/
theorem forward_S5_line14 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        (Params.scaleNu
          (Params.scalePost
            { θ with
              rm := Function.update θ.rm 3 (κ * θ.rm 3)
              pm := Function.update θ.pm 3 (κ * θ.pm 3)
              Apost := κ⁻¹ • θ.Apost
              ra := Function.update θ.ra 4 (κ⁻¹ * θ.ra 4) }
            fun o => if o = OutPost.κ then κ⁻¹ else 1)
          fun k => if k = 4 then κ⁻¹ else 1) z
      = forward c θ z := by
  refine forward_rescaled c z (b := 1) (k3 := κ) (k6 := 1) (k8 := 1) (k9 := 1)
    one_ne_zero hκ one_ne_zero one_ne_zero one_ne_zero ⟨rfl, rfl, B_one θ.B,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    aFac_4 κ θ.ra, mFac_3 κ θ.rm, mFac_3 κ θ.pm,
    fun x o => congrFun (pre_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _,
    fun x o => (congrFun (pre_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _).trans
      (ones5 o _),
    fun x o => by
      rw [post_scaleNu, post_scalePost, ite_eq_right (by simp [OutPost.κ]), one_mul]
      exact congrFun (post_cancel hκ θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _,
    fun x o => by
      rw [post_scaleNu, post_scalePost]
      exact congrArg₂ (· * ·) (facPostκ κ o)
        (congrFun (post_cancel hκ θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _),
    fun x => muFun_same5 θ (by rfl) (by rfl) (by rfl) c.act x,
    fun x k _ => (congrFun (muFun_same θ (by rfl) (by rfl) (by rfl) c.act x) _).trans
      (ones14 k _),
    fun x k g => by
      rw [nuFun_scaleNu]
      exact congrArg₂ (· * ·) (facNu4 κ k)
        (nuFun_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x k g)⟩

omit [DecidableEq P] in
/-- **(S5), line 15:** `r_m⁶` and `p_m⁶` times `κ`, and `r_a⁷` divided by `κ`. -/
theorem forward_S5_line15 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        { θ with
          rm := Function.update θ.rm 6 (κ * θ.rm 6)
          pm := Function.update θ.pm 6 (κ * θ.pm 6)
          ra := Function.update θ.ra 7 (κ⁻¹ * θ.ra 7) } z
      = forward c θ z := by
  refine forward_rescaled c z (b := 1) (k3 := 1) (k6 := κ) (k8 := 1) (k9 := 1)
    one_ne_zero one_ne_zero hκ one_ne_zero one_ne_zero ⟨rfl, rfl, B_one θ.B,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    aFac_7 κ θ.ra, mFac_6 κ θ.rm, mFac_6 κ θ.pm,
    fun x o => congrFun (pre_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _,
    fun x o => (congrFun (pre_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _).trans
      (ones5 o _),
    fun x o => congrFun (post_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _,
    fun x o => (congrFun (post_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _).trans
      (ones7 o _),
    fun x => muFun_same5 θ (by rfl) (by rfl) (by rfl) c.act x,
    fun x k _ => (congrFun (muFun_same θ (by rfl) (by rfl) (by rfl) c.act x) _).trans
      (ones14 k _),
    fun x k g => (nuFun_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x k g).trans
      (ones10 k _)⟩

omit [DecidableEq P] in
/-- **(S5), line 16:** `r_m⁸` and `p_m⁸` times `κ`, and `r_a⁹` divided by `κ`. -/
theorem forward_S5_line16 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        { θ with
          rm := Function.update θ.rm 8 (κ * θ.rm 8)
          pm := Function.update θ.pm 8 (κ * θ.pm 8)
          ra := Function.update θ.ra 9 (κ⁻¹ * θ.ra 9) } z
      = forward c θ z := by
  refine forward_rescaled c z (b := 1) (k3 := 1) (k6 := 1) (k8 := κ) (k9 := 1)
    one_ne_zero one_ne_zero one_ne_zero hκ one_ne_zero ⟨rfl, rfl, B_one θ.B,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    aFac_9 κ θ.ra, mFac_8 κ θ.rm, mFac_8 κ θ.pm,
    fun x o => congrFun (pre_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _,
    fun x o => (congrFun (pre_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _).trans
      (ones5 o _),
    fun x o => congrFun (post_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _,
    fun x o => (congrFun (post_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _).trans
      (ones7 o _),
    fun x => muFun_same5 θ (by rfl) (by rfl) (by rfl) c.act x,
    fun x k _ => (congrFun (muFun_same θ (by rfl) (by rfl) (by rfl) c.act x) _).trans
      (ones14 k _),
    fun x k g => (nuFun_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x k g).trans
      (ones10 k _)⟩

set_option maxHeartbeats 400000 in
omit [DecidableEq P] in
/-- **(S5), line 17:** `r_m⁹` and `p_m⁹` times `κ`; `A_μ` and the outputs `μ_2`, `1 + μ_5` and
`ν_2` divided by `κ`. -/
theorem forward_S5_line17 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        (Params.scaleNu
          (Params.scaleMu5
            (Params.scaleMu
              { θ with
                rm := Function.update θ.rm 9 (κ * θ.rm 9)
                pm := Function.update θ.pm 9 (κ * θ.pm 9)
                Amu := κ⁻¹ • θ.Amu }
              fun k => if k = 2 then κ⁻¹ else 1)
            κ⁻¹)
          fun k => if k = 2 then κ⁻¹ else 1) z
      = forward c θ z := by
  refine forward_rescaled c z (b := 1) (k3 := 1) (k6 := 1) (k8 := 1) (k9 := κ)
    one_ne_zero one_ne_zero one_ne_zero one_ne_zero hκ ⟨rfl, rfl, B_one θ.B,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    aFac_one θ.ra, mFac_9 κ θ.rm, mFac_9 κ θ.pm,
    fun x o => congrFun (pre_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _,
    fun x o => (congrFun (pre_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _).trans
      (ones5 o _),
    fun x o => congrFun (post_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _,
    fun x o => (congrFun (post_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x) _).trans
      (ones7 o _),
    fun x => by
      rw [muFun_scaleNu, muFun_scaleMu5, muFun_scaleMu, ite_eq_right (by decide), one_mul]
      exact muFun_cancel5 hκ θ (by rfl) (by rfl) (by rfl) c.act x,
    fun x k hk => by
      rw [muFun_scaleNu, muFun_scaleMu5_of_ne _ _ _ _ hk, muFun_scaleMu]
      exact congrArg₂ (· * ·) (facMu2 κ k)
        (congrFun (muFun_cancel hκ θ (by rfl) (by rfl) (by rfl) c.act x) _),
    fun x k g => by
      rw [nuFun_scaleNu]
      exact congrArg₂ (· * ·) (facNu2 κ k)
        (nuFun_same θ (by rfl) (by rfl) (by rfl) (by rfl) c.act x k g)⟩

end NanoRecord
