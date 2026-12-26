import NanoRecord.Model.Propagation

/-!
# The maps that change a value embedding keep the function

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Proposition 1
(Symmetries of the record model), first sentence, for the maps of Appendix B that change a value
embedding: (S2)(c), (S2)(d), (S4)(b) and line 13 of (S5).

The numbers `κ` and `λ` of the maps are nonzero real numbers, where the paper has `c > 0` and
`λ > 0`. The hypothesis `hlead` says that the leading channels that the gates of the value
embeddings read lie in the first group of a slice; in the record they are the channels `1` to
`6`, in the group `0`. `forward_S2d_layer1` has the condition of the paper that `‖v‖² > 10⁻⁸`
for the values of layer 1 before and after the map.
-/

namespace NanoRecord

open Matrix Skips

variable {n : ℕ} {P pl hid V NB F cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs] [Fintype cg]
  (c : Consts n P pl V NB cs cg) (θ : Params P pl hid V NB F cs cg) (z : Fin n → V)

/-- `θ'` and `θ` agree in every parameter that none of the maps of this file changes. -/
private structure SameRest (θ θ' : Params P pl hid V NB F cs cg) : Prop where
  E_eq : θ'.E = θ.E
  D_eq : θ'.D = θ.D
  B_eq : θ'.B = θ.B
  a0_eq : θ'.a0 = θ.a0
  a3_eq : θ'.a3 = θ.a3
  a5_eq : θ'.a5 = θ.a5
  a10_eq : θ'.a10 = θ.a10
  Wr_eq : θ'.Wr = θ.Wr
  Ww_eq : θ'.Ww = θ.Ww
  ra_eq : θ'.ra = θ.ra
  pa_eq : θ'.pa = θ.pa
  rm_eq : θ'.rm = θ.rm
  pm_eq : θ'.pm = θ.pm
  lamS_eq : θ'.lamS = θ.lamS
  lamK_eq : θ'.lamK = θ.lamK
  ws_eq : θ'.ws = θ.ws
  γ_eq : θ'.γ = θ.γ
  Apre_eq : θ'.Apre = θ.Apre
  Bpre_eq : θ'.Bpre = θ.Bpre
  bpre_eq : θ'.bpre = θ.bpre
  Apost_eq : θ'.Apost = θ.Apost
  Bpost_eq : θ'.Bpost = θ.Bpost
  bpost_eq : θ'.bpost = θ.bpost
  Amu_eq : θ'.Amu = θ.Amu
  Anu_eq : θ'.Anu = θ.Anu

/-- The ten sources of the final mix on one channel, for the rows of the four value embeddings
at the token `v` and any numbers `s` for the other six sources. -/
private def srcRow (θ : Params P pl hid V NB F cs cg) (s : Fin 10 → ℝ) (v : V) (ch : Chan P pl) :
    Fin 10 → ℝ :=
  ![s 0, s 1, s 2, θ.Ev1 v ch, s 4, θ.Ev2 v ch, θ.Ev10 v ch, θ.Ev8 v ch, s 8, s 9]

/-- The weight of the source `k` on the group `g`, for the hidden features `φ`. -/
private noncomputable def wt (θ : Params P pl hid V NB F cs cg) (φ : F → ℝ)
    (g : Head P × Fin 2) (k : Fin 10) : ℝ :=
  0.1 * ((φ ⬝ᵥ fun f => θ.Bnu f k + θ.Δ f k g) + θ.bnu k)

section Congr

variable {c θ z} {θ' : Params P pl hid V NB F cs cg}

omit [DecidableEq P] [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype F] [Fintype cg] in
/-- `x⁰` is kept. -/
private theorem x0_congr (h : SameRest θ θ') : x0 c θ' z = x0 c θ z := by
  unfold x0; rw [h.E_eq, h.lamS_eq, h.ws_eq]

omit [Fintype P] [DecidableEq P] [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V]
  [Fintype F] [Fintype cs] [Fintype cg] in
/-- The n-gram vector is kept. -/
private theorem ngram_congr (h : SameRest θ θ') : ngram c θ' z = ngram c θ z := by
  unfold ngram; rw [h.B_eq]

omit [DecidableEq P] [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype cg] in
/-- The outputs of `g_pre` are kept. -/
private theorem gpre_congr (h : SameRest θ θ') : gpre c θ' z = gpre c θ z := by
  funext t
  unfold gpre
  rw [x0_congr h, h.γ_eq, h.Apre_eq, h.Bpre_eq, h.bpre_eq]

omit [DecidableEq P] [DecidableEq pl] [Fintype V] [Fintype F] [Fintype cs] [Fintype cg] in
/-- The second assignment of a layer is kept. -/
private theorem mlpStep_congr (h : SameRest θ θ') (j : Fin 11) (x : Stream n P pl) :
    mlpStep c θ' j (θ'.rm j) (θ'.pm j) x = mlpStep c θ j (θ.rm j) (θ.pm j) x := by
  unfold mlpStep
  rw [h.rm_eq, h.pm_eq, h.Wr_eq, h.Ww_eq]

omit [DecidableEq P] [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype cg] in
/-- `c⁰` is kept. -/
private theorem c0_congr (h : SameRest θ θ') : c0 c θ' z = c0 c θ z := by
  unfold c0; rw [x0_congr h, ngram_congr h, gpre_congr h]

omit [DecidableEq P] [Fintype V] [Fintype cg] in
/-- The stream after layer 0 is kept. -/
private theorem h0_congr (h : SameRest θ θ') : h0 c θ' z = h0 c θ z := by
  have hb : hbar0 c θ' z = hbar0 c θ z := by
    unfold hbar0
    rw [c0_congr h, x0_congr h, gpre_congr h, h.ra_eq, h.pa_eq, h.a0_eq]
  unfold h0
  rw [hb, mlpStep_congr h]

omit [DecidableEq P] in
/-- **Propagation for the maps of the value embeddings.** `θ'` agrees with `θ` in all that no
map of this file changes; the sublayers of the layers 1, 2 and 8, each with its own value
embedding, are kept; the products of `μ_6` and `μ_7` with `E^(10)` and the other `μ_k` are kept;
and the sum of the final mix is kept. Then `F_θ(z)` is kept. -/
private theorem forward_congr_tables (h : SameRest θ θ')
    (attn1 : attnNarrow c θ'.a1 (θ'.a1.s1 * θ'.pa 1) (normS c (h0 c θ z))
        (auxNarrow (gatedVE c (θ'.Γs 0) (θ'.Γu 0) (h0 c θ z) (rowsOf z θ'.Ev1)))
        (some fun t i => gpre c θ z t (Sum.inl (0, i)))
      = attnNarrow c θ.a1 (θ.a1.s1 * θ.pa 1) (normS c (h0 c θ z))
        (auxNarrow (gatedVE c (θ.Γs 0) (θ.Γu 0) (h0 c θ z) (rowsOf z θ.Ev1)))
        (some fun t i => gpre c θ z t (Sum.inl (0, i))))
    (attn2 : attnPaired c θ'.a2 (θ'.a2.s1 * θ'.pa 2) (normS c (h1 c θ z))
        (auxWide (gatedVE c (θ'.Γs 1) (θ'.Γu 1) (h1 c θ z) (rowsOf z θ'.Ev2)))
      = attnPaired c θ.a2 (θ.a2.s1 * θ.pa 2) (normS c (h1 c θ z))
        (auxWide (gatedVE c (θ.Γs 1) (θ.Γu 1) (h1 c θ z) (rowsOf z θ.Ev2))))
    (attn8 : attnNarrow c θ'.a8 (θ'.a8.s1 * θ'.pa 8) (normS c (c7 c θ z))
        (auxNarrow (gatedVE c (θ'.Γs 2) (θ'.Γu 2) (c7 c θ z) (rowsOf z θ'.Ev8))) none
      = attnNarrow c θ.a8 (θ.a8.s1 * θ.pa 8) (normS c (c7 c θ z))
        (auxNarrow (gatedVE c (θ.Γs 2) (θ.Γu 2) (c7 c θ z) (rowsOf z θ.Ev8))) none)
    (mu : ∀ (φ : F → ℝ) (k : Fin 14), k ≠ 6 → k ≠ 7 →
      (φ ᵥ* θ'.Bmu) k + θ'.bmu k = (φ ᵥ* θ.Bmu) k + θ.bmu k)
    (mu6 : ∀ (φ : F → ℝ) (v : V) (ch : Chan P pl),
      ((φ ᵥ* θ'.Bmu) 6 + θ'.bmu 6) * θ'.Ev10 v ch = ((φ ᵥ* θ.Bmu) 6 + θ.bmu 6) * θ.Ev10 v ch)
    (mu7 : ∀ (φ : F → ℝ) (v : V) (ch : Chan P pl),
      ((φ ᵥ* θ'.Bmu) 7 + θ'.bmu 7) * θ'.Ev10 v ch = ((φ ᵥ* θ.Bmu) 7 + θ.bmu 7) * θ.Ev10 v ch)
    (mix : ∀ (φ : F → ℝ) (s : Fin 10 → ℝ) (v : V) (ch : Chan P pl),
      ∑ k, wt θ' φ (ch.1, ch.2.1) k * srcRow θ' s v ch k
        = ∑ k, wt θ φ (ch.1, ch.2.1) k * srcRow θ s v ch k) :
    forward c θ' z = forward c θ z := by
  have hx0 : x0 c θ' z = x0 c θ z := x0_congr h
  have hng : ngram c θ' z = ngram c θ z := ngram_congr h
  have hpre : gpre c θ' z = gpre c θ z := gpre_congr h
  have hc0 : c0 c θ' z = c0 c θ z := c0_congr h
  have hh0 : h0 c θ' z = h0 c θ z := h0_congr h
  have hh1 : h1 c θ' z = h1 c θ z := by
    have hb : hbar1 c θ' z = hbar1 c θ z := by
      unfold hbar1
      rw [hh0, hx0, hng, hpre, attn1, h.ra_eq]
    unfold h1
    rw [hb, mlpStep_congr h]
  have hh2 : h2 c θ' z = h2 c θ z := by
    have hb : hbar2 c θ' z = hbar2 c θ z := by
      unfold hbar2
      rw [hh1, hx0, hpre, attn2, h.ra_eq]
    unfold h2
    rw [hb, mlpStep_congr h]
  have hc3 : c3 c θ' z = c3 c θ z := by
    have hb : hbar3 c θ' z = hbar3 c θ z := by
      unfold hbar3
      rw [hh2, hpre, h.ra_eq, h.pa_eq, h.a3_eq]
    unfold c3
    rw [hb, mlpStep_congr h]
  have hpost : gpost c θ' z = gpost c θ z := by
    funext t
    unfold gpost
    rw [hc3, h.γ_eq, h.Apost_eq, h.Bpost_eq, h.bpost_eq]
  have hh4 : h4 c θ' z = h4 c θ z := by
    have hb : hbar4 c θ' z = hbar4 c θ z := by
      unfold hbar4
      rw [hc3, hx0, hng, hpost, h.ra_eq]
    unfold h4
    rw [hb, mlpStep_congr h]
  have hh5 : h5 c θ' z = h5 c θ z := by
    have hb : hbar5 c θ' z = hbar5 c θ z := by
      unfold hbar5
      rw [hh4, hx0, hng, hpost, h.ra_eq, h.pa_eq, h.a5_eq]
    unfold h5
    rw [hb, mlpStep_congr h]
  have hh6 : h6 c θ' z = h6 c θ z := by
    have hb : hbar6 c θ' z = hbar6 c θ z := by
      unfold hbar6
      rw [hh5, hc3, hpost, h.lamK_eq]
    unfold h6
    rw [hb, mlpStep_congr h]
  have hc7 : c7 c θ' z = c7 c θ z := by
    have hb : hbar7 c θ' z = hbar7 c θ z := by
      unfold hbar7
      rw [hh6, hx0, hpost, h.ra_eq]
    unfold c7
    rw [hb, h.rm_eq]
  have hh8 : h8 c θ' z = h8 c θ z := by
    have hb : hbar8 c θ' z = hbar8 c θ z := by
      unfold hbar8
      rw [hc7, attn8, h.ra_eq]
    unfold h8
    rw [hb, h.rm_eq, h.pm_eq, h.Wr_eq, h.Ww_eq]
  have hc9 : c9 c θ' z = c9 c θ z := by
    have hb : hbar9 c θ' z = hbar9 c θ z := by
      unfold hbar9
      rw [hh8, hng, hpost, h.ra_eq]
    unfold c9
    rw [hb, mlpStep_congr h]
  have hmu : ∀ t k, k ≠ 6 → k ≠ 7 → muNet c θ' z t k = muNet c θ z t k := by
    intro t k h6 h7
    unfold muNet
    rw [hc9, h.Amu_eq, Pi.smul_apply, Pi.smul_apply, Pi.add_apply, Pi.add_apply, mu _ k h6 h7]
  have hmu6 : ∀ t v ch, muNet c θ' z t 6 * θ'.Ev10 v ch = muNet c θ z t 6 * θ.Ev10 v ch := by
    intro t v ch
    unfold muNet
    rw [hc9, h.Amu_eq, Pi.smul_apply, Pi.smul_apply, Pi.add_apply, Pi.add_apply, smul_eq_mul,
      smul_eq_mul, mul_assoc, mul_assoc, mu6]
  have hmu7 : ∀ t v ch, muNet c θ' z t 7 * θ'.Ev10 v ch = muNet c θ z t 7 * θ.Ev10 v ch := by
    intro t v ch
    unfold muNet
    rw [hc9, h.Amu_eq, Pi.smul_apply, Pi.smul_apply, Pi.add_apply, Pi.add_apply, smul_eq_mul,
      smul_eq_mul, mul_assoc, mul_assoc, mu7]
  have haux : aux10 c θ' z = aux10 c θ z := by
    funext t i e
    have hm : (if i.1 = 0 then muNet c θ' z t 6 else muNet c θ' z t 7) * θ'.Ev10 (z t) (i, e)
        = (if i.1 = 0 then muNet c θ z t 6 else muNet c θ z t 7) * θ.Ev10 (z t) (i, e) := by
      split_ifs
      · exact hmu6 t _ _
      · exact hmu7 t _ _
    unfold aux10
    rw [hm, hc0, hc7, hc9, hmu t 0 (by decide) (by decide), hmu t 1 (by decide) (by decide),
      hmu t 2 (by decide) (by decide)]
  have hxp : xPrime c θ' z = xPrime c θ z := by
    funext t
    unfold xPrime
    rw [hc0, hc7, hc9, hmu t 5 (by decide) (by decide), hmu t 3 (by decide) (by decide),
      hmu t 4 (by decide) (by decide)]
  have hxs : xSecond c θ' z = xSecond c θ z := by
    funext t
    unfold xSecond
    rw [hxp, hc0, hc7, hng, haux, hpost, h.a10_eq, hmu t 8 (by decide) (by decide),
      hmu t 9 (by decide) (by decide), hmu t 10 (by decide) (by decide),
      hmu t 11 (by decide) (by decide)]
  have hn10 : n10 c θ' z = n10 c θ z := by
    unfold n10; rw [hxs]
  have hh10 : h10 c θ' z = h10 c θ z := by
    funext t
    unfold h10
    rw [hxs, hn10, h.Wr_eq, h.Ww_eq, hmu t 12 (by decide) (by decide),
      hmu t 13 (by decide) (by decide)]
  have hsum : ∀ (θ₁ : Params P pl hid V NB F cs cg) (t : Fin n) (ch : Chan P pl),
      ∑ k, mixWeight c θ₁ z t k (ch.1, ch.2.1) * source c θ₁ z k t ch
        = ∑ k, wt θ₁ (feats c.act θ₁.Anu (h10 c θ₁ z t)) (ch.1, ch.2.1) k
            * srcRow θ₁ (fun k => source c θ₁ z k t ch) (z t) ch k := by
    intro θ₁ t ch
    refine Finset.sum_congr rfl fun k _ => ?_
    have hw : mixWeight c θ₁ z t k (ch.1, ch.2.1)
        = wt θ₁ (feats c.act θ₁.Anu (h10 c θ₁ z t)) (ch.1, ch.2.1) k := rfl
    have hs : source c θ₁ z k t ch = srcRow θ₁ (fun k => source c θ₁ z k t ch) (z t) ch k := by
      fin_cases k <;> rfl
    rw [hw, ← hs]
  have hrow : ∀ (t : Fin n) (ch : Chan P pl),
      srcRow θ' (fun k => source c θ' z k t ch) (z t) ch
        = srcRow θ' (fun k => source c θ z k t ch) (z t) ch := by
    intro t ch
    have h0' : source c θ' z 0 = source c θ z 0 := hc0
    have h1' : source c θ' z 1 = source c θ z 1 := hc7
    have h2' : source c θ' z 2 = source c θ z 2 := hc9
    have h4' : source c θ' z 4 = source c θ z 4 := hc3
    have h8' : source c θ' z 8 = source c θ z 8 := hn10
    have h9' : source c θ' z 9 = source c θ z 9 := congrArg (normS c) hc7
    unfold srcRow
    simp only [h0', h1', h2', h4', h8', h9']
  have hxf : xFinal c θ' z = xFinal c θ z := by
    funext t ch
    unfold xFinal
    rw [hsum θ', hsum θ, hrow, hh10, h.Anu_eq, mix]
  unfold forward
  rw [hxf, h.D_eq]

end Congr

section Scale

omit [Fintype P] [DecidableEq P] [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V]
  [Fintype cs] [Fintype cg] in
/-- Step 2 (iii): `ν_k + δ_{k,g}` is multiplied by `s k`. -/
private theorem wt_scaleNu (φ : F → ℝ) (g : Head P × Fin 2) (s : Fin 10 → ℝ) (k : Fin 10) :
    wt (θ.scaleNu s) φ g k = s k * wt θ φ g k := by
  have h1 : (φ ⬝ᵥ fun f => θ.Bnu f k * s k + θ.Δ f k g * s k)
      = s k * (φ ⬝ᵥ fun f => θ.Bnu f k + θ.Δ f k g) := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  unfold wt Params.scaleNu
  dsimp only
  rw [h1]
  ring

omit [Fintype P] [DecidableEq P] [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V]
  [Fintype cs] [Fintype cg] in
/-- `ν_k + δ_{k,g}` times `s k` and the source `k` divided by `s k`: the final mix is kept. -/
private theorem mix_scaleNu (θ' : Params P pl hid V NB F cs cg) (r : Fin 10 → ℝ)
    (φ : F → ℝ) (g : Head P × Fin 2) (hw : ∀ k, wt θ' φ g k = wt θ φ g k)
    (x x' : Fin 10 → ℝ) (hx : ∀ k, r k * x' k = x k) :
    ∑ k, wt (θ'.scaleNu r) φ g k * x' k = ∑ k, wt θ φ g k * x k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wt_scaleNu, hw, ← hx k]
  ring

/-- `(κ I)⁻¹ = κ⁻¹ I`. -/
private theorem smul_one_inv {v : Type*} [Fintype v] [DecidableEq v] {κ : ℝ} (hκ : κ ≠ 0) :
    (κ • (1 : Matrix v v ℝ))⁻¹ = κ⁻¹ • 1 := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul, Matrix.one_mul]

/-- `W_V` times `κ` and `W_O` divided by `κ`, as the map `mulVO` with `κ I`. -/
private theorem scaleVO_eq {ch hd q v : Type*} [Fintype v] [DecidableEq v]
    (a : AttnParams ch hd q v) {κ : ℝ} (hκ : κ ≠ 0) :
    a.scaleVO κ = a.mulVO (fun _ => κ • 1) fun _ => (κ • 1)⁻¹ := by
  unfold AttnParams.scaleVO AttnParams.mulVO
  rw [smul_one_inv hκ]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]

/-- `κ I` is invertible for `κ ≠ 0`. -/
private theorem isUnit_det_smul_one {v : Type*} [Fintype v] [DecidableEq v] {κ : ℝ}
    (hκ : κ ≠ 0) : IsUnit (κ • (1 : Matrix v v ℝ)).det := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact (pow_ne_zero _ hκ).isUnit

omit [DecidableEq P] [DecidableEq pl] [Fintype V] [Fintype cs] in
/-- (S2)(d): the gated value embedding is multiplied by `κ`. -/
private theorem gated_scale (Γs Γu : Matrix cg (Head P) ℝ) (x : Stream n P pl)
    (Ev : V → Chan P pl → ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    gatedVE c Γs (κ⁻¹ • Γu) x (rowsOf z fun v => κ • Ev v)
      = fun t => κ • gatedVE c Γs Γu x (rowsOf z Ev) t :=
  funext fun t => gatedVE_smul c Γs Γu x (rowsOf z Ev) hκ t

omit [DecidableEq P] [Fintype V] [Fintype cs] in
/-- (S2)(d): the rows `aux` of a layer with narrow values are multiplied by `κ I`. -/
private theorem auxNarrow_scale (Γs Γu : Matrix cg (Head P) ℝ) (x : Stream n P pl)
    (Ev : V → Chan P pl → ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    auxNarrow (gatedVE c Γs (κ⁻¹ • Γu) x (rowsOf z fun v => κ • Ev v))
      = fun t i => auxNarrow (gatedVE c Γs Γu x (rowsOf z Ev)) t i ᵥ* (κ • 1) := by
  rw [gated_scale c z Γs Γu x Ev hκ]
  funext t i
  rw [Matrix.vecMul_smul, Matrix.vecMul_one]
  rfl

omit [DecidableEq P] [Fintype V] [Fintype cs] in
/-- (S2)(d): the rows `aux` of a layer with wide values are multiplied by `κ I`. -/
private theorem auxWide_scale (Γs Γu : Matrix cg (Head P) ℝ) (x : Stream n P pl)
    (Ev : V → Chan P pl → ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    auxWide (gatedVE c Γs (κ⁻¹ • Γu) x (rowsOf z fun v => κ • Ev v))
      = fun t i => auxWide (gatedVE c Γs Γu x (rowsOf z Ev)) t i ᵥ* (κ • 1) := by
  rw [gated_scale c z Γs Γu x Ev hκ]
  funext t i
  rw [Matrix.vecMul_smul, Matrix.vecMul_one]
  rfl

/-- (S2)(d), layer 1: the values are multiplied by `κ`. -/
private theorem val_scaleVO {ch hd q v : Type*} [Fintype ch] [Fintype v] [DecidableEq v]
    (a : AttnParams ch hd q v) (κ : ℝ) (nr : Fin n → ch → ℝ) (aux : Fin n → hd → v → ℝ)
    (t : Fin n) (i : hd) :
    (a.scaleVO κ).val nr (fun t i => aux t i ᵥ* (κ • 1)) t i = κ • a.val nr aux t i := by
  unfold AttnParams.val AttnParams.scaleVO
  dsimp only
  rw [Matrix.vecMul_smul, Matrix.vecMul_smul, Matrix.vecMul_one, smul_add, smul_comm]

end Scale

section Mix

omit [Fintype P] [DecidableEq P] [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V]
  [Fintype F] [Fintype cs] [Fintype cg] in
/-- The final mix on one channel, split into the sources that no map of this file changes and
the four value embeddings. -/
private theorem sum_split (W s : Fin 10 → ℝ) (v : V) (ch : Chan P pl) :
    ∑ k, W k * srcRow θ s v ch k
      = (W 0 * s 0 + W 1 * s 1 + W 2 * s 2 + W 4 * s 4 + W 8 * s 8 + W 9 * s 9)
        + (W 3 * θ.Ev1 v ch + W 5 * θ.Ev2 v ch + W 7 * θ.Ev8 v ch + W 6 * θ.Ev10 v ch) := by
  have h : ∑ k, W k * srcRow θ s v ch k
      = W 0 * s 0 + (W 1 * s 1 + (W 2 * s 2 + (W 3 * θ.Ev1 v ch + (W 4 * s 4
        + (W 5 * θ.Ev2 v ch + (W 6 * θ.Ev10 v ch + (W 7 * θ.Ev8 v ch + (W 8 * s 8
        + (W 9 * s 9 + 0))))))))) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    rfl
  rw [h]
  ring

omit [DecidableEq P] [DecidableEq pl] [Fintype V] [Fintype cs] in
/-- The gated value embedding of a layer with narrow values reads only the first groups. -/
private theorem auxNarrow_congr (hlead : ∀ k, (c.leadG k).2.1 = 0) (Γs Γu : Matrix cg (Head P) ℝ)
    (x : Stream n P pl) {Ev Ev' : V → Chan P pl → ℝ}
    (h : ∀ v ch, ch.2.1 = 0 → Ev' v ch = Ev v ch) :
    auxNarrow (gatedVE c Γs Γu x (rowsOf z Ev')) = auxNarrow (gatedVE c Γs Γu x (rowsOf z Ev)) := by
  funext t i r
  have := gatedVE_mul c Γs Γu x (rowsOf z Ev) (rowsOf z Ev')
    (fun t k => h _ _ (hlead k)) t (i, (0, r)) 1 ((h _ _ rfl).trans (one_mul _).symm)
  rw [one_mul] at this
  exact this

end Mix

section S2c

/-- The matrix `L j' = blockdiag(1, λ)` for the pair `j' = j`, and `1` for the other pairs. -/
private def pairScale (pl : Type*) [DecidableEq pl] (j : P) (lam : ℝ) (j' : P) :
    Matrix (Wide pl) (Wide pl) ℝ :=
  Matrix.diagonal fun e => if j' = j ∧ e.1 = 1 then lam else 1

omit [Fintype P] in
/-- The inverse of `pairScale` for `λ` is `pairScale` for `1/λ`. -/
private theorem pairScale_mul (j : P) {lam : ℝ} (hlam : lam ≠ 0) (j' : P) :
    pairScale pl j lam j' * pairScale pl j lam⁻¹ j' = 1 := by
  unfold pairScale
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext e
  split_ifs
  · exact mul_inv_cancel₀ hlam
  · exact one_mul 1

omit [Fintype P] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs] [Fintype cg] in
/-- (S2)(c): the change of `W_V` and `W_O` of layer 2 is the map `mulVO` with `pairScale`. -/
private theorem S2c_a2 (j : P) {lam : ℝ} (hlam : lam ≠ 0) :
    (θ.S2c j lam).a2
      = θ.a2.mulVO (fun i => pairScale pl j lam i.2) fun i => (pairScale pl j lam i.2)⁻¹ := by
  have hinv : ∀ j', (pairScale pl j lam j')⁻¹ = pairScale pl j lam⁻¹ j' := fun j' =>
    Matrix.inv_eq_right_inv (pairScale_mul j hlam j')
  unfold Params.S2c AttnParams.mulVO
  dsimp only
  simp only [hinv]
  congr 1
  · funext i
    ext ch e
    unfold pairScale
    rw [Matrix.mul_diagonal, Matrix.of_apply]
    split_ifs
    · exact mul_comm _ _
    · exact (mul_one _).symm
  · funext i
    ext e ch
    unfold pairScale
    rw [Matrix.diagonal_mul, Matrix.of_apply]
    split_ifs
    · rfl
    · exact (one_mul _).symm

omit [Fintype hid] [Fintype V] [Fintype F] [Fintype cs] in
/-- (S2)(c): the rows `aux` of layer 2 are multiplied by `pairScale`. -/
private theorem S2c_aux (j : P) (lam : ℝ) (hlead : ∀ k, (c.leadG k).2.1 = 0)
    (Γs Γu : Matrix cg (Head P) ℝ) (x : Stream n P pl) :
    auxWide (gatedVE c Γs Γu x (rowsOf z (θ.S2c j lam).Ev2))
      = fun t i => auxWide (gatedVE c Γs Γu x (rowsOf z θ.Ev2)) t i ᵥ* pairScale pl j lam i.2 := by
  funext t i e
  unfold pairScale
  rw [Matrix.vecMul_diagonal, mul_comm]
  refine gatedVE_mul c Γs Γu x (rowsOf z θ.Ev2) (rowsOf z (θ.S2c j lam).Ev2) (fun t k => ?_) t
    (i, e) _ ?_
  · unfold rowsOf Params.S2c
    dsimp only
    rw [ite_eq_right (by rw [hlead k]; simp)]
  · unfold rowsOf Params.S2c
    dsimp only
    split_ifs
    · rfl
    · exact (one_mul _).symm

omit [Fintype P] [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype cs]
  [Fintype cg] in
/-- (S2)(c): the sum of the final mix is kept on every channel. -/
private theorem S2c_mix (j : P) {lam : ℝ} (hlam : lam ≠ 0) (hb : θ.bnu 3 ≠ 0) (φ : F → ℝ)
    (s : Fin 10 → ℝ) (v : V) (ch : Chan P pl) :
    ∑ k, wt (θ.S2c j lam) φ (ch.1, ch.2.1) k * srcRow (θ.S2c j lam) s v ch k
      = ∑ k, wt θ φ (ch.1, ch.2.1) k * srcRow θ s v ch k := by
  have hk : ∀ k, k ≠ 5 →
      wt (θ.S2c j lam) φ (ch.1, ch.2.1) k = wt θ φ (ch.1, ch.2.1) k := by
    intro k hk
    unfold wt Params.S2c
    simp only [hk, false_and, ite_false]
  rw [sum_split, sum_split, hk 0 (by decide), hk 1 (by decide), hk 2 (by decide),
    hk 3 (by decide), hk 4 (by decide), hk 6 (by decide), hk 7 (by decide), hk 8 (by decide),
    hk 9 (by decide)]
  congr 1
  by_cases hg : ch.1.2 = j ∧ ch.2.1 = 1
  · have h1 : (θ.S2c j lam).Ev1 v ch
        = θ.Ev1 v ch + (1 - lam) * θ.bnu 5 / θ.bnu 3 * θ.Ev2 v ch := by
      unfold Params.S2c
      exact ite_eq_left hg
    have h2 : (θ.S2c j lam).Ev2 v ch = lam * θ.Ev2 v ch := by
      unfold Params.S2c
      exact ite_eq_left hg
    have h5 : wt (θ.S2c j lam) φ (ch.1, ch.2.1) 5
        = 0.1 * (((φ ⬝ᵥ fun f => θ.Bnu f 5 + θ.Δ f 5 (ch.1, ch.2.1))
            - (1 - lam) * θ.bnu 5 / θ.bnu 3
              * (φ ⬝ᵥ fun f => θ.Bnu f 3 + θ.Δ f 3 (ch.1, ch.2.1))) / lam + θ.bnu 5) := by
      unfold wt Params.S2c
      simp only [hg, and_self, ite_true, add_sub_cancel]
      congr 2
      simp only [dotProduct, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun f _ => by ring
    have h8 : (θ.S2c j lam).Ev8 v ch = θ.Ev8 v ch := rfl
    have h10 : (θ.S2c j lam).Ev10 v ch = θ.Ev10 v ch := rfl
    rw [h1, h2, h5, h8, h10]
    unfold wt
    field_simp
    ring
  · have h1 : (θ.S2c j lam).Ev1 v ch = θ.Ev1 v ch := by
      unfold Params.S2c
      exact ite_eq_right hg
    have h2 : (θ.S2c j lam).Ev2 v ch = θ.Ev2 v ch := by
      unfold Params.S2c
      exact ite_eq_right hg
    have h5 : wt (θ.S2c j lam) φ (ch.1, ch.2.1) 5 = wt θ φ (ch.1, ch.2.1) 5 := by
      unfold wt Params.S2c
      simp only [hg, true_and, ite_false]
    rw [h1, h2, h5]
    rfl

end S2c

/-- **(S2)(c):** the map `Params.S2c` for a pair `j` and `λ ≠ 0`, where `b_ν[3] ≠ 0`. -/
theorem forward_S2c (j : P) {lam : ℝ} (hlam : lam ≠ 0) (hb : θ.bnu 3 ≠ 0)
    (hlead : ∀ k, (c.leadG k).2.1 = 0) : forward c (θ.S2c j lam) z = forward c θ z := by
  refine forward_congr_tables (by constructor <;> rfl) ?_ ?_ rfl (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (S2c_mix θ j hlam hb)
  · rw [auxNarrow_congr c z hlead _ _ _ (Ev := θ.Ev1) (Ev' := (θ.S2c j lam).Ev1)]
    · rfl
    · intro v ch h0
      unfold Params.S2c
      exact ite_eq_right (by rw [h0]; simp)
  · rw [S2c_aux c θ z j lam hlead, S2c_a2 θ j hlam]
    exact attnPaired_mulVO c θ.a2 _ _ _ (pairScale pl j lam) fun j' =>
      Matrix.isUnit_det_of_right_inverse (pairScale_mul j hlam j')

omit [DecidableEq P] in
/-- **(S2)(d), layer 1:** `E^(1)`, `W_V` times `κ`; the rows of `Γ^1` for the embedding, `W_O`
and the output `ν_3` divided by `κ`; where every value of layer 1 has `‖v‖² > 10⁻⁸` before and
after the map. -/
theorem forward_S2d_layer1 {κ : ℝ} (hκ : κ ≠ 0) (hbefore : ValuesAbove1 c θ z)
    (hafter : ValuesAbove1 c
      (Params.scaleNu
        { θ with
          Ev1 := fun v => κ • θ.Ev1 v
          Γu := Function.update θ.Γu 0 (κ⁻¹ • θ.Γu 0)
          a1 := θ.a1.scaleVO κ }
        fun k => if k = 3 then κ⁻¹ else 1) z) :
    forward c
        (Params.scaleNu
          { θ with
            Ev1 := fun v => κ • θ.Ev1 v
            Γu := Function.update θ.Γu 0 (κ⁻¹ • θ.Γu 0)
            a1 := θ.a1.scaleVO κ }
          fun k => if k = 3 then κ⁻¹ else 1) z
      = forward c θ z := by
  refine forward_congr_tables (by constructor <;> rfl) ?_ ?_ ?_ (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_
  · unfold ValuesAbove1 at hafter
    rw [h0_congr (θ := θ) (by constructor <;> rfl)] at hafter
    dsimp only [Params.scaleNu] at hafter ⊢
    rw [Function.update_self, auxNarrow_scale c z _ _ _ _ hκ] at hafter
    rw [Function.update_self, auxNarrow_scale c z _ _ _ _ hκ, scaleVO_eq _ hκ]
    refine attnNarrow_mulVO_some c θ.a1 _ _ _ _ (fun _ => κ) (fun _ => 1)
      (fun _ => one_mem _) hbefore fun t i => ?_
    have h := hafter t i
    rw [val_scaleVO, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← pow_two] at h
    exact h
  · dsimp only [Params.scaleNu]
    rw [Function.update_of_ne (by decide)]
  · dsimp only [Params.scaleNu]
    rw [Function.update_of_ne (by decide)]
  · intro φ s v ch
    refine mix_scaleNu θ _ _ φ _ (fun k => rfl) _ _ fun k => ?_
    fin_cases k <;> simp [srcRow, Params.scaleNu, hκ]

omit [DecidableEq P] in
/-- **(S2)(d), layer 2:** `E^(2)`, `W_V` times `κ`; the rows of `Γ^2` for the embedding, `W_O`
and the output `ν_5` divided by `κ`. -/
theorem forward_S2d_layer2 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        (Params.scaleNu
          { θ with
            Ev2 := fun v => κ • θ.Ev2 v
            Γu := Function.update θ.Γu 1 (κ⁻¹ • θ.Γu 1)
            a2 := θ.a2.scaleVO κ }
          fun k => if k = 5 then κ⁻¹ else 1) z
      = forward c θ z := by
  refine forward_congr_tables (by constructor <;> rfl) ?_ ?_ ?_ (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_
  · dsimp only [Params.scaleNu]
    rw [Function.update_of_ne (by decide)]
  · dsimp only [Params.scaleNu]
    rw [Function.update_self, auxWide_scale c z _ _ _ _ hκ, scaleVO_eq _ hκ]
    exact attnPaired_mulVO c θ.a2 _ _ _ (fun _ => κ • 1) fun _ => isUnit_det_smul_one hκ
  · dsimp only [Params.scaleNu]
    rw [Function.update_of_ne (by decide)]
  · intro φ s v ch
    refine mix_scaleNu θ _ _ φ _ (fun k => rfl) _ _ fun k => ?_
    fin_cases k <;> simp [srcRow, Params.scaleNu, hκ]

omit [DecidableEq P] in
/-- **(S2)(d), layer 8:** `E^(8)`, `W_V` times `κ`; the rows of `Γ^8` for the embedding, `W_O`
and the output `ν_7` divided by `κ`. -/
theorem forward_S2d_layer8 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        (Params.scaleNu
          { θ with
            Ev8 := fun v => κ • θ.Ev8 v
            Γu := Function.update θ.Γu 2 (κ⁻¹ • θ.Γu 2)
            a8 := θ.a8.scaleVO κ }
          fun k => if k = 7 then κ⁻¹ else 1) z
      = forward c θ z := by
  refine forward_congr_tables (by constructor <;> rfl) ?_ ?_ ?_ (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_
  · dsimp only [Params.scaleNu]
    rw [Function.update_of_ne (by decide)]
  · dsimp only [Params.scaleNu]
    rw [Function.update_of_ne (by decide)]
  · dsimp only [Params.scaleNu]
    rw [Function.update_self, auxNarrow_scale c z _ _ _ _ hκ, scaleVO_eq _ hκ]
    exact attnNarrow_mulVO_none c θ.a8 _ _ _ (fun _ => κ • 1) fun _ => isUnit_det_smul_one hκ
  · intro φ s v ch
    refine mix_scaleNu θ _ _ φ _ (fun k => rfl) _ _ fun k => ?_
    fin_cases k <;> simp [srcRow, Params.scaleNu, hκ]

section S4b

/-- The four products of the group `(i, 1)`: `(u M⁻¹ + b) (M T)ᵀ = (u + b) Tᵀ` if `b M = b`. -/
private theorem four_products {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsUnit M.det)
    {b : Fin 4 → ℝ} (hb : b ᵥ* M = b) (u T : Fin 4 → ℝ) :
    ∑ a, 0.1 * ((u ᵥ* M⁻¹) a + b a) * (M *ᵥ T) a = ∑ a, 0.1 * (u a + b a) * T a := by
  have h : (u ᵥ* M⁻¹ + b) ⬝ᵥ (M *ᵥ T) = (u + b) ⬝ᵥ T := by
    rw [Matrix.dotProduct_mulVec, Matrix.add_vecMul, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ hM, Matrix.vecMul_one, hb]
  have h' := congrArg (0.1 * ·) h
  simp only [dotProduct, Finset.mul_sum, Pi.add_apply, ← mul_assoc] at h'
  exact h'

/-- The rows of the four tables of (S4)(b) at the token `v`, on one channel. -/
private def tableStack (θ : Params P pl hid V NB F cs cg) (v : V) (ch : Chan P pl) : Fin 4 → ℝ :=
  fun b => (![θ.Ev1, θ.Ev2, θ.Ev8, θ.Ev10] : Fin 4 → V → Chan P pl → ℝ) b v ch

omit [Fintype P] [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype cs]
  [Fintype cg] in
/-- (S4)(b): the sum of the final mix is kept on every channel. -/
private theorem S4b_mix (i : Head P) (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : IsUnit M.det)
    (hM1 : M 1 = Pi.single 1 1) (hM3 : M 3 = Pi.single 3 1)
    (hb : (fun a => θ.bnu (sourceOf a)) ᵥ* M = fun a => θ.bnu (sourceOf a)) (φ : F → ℝ)
    (s : Fin 10 → ℝ) (v : V) (ch : Chan P pl) :
    ∑ k, wt (θ.S4b i M) φ (ch.1, ch.2.1) k * srcRow (θ.S4b i M) s v ch k
      = ∑ k, wt θ φ (ch.1, ch.2.1) k * srcRow θ s v ch k := by
  by_cases hg : ch.1 = i ∧ ch.2.1 = 1
  · have hg' : (ch.1, ch.2.1) = (i, (1 : Fin 2)) := Prod.ext hg.1 hg.2
    have hk : ∀ k, tableOf k = none →
        wt (θ.S4b i M) φ (ch.1, ch.2.1) k = wt θ φ (ch.1, ch.2.1) k := by
      intro k hk
      unfold wt Params.S4b
      simp only [hk, ite_self]
    have ht : ∀ a, tableOf (sourceOf a) = some a := by decide
    have hw : ∀ a, wt (θ.S4b i M) φ (ch.1, ch.2.1) (sourceOf a)
        = 0.1 * (((fun b => φ ⬝ᵥ fun f => θ.Bnu f (sourceOf b)
            + θ.Δ f (sourceOf b) (ch.1, ch.2.1)) ᵥ* M⁻¹) a + θ.bnu (sourceOf a)) := by
      intro a
      unfold wt Params.S4b
      simp only [hg', ht, ite_true, add_sub_cancel]
      congr 2
      simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun f _ => by ring
    have hT0 : (θ.S4b i M).Ev1 v ch
        = (M *ᵥ tableStack θ v ch) 0 := by
      unfold Params.S4b
      exact ite_eq_left hg
    have hT2 : (θ.S4b i M).Ev8 v ch
        = (M *ᵥ tableStack θ v ch) 2 := by
      unfold Params.S4b
      exact ite_eq_left hg
    have hT1 : (θ.S4b i M).Ev2 v ch
        = (M *ᵥ tableStack θ v ch) 1 := by
      rw [Matrix.mulVec, hM1, single_one_dotProduct]
      rfl
    have hT3 : (θ.S4b i M).Ev10 v ch
        = (M *ᵥ tableStack θ v ch) 3 := by
      rw [Matrix.mulVec, hM3, single_one_dotProduct]
      rfl
    have h4 := four_products hM hb
      (fun b => φ ⬝ᵥ fun f => θ.Bnu f (sourceOf b) + θ.Δ f (sourceOf b) (ch.1, ch.2.1))
      (tableStack θ v ch)
    simp only [← hw] at h4
    rw [Fin.sum_univ_four, Fin.sum_univ_four, ← hT0, ← hT1, ← hT2, ← hT3] at h4
    rw [sum_split, sum_split, hk 0 rfl, hk 1 rfl, hk 2 rfl, hk 4 rfl, hk 8 rfl, hk 9 rfl]
    exact congrArg _ h4
  · have hg' : (ch.1, ch.2.1) ≠ (i, (1 : Fin 2)) := fun h =>
      hg ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have hk : ∀ k, wt (θ.S4b i M) φ (ch.1, ch.2.1) k = wt θ φ (ch.1, ch.2.1) k := by
      intro k
      unfold wt Params.S4b
      simp only [hg', ite_false]
    have h1 : (θ.S4b i M).Ev1 v ch = θ.Ev1 v ch := by
      unfold Params.S4b
      exact ite_eq_right hg
    have h8 : (θ.S4b i M).Ev8 v ch = θ.Ev8 v ch := by
      unfold Params.S4b
      exact ite_eq_right hg
    simp only [hk]
    rw [sum_split, sum_split, h1, h8]
    rfl

end S4b

/-- **(S4)(b):** the map `Params.S4b` for the second group of the slice of a head `i` and an
invertible `4 × 4` matrix `M` whose second and fourth rows are those of the identity, with
`Mᵀ b̄ = b̄` for `b̄ = (b_ν[3], b_ν[5], b_ν[7], b_ν[6])`. -/
theorem forward_S4b (i : Head P) (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : IsUnit M.det)
    (hM1 : M 1 = Pi.single 1 1) (hM3 : M 3 = Pi.single 3 1)
    (hb : (fun a => θ.bnu (sourceOf a)) ᵥ* M = fun a => θ.bnu (sourceOf a))
    (hlead : ∀ k, (c.leadG k).2.1 = 0) : forward c (θ.S4b i M) z = forward c θ z := by
  refine forward_congr_tables (by constructor <;> rfl) ?_ rfl ?_ (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (S4b_mix θ i M hM hM1 hM3 hb)
  · rw [auxNarrow_congr c z hlead _ _ _ (Ev := θ.Ev1) (Ev' := (θ.S4b i M).Ev1)]
    · rfl
    · intro v ch h0
      unfold Params.S4b
      exact ite_eq_right (by rw [h0]; simp)
  · rw [auxNarrow_congr c z hlead _ _ _ (Ev := θ.Ev8) (Ev' := (θ.S4b i M).Ev8)]
    · rfl
    · intro v ch h0
      unfold Params.S4b
      exact ite_eq_right (by rw [h0]; simp)

omit [DecidableEq P] in
/-- **(S5), line 13:** the outputs `μ_6`, `μ_7`, `ν_6` times `κ`, and `E^(10)` divided by
`κ`. -/
theorem forward_S5_line13 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        (Params.scaleNu
          (Params.scaleMu { θ with Ev10 := fun v => κ⁻¹ • θ.Ev10 v }
            fun k => if k = 6 ∨ k = 7 then κ else 1)
          fun k => if k = 6 then κ else 1) z
      = forward c θ z := by
  have hcol : ∀ (φ : F → ℝ) (s : Fin 14 → ℝ) (k : Fin 14),
      (φ ᵥ* fun f k => θ.Bmu f k * s k) k + θ.bmu k * s k = s k * ((φ ᵥ* θ.Bmu) k + θ.bmu k) := by
    intro φ s k
    simp only [Matrix.vecMul, dotProduct, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun f _ => by ring
    · ring
  refine forward_congr_tables (by constructor <;> rfl) rfl rfl rfl ?_ ?_ ?_ ?_
  · intro φ k h6 h7
    refine (hcol φ (fun k => if k = 6 ∨ k = 7 then κ else 1) k).trans ?_
    rw [ite_eq_right (by simp [h6, h7]), one_mul]
  · intro φ v ch
    refine (congrArg (· * (κ⁻¹ * θ.Ev10 v ch))
      (hcol φ (fun k => if k = 6 ∨ k = 7 then κ else 1) 6)).trans ?_
    rw [ite_eq_left (by simp)]
    field_simp
  · intro φ v ch
    refine (congrArg (· * (κ⁻¹ * θ.Ev10 v ch))
      (hcol φ (fun k => if k = 6 ∨ k = 7 then κ else 1) 7)).trans ?_
    rw [ite_eq_left (by simp)]
    field_simp
  · intro φ s v ch
    refine mix_scaleNu θ _ _ φ _ (fun k => rfl) _ _ fun k => ?_
    fin_cases k <;> simp [srcRow, Params.scaleNu, Params.scaleMu, hκ]

end NanoRecord
