import NanoRecord.Model.Sublayers

/-!
# Propagation

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, proof of
Proposition 1, "The maps keep `F_θ`": "a quantity is kept as soon as everything that its
assignment reads is kept. We call this propagation."

`SameLayers c θ θ' z` says that `θ'` and `θ` have the same tables, the same gains `r_a`, `r_m`
and `λ_s`, the same nets `μ` and `ν`, and that every sublayer of `θ'` gives the output of the one
of `θ`: an attention sublayer with its gain `c_ℓ` (so with `s_1` and `p_a`), on the input that
the model with `θ` gives it on the sequence `z`; an MLP times its gain `p_m`, on every input,
where for layer 8 only the sum of its two MLPs times `p_m⁸` is asked. `forward_congr`: then `θ'`
and `θ` give the same output on `z`.

The two gate nets enter as functions of their input (`Params.pre`, `Params.post`, with the gain
`γ`), and the output `κ` of `g_post` only through the product `sig(λ_k) κ`; the weights of the
final mix enter through the columns `w_k^g = B_ν[·, k] + Δ_{·,k,g}`.
-/

namespace NanoRecord

open Matrix Skips

variable {n : ℕ} {P pl hid V NB F cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs] [Fintype cg]

/-- The gate net `g_pre` as a function of its input: `γ (act(x A_pre) B_pre + b_pre)`. -/
noncomputable def Params.pre (θ : Params P pl hid V NB F cs cg) (act : ℝ → ℝ)
    (x : Chan P pl → ℝ) : OutPre P → ℝ :=
  θ.γ • (feats act θ.Apre x ᵥ* θ.Bpre + θ.bpre)

/-- The gate net `g_post` as a function of its input: `γ (act(x A_post) B_post + b_post)`. -/
noncomputable def Params.post (θ : Params P pl hid V NB F cs cg) (act : ℝ → ℝ)
    (x : Chan P pl → ℝ) : OutPost P → ℝ :=
  θ.γ • (feats act θ.Apost x ᵥ* θ.Bpost + θ.bpost)

/-- `θ'` has the tables, gains and small nets of `θ`, and each of its sublayers gives the output
of the one of `θ` (see the head of this file). -/
structure SameLayers (c : Consts n P pl V NB cs cg) (θ θ' : Params P pl hid V NB F cs cg)
    (z : Fin n → V) : Prop where
  /-- the embedding -/
  E_eq : θ'.E = θ.E
  /-- the readout -/
  D_eq : θ'.D = θ.D
  /-- the n-gram table -/
  B_eq : θ'.B = θ.B
  /-- the value embedding of layer 1 -/
  Ev1_eq : θ'.Ev1 = θ.Ev1
  /-- the value embedding of layer 2 -/
  Ev2_eq : θ'.Ev2 = θ.Ev2
  /-- the value embedding of layer 8 -/
  Ev8_eq : θ'.Ev8 = θ.Ev8
  /-- the value embedding of layer 10 -/
  Ev10_eq : θ'.Ev10 = θ.Ev10
  /-- `λ_s` -/
  lamS_eq : θ'.lamS = θ.lamS
  /-- `w_s` -/
  ws_eq : θ'.ws = θ.ws
  /-- the rows of `Γ` for the stream -/
  Γs_eq : θ'.Γs = θ.Γs
  /-- the rows of `Γ` for the embedding -/
  Γu_eq : θ'.Γu = θ.Γu
  /-- the gains `r_a` -/
  ra_eq : θ'.ra = θ.ra
  /-- the gains `r_m` -/
  rm_eq : θ'.rm = θ.rm
  /-- the gate net `g_pre`, as a function -/
  pre_eq : ∀ x, θ'.pre c.act x = θ.pre c.act x
  /-- the outputs of the gate net `g_post` other than `κ`, as functions -/
  post_eq : ∀ x o, o ≠ OutPost.κ → θ'.post c.act x o = θ.post c.act x o
  /-- the product `sig(λ_k) κ`, as a function -/
  kappa_eq : ∀ x, sig θ'.lamK * θ'.post c.act x OutPost.κ = sig θ.lamK * θ.post c.act x OutPost.κ
  /-- `A_μ` -/
  Amu_eq : θ'.Amu = θ.Amu
  /-- `B_μ` -/
  Bmu_eq : θ'.Bmu = θ.Bmu
  /-- `b_μ` -/
  bmu_eq : θ'.bmu = θ.bmu
  /-- `A_ν` -/
  Anu_eq : θ'.Anu = θ.Anu
  /-- `b_ν` -/
  bnu_eq : θ'.bnu = θ.bnu
  /-- the columns `w_k^g = B_ν[·, k] + Δ_{·,k,g}` -/
  mixw_eq : ∀ f k g, θ'.Bnu f k + θ'.Δ f k g = θ.Bnu f k + θ.Δ f k g
  /-- the attention sublayer of layer 0 -/
  attn0 : attnPaired c θ'.a0 (θ'.a0.s1 * θ'.pa 0) (normS c (c0 c θ z)) 0
    = attnPaired c θ.a0 (θ.a0.s1 * θ.pa 0) (normS c (c0 c θ z)) 0
  /-- the attention sublayer of layer 1 -/
  attn1 : attnNarrow c θ'.a1 (θ'.a1.s1 * θ'.pa 1) (normS c (h0 c θ z))
      (auxNarrow (gatedVE c (θ.Γs 0) (θ.Γu 0) (h0 c θ z) (rowsOf z θ.Ev1)))
      (some fun t i => gpre c θ z t (OutPre.α1 i))
    = attnNarrow c θ.a1 (θ.a1.s1 * θ.pa 1) (normS c (h0 c θ z))
      (auxNarrow (gatedVE c (θ.Γs 0) (θ.Γu 0) (h0 c θ z) (rowsOf z θ.Ev1)))
      (some fun t i => gpre c θ z t (OutPre.α1 i))
  /-- the attention sublayer of layer 2 -/
  attn2 : attnPaired c θ'.a2 (θ'.a2.s1 * θ'.pa 2) (normS c (h1 c θ z))
      (auxWide (gatedVE c (θ.Γs 1) (θ.Γu 1) (h1 c θ z) (rowsOf z θ.Ev2)))
    = attnPaired c θ.a2 (θ.a2.s1 * θ.pa 2) (normS c (h1 c θ z))
      (auxWide (gatedVE c (θ.Γs 1) (θ.Γu 1) (h1 c θ z) (rowsOf z θ.Ev2)))
  /-- the attention sublayer of layer 3 -/
  attn3 : attnWide c θ'.a3 (θ'.a3.s1 * θ'.pa 3) (normS c (h2 c θ z)) 0
      (some fun t i => gpre c θ z t (OutPre.α3 i)) (fun t i => gpre c θ z t (OutPre.a3 i))
    = attnWide c θ.a3 (θ.a3.s1 * θ.pa 3) (normS c (h2 c θ z)) 0
      (some fun t i => gpre c θ z t (OutPre.α3 i)) (fun t i => gpre c θ z t (OutPre.a3 i))
  /-- the attention sublayer of layer 5 -/
  attn5 : attnPaired c θ'.a5 (θ'.a5.s1 * θ'.pa 5) (normS c (h4 c θ z)) 0
    = attnPaired c θ.a5 (θ.a5.s1 * θ.pa 5) (normS c (h4 c θ z)) 0
  /-- the attention sublayer of layer 8 -/
  attn8 : attnNarrow c θ'.a8 (θ'.a8.s1 * θ'.pa 8) (normS c (c7 c θ z))
      (auxNarrow (gatedVE c (θ.Γs 2) (θ.Γu 2) (c7 c θ z) (rowsOf z θ.Ev8))) none
    = attnNarrow c θ.a8 (θ.a8.s1 * θ.pa 8) (normS c (c7 c θ z))
      (auxNarrow (gatedVE c (θ.Γs 2) (θ.Γu 2) (c7 c θ z) (rowsOf z θ.Ev8))) none
  /-- the attention sublayer of layer 10 -/
  attn10 : attnWide c θ'.a10 θ'.a10.s1 (normS c (c7 c θ z)) (aux10 c θ z) none
      (fun t i => gpost c θ z t (OutPost.a10 i))
    = attnWide c θ.a10 θ.a10.s1 (normS c (c7 c θ z)) (aux10 c θ z) none
      (fun t i => gpost c θ z t (OutPost.a10 i))
  /-- the MLPs of the layers 0 to 6 and 9, with their gains `p_m` -/
  mlp_eq : ∀ j ∈ ({0, 1, 2, 3, 4, 5, 6, 9} : Finset (Fin 11)), ∀ nr,
    θ'.pm j • mlp (θ'.Wr j) (θ'.Ww j) nr = θ.pm j • mlp (θ.Wr j) (θ.Ww j) nr
  /-- the two MLPs of layer 8, with their gain `p_m⁸` -/
  mlp8_eq : ∀ nr, θ'.pm 8 • (mlp (θ'.Wr 7) (θ'.Ww 7) nr + mlp (θ'.Wr 8) (θ'.Ww 8) nr)
    = θ.pm 8 • (mlp (θ.Wr 7) (θ.Ww 7) nr + mlp (θ.Wr 8) (θ.Ww 8) nr)
  /-- the MLP of layer 10 -/
  mlp10_eq : ∀ nr, mlp (θ'.Wr 10) (θ'.Ww 10) nr = mlp (θ.Wr 10) (θ.Ww 10) nr

omit [DecidableEq P] in
/-- **Propagation.** If `θ'` has the tables, gains and small nets of `θ` and each of its
sublayers gives the output of the one of `θ`, the two parameters give the same output. -/
theorem forward_congr (c : Consts n P pl V NB cs cg) (θ θ' : Params P pl hid V NB F cs cg)
    (z : Fin n → V) (h : SameLayers c θ θ' z) : forward c θ' z = forward c θ z := by
  have hx0 : x0 c θ' z = x0 c θ z := by
    unfold x0; rw [h.E_eq, h.lamS_eq, h.ws_eq]
  have hng : ngram c θ' z = ngram c θ z := by
    unfold ngram; rw [h.B_eq]
  have hpre : gpre c θ' z = gpre c θ z := by
    funext t
    change θ'.pre c.act (x0 c θ' z t) = θ.pre c.act (x0 c θ z t)
    rw [hx0, h.pre_eq]
  have hstep : ∀ j ∈ ({0, 1, 2, 3, 4, 5, 6, 9} : Finset (Fin 11)), ∀ x : Stream n P pl,
      mlpStep c θ' j (θ'.rm j) (θ'.pm j) x = mlpStep c θ j (θ.rm j) (θ.pm j) x := by
    intro j hj x
    funext t
    unfold mlpStep
    rw [h.rm_eq, h.mlp_eq j hj]
  have hc0 : c0 c θ' z = c0 c θ z := by
    unfold c0; rw [hx0, hng, hpre]
  have hb0 : hbar0 c θ' z = hbar0 c θ z := by
    unfold hbar0; rw [hc0, hx0, hpre, h.ra_eq, h.attn0]
  have hh0 : h0 c θ' z = h0 c θ z := by
    unfold h0; rw [hb0, hstep 0 (by decide)]
  have hb1 : hbar1 c θ' z = hbar1 c θ z := by
    unfold hbar1
    rw [hh0, hx0, hng, hpre, h.ra_eq, h.Γs_eq, h.Γu_eq, h.Ev1_eq]
    have := h.attn1
    simp only [OutPre.α1] at this
    rw [this]
  have hh1 : h1 c θ' z = h1 c θ z := by
    unfold h1; rw [hb1, hstep 1 (by decide)]
  have hb2 : hbar2 c θ' z = hbar2 c θ z := by
    unfold hbar2
    rw [hh1, hx0, hpre, h.ra_eq, h.Γs_eq, h.Γu_eq, h.Ev2_eq, h.attn2]
  have hh2 : h2 c θ' z = h2 c θ z := by
    unfold h2; rw [hb2, hstep 2 (by decide)]
  have hb3 : hbar3 c θ' z = hbar3 c θ z := by
    unfold hbar3
    rw [hh2, hpre, h.ra_eq]
    have := h.attn3
    simp only [OutPre.α3, OutPre.a3] at this
    rw [this]
  have hc3 : c3 c θ' z = c3 c θ z := by
    unfold c3; rw [hb3, hstep 3 (by decide)]
  have hpost : ∀ t o, o ≠ OutPost.κ → gpost c θ' z t o = gpost c θ z t o := by
    intro t o ho
    change θ'.post c.act (c3 c θ' z t) o = θ.post c.act (c3 c θ z t) o
    rw [hc3, h.post_eq _ _ ho]
  have hpr : ∀ t (k : Fin 7), k ≠ 6 →
      gpost c θ' z t (Sum.inr k) = gpost c θ z t (Sum.inr k) := fun t k hk =>
    hpost t _ fun hh => hk (Sum.inr.inj hh)
  have hpl : ∀ t (i : Head P),
      gpost c θ' z t (Sum.inl i) = gpost c θ z t (Sum.inl i) := fun t i =>
    hpost t _ fun hh => by cases hh
  have hka : ∀ t, sig θ'.lamK * gpost c θ' z t (Sum.inr 6)
      = sig θ.lamK * gpost c θ z t (Sum.inr 6) := by
    intro t
    change sig θ'.lamK * θ'.post c.act (c3 c θ' z t) OutPost.κ
      = sig θ.lamK * θ.post c.act (c3 c θ z t) OutPost.κ
    rw [hc3, h.kappa_eq]
  have hb4 : hbar4 c θ' z = hbar4 c θ z := by
    funext t
    unfold hbar4
    rw [hc3, hx0, hng, h.ra_eq, hpr t 0 (by decide), hpr t 3 (by decide)]
  have hh4 : h4 c θ' z = h4 c θ z := by
    unfold h4; rw [hb4, hstep 4 (by decide)]
  have hb5 : hbar5 c θ' z = hbar5 c θ z := by
    funext t
    unfold hbar5
    rw [hh4, hx0, hng, h.ra_eq, h.attn5, hpr t 1 (by decide), hpr t 4 (by decide)]
  have hh5 : h5 c θ' z = h5 c θ z := by
    unfold h5; rw [hb5, hstep 5 (by decide)]
  have hb6 : hbar6 c θ' z = hbar6 c θ z := by
    funext t
    unfold hbar6
    rw [hh5, hc3, hka t]
  have hh6 : h6 c θ' z = h6 c θ z := by
    unfold h6; rw [hb6, hstep 6 (by decide)]
  have hb7 : hbar7 c θ' z = hbar7 c θ z := by
    funext t
    unfold hbar7
    rw [hh6, hx0, h.ra_eq, hpr t 2 (by decide)]
  have hc7 : c7 c θ' z = c7 c θ z := by
    unfold c7; rw [hb7, h.rm_eq]
  have hb8 : hbar8 c θ' z = hbar8 c θ z := by
    unfold hbar8
    rw [hc7, h.ra_eq, h.Γs_eq, h.Γu_eq, h.Ev8_eq, h.attn8]
  have hh8 : h8 c θ' z = h8 c θ z := by
    funext t
    unfold h8
    rw [hb8, h.rm_eq, h.mlp8_eq]
  have hb9 : hbar9 c θ' z = hbar9 c θ z := by
    funext t
    unfold hbar9
    rw [hh8, hng, h.ra_eq, hpr t 5 (by decide)]
  have hc9 : c9 c θ' z = c9 c θ z := by
    unfold c9; rw [hb9, hstep 9 (by decide)]
  have hmu : muNet c θ' z = muNet c θ z := by
    unfold muNet; rw [hc9, h.Amu_eq, h.Bmu_eq, h.bmu_eq]
  have haux : aux10 c θ' z = aux10 c θ z := by
    unfold aux10; rw [hmu, hc0, hc7, hc9, h.Ev10_eq]
  have hxp : xPrime c θ' z = xPrime c θ z := by
    unfold xPrime; rw [hmu, hc0, hc7, hc9]
  have hgl : (fun (t : Fin n) (i : Head P) => gpost c θ' z t (Sum.inl i))
      = fun t i => gpost c θ z t (Sum.inl i) := by
    funext t i; exact hpl t i
  have hxs : xSecond c θ' z = xSecond c θ z := by
    unfold xSecond
    rw [hmu, hxp, hc0, hc7, hng, haux, hgl]
    have := h.attn10
    simp only [OutPost.a10] at this
    rw [this]
  have hn10 : n10 c θ' z = n10 c θ z := by
    unfold n10; rw [hxs]
  have hh10 : h10 c θ' z = h10 c θ z := by
    funext t
    unfold h10
    rw [hmu, hxs, hn10, h.mlp10_eq]
  have hsrc : source c θ' z = source c θ z := by
    unfold source
    rw [hc0, hc7, hc9, hc3, hn10, h.Ev1_eq, h.Ev2_eq, h.Ev8_eq, h.Ev10_eq]
  have hmix : mixWeight c θ' z = mixWeight c θ z := by
    funext t k g
    unfold mixWeight
    rw [hh10, h.Anu_eq, h.bnu_eq]
    simp only [h.mixw_eq]
  have hxf : xFinal c θ' z = xFinal c θ z := by
    unfold xFinal; rw [hh10, hsrc, hmix]
  unfold forward
  rw [hxf, h.D_eq]

end NanoRecord
