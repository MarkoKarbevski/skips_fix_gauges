import NanoRecord.Model.Propagation

/-!
# The maps on the outputs of the nets keep the function

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Proposition 1
(Symmetries of the record model), first sentence, for the maps of Appendix B that multiply an
output of a gate net or of the net `μ` and undo it in a matrix or in another output:
(S2)(e); (S5), lines 4, 6, 7, 10, 11, and the last map of (S5).

The numbers `κ` of the maps are nonzero real numbers, where the paper has `c > 0`.
-/

namespace NanoRecord

open Matrix Skips

variable {n : ℕ} {P pl hid V NB F cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs] [Fintype cg]
  (c : Consts n P pl V NB cs cg) (θ : Params P pl hid V NB F cs cg) (z : Fin n → V)

/-! ### Propagation around layer 10 -/

/-- What the maps of this file keep before layer 10 and in the final mix. Two parameters `θ'` and
`θ` with this property may still differ in the output `a³` of `g_pre` and the attention parameters
of layer 3, if the sublayer of layer 3 is kept (`layer3`); in the output `ξ⁷` of `g_post` and the
gains `r_a⁷`, `r_m⁷`, if the assignment of `c⁷` is kept (`layer7`); and, with no condition here, in
the output `a¹⁰` of `g_post`, the attention parameters and `W_write` of layer 10 and the net `μ`. -/
private structure SameBefore (c : Consts n P pl V NB cs cg) (θ θ' : Params P pl hid V NB F cs cg) :
    Prop where
  E_eq : θ'.E = θ.E
  D_eq : θ'.D = θ.D
  B_eq : θ'.B = θ.B
  Ev1_eq : θ'.Ev1 = θ.Ev1
  Ev2_eq : θ'.Ev2 = θ.Ev2
  Ev8_eq : θ'.Ev8 = θ.Ev8
  Ev10_eq : θ'.Ev10 = θ.Ev10
  a0_eq : θ'.a0 = θ.a0
  a1_eq : θ'.a1 = θ.a1
  a2_eq : θ'.a2 = θ.a2
  a5_eq : θ'.a5 = θ.a5
  a8_eq : θ'.a8 = θ.a8
  Wr_eq : θ'.Wr = θ.Wr
  Ww_eq : ∀ j, j ≠ 10 → θ'.Ww j = θ.Ww j
  ra_eq : ∀ j, j ≠ 7 → θ'.ra j = θ.ra j
  rm_eq : ∀ j, j ≠ 7 → θ'.rm j = θ.rm j
  pa_eq : θ'.pa = θ.pa
  pm_eq : θ'.pm = θ.pm
  lamS_eq : θ'.lamS = θ.lamS
  lamK_eq : θ'.lamK = θ.lamK
  ws_eq : θ'.ws = θ.ws
  Γs_eq : θ'.Γs = θ.Γs
  Γu_eq : θ'.Γu = θ.Γu
  Anu_eq : θ'.Anu = θ.Anu
  Bnu_eq : θ'.Bnu = θ.Bnu
  bnu_eq : θ'.bnu = θ.bnu
  Δ_eq : θ'.Δ = θ.Δ
  prel_eq : ∀ x (i : Head P), θ'.pre c.act x (Sum.inl (0, i)) = θ.pre c.act x (Sum.inl (0, i))
  prer_eq : ∀ x (k : Fin 5), θ'.pre c.act x (Sum.inr k) = θ.pre c.act x (Sum.inr k)
  post_eq : ∀ x (k : Fin 7), k ≠ 2 → θ'.post c.act x (Sum.inr k) = θ.post c.act x (Sum.inr k)
  layer3 : ∀ nr y : Stream n P pl,
    attnWide c θ'.a3 (θ'.a3.s1 * θ'.pa 3) nr 0
        (some fun t i => θ'.pre c.act (y t) (Sum.inl (1, i)))
        (fun t i => θ'.pre c.act (y t) (Sum.inl (2, i)))
      = attnWide c θ.a3 (θ.a3.s1 * θ.pa 3) nr 0
        (some fun t i => θ.pre c.act (y t) (Sum.inl (1, i)))
        (fun t i => θ.pre c.act (y t) (Sum.inl (2, i)))
  layer7 : ∀ x y w : Chan P pl → ℝ,
    θ'.rm 7 • (θ'.ra 7 • x + θ'.post c.act w (Sum.inr 2) • y)
      = θ.rm 7 • (θ.ra 7 • x + θ.post c.act w (Sum.inr 2) • y)

variable {c θ} in
omit [DecidableEq P] [Fintype V] in
/-- **Propagation up to layer 10:** what layer 10 and the final mix read is kept. -/
private theorem SameBefore.states {θ' : Params P pl hid V NB F cs cg} (h : SameBefore c θ θ') :
    ngram c θ' z = ngram c θ z ∧ c0 c θ' z = c0 c θ z ∧ c3 c θ' z = c3 c θ z
      ∧ c7 c θ' z = c7 c θ z ∧ c9 c θ' z = c9 c θ z := by
  have hx0 : x0 c θ' z = x0 c θ z := by
    unfold x0; rw [h.E_eq, h.lamS_eq, h.ws_eq]
  have hng : ngram c θ' z = ngram c θ z := by
    unfold ngram; rw [h.B_eq]
  have hpl : ∀ t (i : Head P),
      gpre c θ' z t (Sum.inl (0, i)) = gpre c θ z t (Sum.inl (0, i)) := by
    intro t i
    change θ'.pre c.act (x0 c θ' z t) _ = θ.pre c.act (x0 c θ z t) _
    rw [hx0, h.prel_eq]
  have hpr : ∀ t (k : Fin 5), gpre c θ' z t (Sum.inr k) = gpre c θ z t (Sum.inr k) := by
    intro t k
    change θ'.pre c.act (x0 c θ' z t) _ = θ.pre c.act (x0 c θ z t) _
    rw [hx0, h.prer_eq]
  have hstep : ∀ j, j ≠ 7 → j ≠ 10 → ∀ x : Stream n P pl,
      mlpStep c θ' j (θ'.rm j) (θ'.pm j) x = mlpStep c θ j (θ.rm j) (θ.pm j) x := by
    intro j hj hj' x
    unfold mlpStep
    rw [h.rm_eq j hj, h.pm_eq, h.Wr_eq, h.Ww_eq j hj']
  have hc0 : c0 c θ' z = c0 c θ z := by
    unfold c0; simp only [hx0, hng, hpr]
  have hb0 : hbar0 c θ' z = hbar0 c θ z := by
    unfold hbar0; simp only [hc0, hx0, hpr, h.ra_eq 0 (by decide), h.a0_eq, h.pa_eq]
  have hh0 : h0 c θ' z = h0 c θ z := by
    unfold h0; rw [hb0, hstep 0 (by decide) (by decide)]
  have hb1 : hbar1 c θ' z = hbar1 c θ z := by
    unfold hbar1
    simp only [hh0, hx0, hng, hpr, hpl, h.ra_eq 1 (by decide), h.Γs_eq, h.Γu_eq, h.Ev1_eq,
      h.a1_eq, h.pa_eq]
  have hh1 : h1 c θ' z = h1 c θ z := by
    unfold h1; rw [hb1, hstep 1 (by decide) (by decide)]
  have hb2 : hbar2 c θ' z = hbar2 c θ z := by
    unfold hbar2
    simp only [hh1, hx0, hpr, h.ra_eq 2 (by decide), h.Γs_eq, h.Γu_eq, h.Ev2_eq, h.a2_eq,
      h.pa_eq]
  have hh2 : h2 c θ' z = h2 c θ z := by
    unfold h2; rw [hb2, hstep 2 (by decide) (by decide)]
  have hb3 : hbar3 c θ' z = hbar3 c θ z := by
    have hg' : ∀ t, gpre c θ' z t = θ'.pre c.act (x0 c θ z t) := by
      intro t; unfold gpre Params.pre; rw [hx0]
    have hg : ∀ t, gpre c θ z t = θ.pre c.act (x0 c θ z t) := by
      intro t; unfold gpre Params.pre; rfl
    unfold hbar3
    simp only [hg', hg]
    rw [hh2, h.ra_eq 3 (by decide), h.layer3 (normS c (h2 c θ z)) (x0 c θ z)]
  have hc3 : c3 c θ' z = c3 c θ z := by
    unfold c3; rw [hb3, hstep 3 (by decide) (by decide)]
  have hpost : ∀ t (k : Fin 7), k ≠ 2 →
      gpost c θ' z t (Sum.inr k) = gpost c θ z t (Sum.inr k) := by
    intro t k hk
    change θ'.post c.act (c3 c θ' z t) _ = θ.post c.act (c3 c θ z t) _
    rw [hc3, h.post_eq _ k hk]
  have hb4 : hbar4 c θ' z = hbar4 c θ z := by
    funext t
    unfold hbar4
    rw [hc3, hx0, hng, h.ra_eq 4 (by decide), hpost t 0 (by decide), hpost t 3 (by decide)]
  have hh4 : h4 c θ' z = h4 c θ z := by
    unfold h4; rw [hb4, hstep 4 (by decide) (by decide)]
  have hb5 : hbar5 c θ' z = hbar5 c θ z := by
    funext t
    unfold hbar5
    rw [hh4, hx0, hng, h.ra_eq 5 (by decide), h.a5_eq, h.pa_eq, hpost t 1 (by decide),
      hpost t 4 (by decide)]
  have hh5 : h5 c θ' z = h5 c θ z := by
    unfold h5; rw [hb5, hstep 5 (by decide) (by decide)]
  have hb6 : hbar6 c θ' z = hbar6 c θ z := by
    funext t
    unfold hbar6
    rw [hh5, hc3, h.lamK_eq, hpost t 6 (by decide)]
  have hh6 : h6 c θ' z = h6 c θ z := by
    unfold h6; rw [hb6, hstep 6 (by decide) (by decide)]
  have hc7 : c7 c θ' z = c7 c θ z := by
    funext t
    unfold c7 hbar7
    rw [hh6, hx0]
    change θ'.rm 7 • (_ + θ'.post c.act (c3 c θ' z t) (Sum.inr 2) • _) = _
    rw [hc3]
    exact h.layer7 _ _ _
  have hb8 : hbar8 c θ' z = hbar8 c θ z := by
    unfold hbar8
    rw [hc7, h.ra_eq 8 (by decide), h.Γs_eq, h.Γu_eq, h.Ev8_eq, h.a8_eq, h.pa_eq]
  have hh8 : h8 c θ' z = h8 c θ z := by
    unfold h8
    rw [hb8, h.rm_eq 8 (by decide), h.pm_eq, h.Wr_eq, h.Ww_eq 7 (by decide),
      h.Ww_eq 8 (by decide)]
  have hb9 : hbar9 c θ' z = hbar9 c θ z := by
    funext t
    unfold hbar9
    rw [hh8, hng, h.ra_eq 9 (by decide), hpost t 5 (by decide)]
  have hc9 : c9 c θ' z = c9 c θ z := by
    unfold c9; rw [hb9, hstep 9 (by decide) (by decide)]
  exact ⟨hng, hc0, hc3, hc7, hc9⟩

variable {c θ} in
omit [DecidableEq P] in
/-- **Propagation after layer 10:** if also `x''` and the stream after layer 10 are kept, the
function is kept. -/
private theorem SameBefore.forward_eq {θ' : Params P pl hid V NB F cs cg} (h : SameBefore c θ θ')
    (hxs : xSecond c θ' z = xSecond c θ z) (hh10 : h10 c θ' z = h10 c θ z) :
    forward c θ' z = forward c θ z := by
  obtain ⟨-, hc0, hc3, hc7, hc9⟩ := h.states z
  have hn10 : n10 c θ' z = n10 c θ z := by
    unfold n10; rw [hxs]
  have hsrc : source c θ' z = source c θ z := by
    unfold source
    rw [hc0, hc7, hc9, hc3, hn10, h.Ev1_eq, h.Ev2_eq, h.Ev8_eq, h.Ev10_eq]
  have hmix : mixWeight c θ' z = mixWeight c θ z := by
    unfold mixWeight
    rw [hh10, h.Anu_eq, h.bnu_eq, h.Bnu_eq, h.Δ_eq]
  have hxf : xFinal c θ' z = xFinal c θ z := by
    unfold xFinal; rw [hh10, hsrc, hmix]
  unfold forward
  rw [hxf, h.D_eq]

/-- Step 2 (i): the outputs of `x B + b` are multiplied by the factors `s` of the columns of `B`
and of the entries of `b`. -/
private theorem vecMul_add_scale {O : Type*} (ψ : F → ℝ) (B : Matrix F O ℝ) (b s : O → ℝ) (r : ℝ)
    (o : O) :
    (r • (ψ ᵥ* (fun f o => B f o * s o : Matrix F O ℝ) + fun o => b o * s o)) o
      = s o * (r • (ψ ᵥ* B + b)) o := by
  have h1 : (ψ ᵥ* (fun f o => B f o * s o : Matrix F O ℝ)) o = (ψ ᵥ* B) o * s o := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => (mul_assoc _ _ _).symm
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, h1]
  ring

omit [DecidableEq P] [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] in
/-- Step 2 (i) for `g_pre`. -/
private theorem pre_scalePre (act : ℝ → ℝ) (s : OutPre P → ℝ) (x : Chan P pl → ℝ) (o : OutPre P) :
    (θ.scalePre s).pre act x o = s o * θ.pre act x o :=
  vecMul_add_scale _ _ _ _ _ _

omit [DecidableEq P] [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype cs] [Fintype cg] in
/-- Step 2 (i) for `g_post`. -/
private theorem post_scalePost (act : ℝ → ℝ) (s : OutPost P → ℝ) (x : Chan P pl → ℝ)
    (o : OutPost P) : (θ.scalePost s).post act x o = s o * θ.post act x o :=
  vecMul_add_scale _ _ _ _ _ _

variable {c z} in
omit [DecidableEq P] [Fintype V] in
/-- Step 2 (i) for `μ`, where `c⁹` is kept. -/
private theorem muNet_scaleMu {s : Fin 14 → ℝ}
    {θ' : Params P pl hid V NB F cs cg} (hA : θ'.Amu = θ.Amu) (hB : θ'.Bmu = (θ.scaleMu s).Bmu)
    (hb : θ'.bmu = (θ.scaleMu s).bmu) (h9 : c9 c θ' z = c9 c θ z) (t : Fin n) (k : Fin 14) :
    muNet c θ' z t k = s k * muNet c θ z t k := by
  unfold muNet
  rw [h9, hA, hB, hb]
  exact vecMul_add_scale _ _ _ _ _ _

omit [DecidableEq P] [Fintype V] [Fintype hid] [Fintype cs] [Fintype cg] in
/-- A parameter has the layers of itself. The maps below replace some fields of this term. -/
private theorem sameBefore_refl : SameBefore c θ θ where
  E_eq := rfl
  D_eq := rfl
  B_eq := rfl
  Ev1_eq := rfl
  Ev2_eq := rfl
  Ev8_eq := rfl
  Ev10_eq := rfl
  a0_eq := rfl
  a1_eq := rfl
  a2_eq := rfl
  a5_eq := rfl
  a8_eq := rfl
  Wr_eq := rfl
  Ww_eq _ _ := rfl
  ra_eq _ _ := rfl
  rm_eq _ _ := rfl
  pa_eq := rfl
  pm_eq := rfl
  lamS_eq := rfl
  lamK_eq := rfl
  ws_eq := rfl
  Γs_eq := rfl
  Γu_eq := rfl
  Anu_eq := rfl
  Bnu_eq := rfl
  bnu_eq := rfl
  Δ_eq := rfl
  prel_eq _ _ := rfl
  prer_eq _ _ := rfl
  post_eq _ _ _ := rfl
  layer3 _ _ := rfl
  layer7 _ _ _ := rfl

omit [DecidableEq P] [Fintype V] in
/-- `g_post(c³_t)` as a function of `c³_t`. -/
private theorem gpost_eq_post (t : Fin n) : gpost c θ z t = θ.post c.act (c3 c θ z t) := by
  unfold gpost Params.post; rfl

omit [DecidableEq P] [Fintype V] in
/-- `x'` is kept if the states and the outputs `μ_3, μ_4, μ_5` are kept. -/
private theorem xPrime_kept {θ' : Params P pl hid V NB F cs cg} (h : SameBefore c θ θ')
    (h3 : ∀ t, muNet c θ' z t 3 = muNet c θ z t 3) (h4 : ∀ t, muNet c θ' z t 4 = muNet c θ z t 4)
    (h5 : ∀ t, muNet c θ' z t 5 = muNet c θ z t 5) : xPrime c θ' z = xPrime c θ z := by
  obtain ⟨-, hc0, -, hc7, hc9⟩ := h.states z
  unfold xPrime
  simp only [h3, h4, h5, hc0, hc7, hc9]

omit [DecidableEq P] [Fintype V] in
/-- `aux` of layer 10 is kept if the states and the outputs `μ_0, μ_1, μ_2, μ_6, μ_7` are kept. -/
private theorem aux10_kept {θ' : Params P pl hid V NB F cs cg} (h : SameBefore c θ θ')
    (hk : ∀ t, ∀ k ∈ ({0, 1, 2, 6, 7} : Finset (Fin 14)), muNet c θ' z t k = muNet c θ z t k) :
    aux10 c θ' z = aux10 c θ z := by
  obtain ⟨-, hc0, -, hc7, hc9⟩ := h.states z
  unfold aux10
  simp only [hk _ 0 (by decide), hk _ 1 (by decide), hk _ 2 (by decide), hk _ 6 (by decide),
    hk _ 7 (by decide), hc0, hc7, hc9, h.Ev10_eq]

omit [DecidableEq P] [Fintype V] in
/-- `x''` is kept if the states, the sum `μ_8 x' + μ_10 c⁰`, the product `μ_9 Attn₁₀` and the
output `μ_11` are kept. -/
private theorem xSecond_kept {θ' : Params P pl hid V NB F cs cg} (h : SameBefore c θ θ')
    (h8 : ∀ t, muNet c θ' z t 8 • xPrime c θ' z t + muNet c θ' z t 10 • c0 c θ z t
      = muNet c θ z t 8 • xPrime c θ z t + muNet c θ z t 10 • c0 c θ z t)
    (h9 : ∀ t, muNet c θ' z t 9 • attnWide c θ'.a10 θ'.a10.s1 (normS c (c7 c θ z))
          (aux10 c θ' z) none (fun t i => θ'.post c.act (c3 c θ z t) (Sum.inl i)) t
      = muNet c θ z t 9 • attnWide c θ.a10 θ.a10.s1 (normS c (c7 c θ z))
          (aux10 c θ z) none (fun t i => θ.post c.act (c3 c θ z t) (Sum.inl i)) t)
    (h11 : ∀ t, muNet c θ' z t 11 = muNet c θ z t 11) :
    xSecond c θ' z = xSecond c θ z := by
  obtain ⟨hng, hc0, hc3, hc7, -⟩ := h.states z
  funext t
  unfold xSecond
  simp only [gpost_eq_post]
  rw [hng, hc0, hc3, hc7, h9 t, h11 t, add_right_comm (muNet c θ' z t 8 • _), h8 t,
    add_right_comm (muNet c θ z t 8 • _)]

omit [DecidableEq P] [Fintype V] in
/-- The stream after layer 10 is kept if `x''`, the output `μ_12` and the product
`μ_13 Mlp₁₀` are kept. -/
private theorem h10_kept {θ' : Params P pl hid V NB F cs cg}
    (hxs : xSecond c θ' z = xSecond c θ z) (h12 : ∀ t, muNet c θ' z t 12 = muNet c θ z t 12)
    (h13 : ∀ t nr, muNet c θ' z t 13 • mlp (θ'.Wr 10) (θ'.Ww 10) nr
      = muNet c θ z t 13 • mlp (θ.Wr 10) (θ.Ww 10) nr) : h10 c θ' z = h10 c θ z := by
  have hn10 : n10 c θ' z = n10 c θ z := by
    unfold n10; rw [hxs]
  unfold h10
  simp only [hxs, hn10, h12, h13]

omit [DecidableEq P] [Fintype V] in
/-- One output of `μ`: it reads its own column and entry. -/
private theorem muNet_apply (t : Fin n) (k : Fin 14) :
    muNet c θ z t k
      = 0.1 * (feats c.act θ.Amu (c9 c θ z t) ⬝ᵥ (fun f => θ.Bmu f k) + θ.bmu k) := by
  unfold muNet; rfl

omit [DecidableEq P] [Fintype V] in
/-- `μ` is kept if `c⁹` and the parameters of the net are kept. -/
private theorem muNet_kept {θ' : Params P pl hid V NB F cs cg} (hA : θ'.Amu = θ.Amu)
    (hB : θ'.Bmu = θ.Bmu) (hb : θ'.bmu = θ.bmu) (h9 : c9 c θ' z = c9 c θ z) :
    muNet c θ' z = muNet c θ z := by
  unfold muNet
  rw [h9, hA, hB, hb]

omit [DecidableEq P] [Fintype V] in
/-- Step 2 (ii): the output `1 + μ_5` is multiplied by `κ`, where `c⁹` is kept. -/
private theorem muNet_scaleMu5 {κ : ℝ} (h9 : c9 c (θ.scaleMu5 κ) z = c9 c θ z) (t : Fin n) :
    1 + muNet c (θ.scaleMu5 κ) z t 5 = κ * (1 + muNet c θ z t 5) := by
  have hB : (fun f => (θ.scaleMu5 κ).Bmu f 5) = κ • fun f => θ.Bmu f 5 := rfl
  have hb : (θ.scaleMu5 κ).bmu 5 = κ * θ.bmu 5 + 10 * (κ - 1) := rfl
  have hA : (θ.scaleMu5 κ).Amu = θ.Amu := rfl
  rw [muNet_apply, muNet_apply, h9, hA, hB, hb, dotProduct_smul, smul_eq_mul]
  ring

omit [DecidableEq P] [Fintype V] in
/-- Step 2 (ii): the outputs `μ_k` with `k ≠ 5` are kept. -/
private theorem muNet_scaleMu5_ne {κ : ℝ} (h9 : c9 c (θ.scaleMu5 κ) z = c9 c θ z) (t : Fin n)
    {k : Fin 14} (hk : k ≠ 5) : muNet c (θ.scaleMu5 κ) z t k = muNet c θ z t k := by
  have hB : (fun f => (θ.scaleMu5 κ).Bmu f k) = fun f => θ.Bmu f k :=
    funext fun f => ite_eq_right hk
  have hb : (θ.scaleMu5 κ).bmu k = θ.bmu k := ite_eq_right hk
  have hA : (θ.scaleMu5 κ).Amu = θ.Amu := rfl
  rw [muNet_apply, muNet_apply, h9, hA, hB, hb]

omit [DecidableEq P] [Fintype V] [Fintype cs] [Fintype cg] in
/-- (S2)(e), layer 10: the values are multiplied by `κ` and `W_O` is divided by `κ`. -/
private theorem attnWide_scaleVO (a : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl))
    (cℓ : ℝ) (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ) (g : Fin n → Head P → ℝ)
    {κ : ℝ} (hκ : κ ≠ 0) :
    attnWide c (a.scaleVO κ) cℓ nr (fun t i => κ • aux t i) none g
      = attnWide c a cℓ nr aux none g := by
  have hdet : IsUnit (κ • (1 : Matrix (Wide pl) (Wide pl) ℝ)).det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact (isUnit_iff_ne_zero.mpr hκ).pow _
  have hinv : (κ • (1 : Matrix (Wide pl) (Wide pl) ℝ))⁻¹ = κ⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hκ, one_smul]
  have h := attnWide_mulVO_none c a cℓ nr aux g (fun _ => κ • 1) fun _ => hdet
  have ha : a.mulVO (fun _ => κ • 1) (fun _ => (κ • 1)⁻¹) = a.scaleVO κ := by
    unfold AttnParams.mulVO AttnParams.scaleVO
    simp only [hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  have hx : (fun (t : Fin n) (i : Head P) => aux t i ᵥ* (κ • (1 : Matrix (Wide pl) (Wide pl) ℝ)))
      = fun t i => κ • aux t i := by
    funext t i
    rw [Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [ha, hx] at h
  exact h

omit [DecidableEq P] in
/-- **(S2)(e):** `W_V` of layer 10 and the outputs `μ_0, μ_1, μ_2, μ_6, μ_7` times `κ`, and
`W_O` of layer 10 divided by `κ`. -/
theorem forward_S2e {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        (Params.scaleMu { θ with a10 := θ.a10.scaleVO κ }
          fun k => if k ∈ ({0, 1, 2, 6, 7} : Finset (Fin 14)) then κ else 1) z
      = forward c θ z := by
  let s : Fin 14 → ℝ := fun k => if k ∈ ({0, 1, 2, 6, 7} : Finset (Fin 14)) then κ else 1
  let θ' := Params.scaleMu { θ with a10 := θ.a10.scaleVO κ } s
  have h : SameBefore c θ θ' := { sameBefore_refl c θ with }
  obtain ⟨-, hc0, -, hc7, hc9⟩ := h.states z
  have hmu : ∀ t k, muNet c θ' z t k = s k * muNet c θ z t k :=
    muNet_scaleMu θ rfl rfl rfl hc9
  have hk : ∀ k, k ∉ ({0, 1, 2, 6, 7} : Finset (Fin 14)) → ∀ t,
      muNet c θ' z t k = muNet c θ z t k := fun k hk t => by
    rw [hmu, show s k = 1 from ite_eq_right hk, one_mul]
  have hκs : ∀ k, k ∈ ({0, 1, 2, 6, 7} : Finset (Fin 14)) → ∀ t,
      muNet c θ' z t k = κ * muNet c θ z t k := fun k hk t => by
    rw [hmu, show s k = κ from ite_eq_left hk]
  have hxp : xPrime c θ' z = xPrime c θ z :=
    xPrime_kept c θ z h (hk 3 (by decide)) (hk 4 (by decide)) (hk 5 (by decide))
  have haux : aux10 c θ' z = fun t i => κ • aux10 c θ z t i := by
    funext t i e
    rw [Pi.smul_apply, smul_eq_mul]
    unfold aux10
    rw [hκs 0 (by decide), hκs 1 (by decide), hκs 2 (by decide), hκs 6 (by decide),
      hκs 7 (by decide), hc0, hc7, hc9, ← mul_ite]
    change κ * _ * θ.Ev10 (z t) (i, e) + _ = _
    ring
  have hxs : xSecond c θ' z = xSecond c θ z := by
    refine xSecond_kept c θ z h (fun t => ?_) (fun t => ?_) (hk 11 (by decide))
    · rw [hxp, hk 8 (by decide), hk 10 (by decide)]
    · rw [haux, hk 9 (by decide)]
      exact congrArg (muNet c θ z t 9 • ·)
        (congrFun (attnWide_scaleVO c θ.a10 θ.a10.s1 _ (aux10 c θ z) _ hκ) t)
  refine h.forward_eq z hxs (h10_kept c θ z hxs (hk 12 (by decide)) fun t nr => ?_)
  rw [hk 13 (by decide)]; rfl

omit [DecidableEq P] in
/-- **(S5), line 4:** the output `μ_9` times `κ`, and `W_O` of layer 10 divided by `κ`. -/
theorem forward_S5_line4 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        (Params.scaleMu { θ with a10 := AttnParams.scaleWO (fun _ => κ) θ.a10 }
          fun k => if k = 9 then κ else 1) z
      = forward c θ z := by
  let s : Fin 14 → ℝ := fun k => if k = 9 then κ else 1
  let θ' := Params.scaleMu { θ with a10 := AttnParams.scaleWO (fun _ => κ) θ.a10 } s
  have h : SameBefore c θ θ' := { sameBefore_refl c θ with }
  have hmu : ∀ t k, muNet c θ' z t k = s k * muNet c θ z t k :=
    muNet_scaleMu θ rfl rfl rfl (h.states z).2.2.2.2
  have hk : ∀ k, k ≠ 9 → ∀ t, muNet c θ' z t k = muNet c θ z t k := fun k hk t => by
    rw [hmu, show s k = 1 from ite_eq_right hk, one_mul]
  have h9 : ∀ t, muNet c θ' z t 9 = κ * muNet c θ z t 9 := fun t => hmu t 9
  have hxp : xPrime c θ' z = xPrime c θ z :=
    xPrime_kept c θ z h (hk 3 (by decide)) (hk 4 (by decide)) (hk 5 (by decide))
  have haux : aux10 c θ' z = aux10 c θ z :=
    aux10_kept c θ z h fun t k hk' => hk k (by rintro rfl; revert hk'; decide) t
  have hxs : xSecond c θ' z = xSecond c θ z := by
    refine xSecond_kept c θ z h (fun t => ?_) (fun t => ?_) (hk 11 (by decide))
    · rw [hxp, hk 8 (by decide), hk 10 (by decide)]
    · rw [haux, h9, mul_comm, mul_smul, ← attnWide_gain]
      exact congrArg (muNet c θ z t 9 • ·)
        (congrFun (attnWide_scaleWO c θ.a10 θ.a10.s1 _ _ _ _ hκ) t)
  refine h.forward_eq z hxs (h10_kept c θ z hxs (hk 12 (by decide)) fun t nr => ?_)
  rw [hk 13 (by decide)]; rfl

omit [DecidableEq P] in
/-- **(S5), line 6:** the output `μ_13` times `κ`, and `W_write` of the MLP of layer 10 divided
by `κ`. -/
theorem forward_S5_line6 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        (Params.scaleMu { θ with Ww := Function.update θ.Ww 10 (κ⁻¹ • θ.Ww 10) }
          fun k => if k = 13 then κ else 1) z
      = forward c θ z := by
  let s : Fin 14 → ℝ := fun k => if k = 13 then κ else 1
  let θ' := Params.scaleMu { θ with Ww := Function.update θ.Ww 10 (κ⁻¹ • θ.Ww 10) } s
  have h : SameBefore c θ θ' :=
    { sameBefore_refl c θ with Ww_eq := fun j hj => Function.update_of_ne hj _ _ }
  have hmu : ∀ t k, muNet c θ' z t k = s k * muNet c θ z t k :=
    muNet_scaleMu θ rfl rfl rfl (h.states z).2.2.2.2
  have hk : ∀ k, k ≠ 13 → ∀ t, muNet c θ' z t k = muNet c θ z t k := fun k hk t => by
    rw [hmu, show s k = 1 from ite_eq_right hk, one_mul]
  have h13 : ∀ t, muNet c θ' z t 13 = κ * muNet c θ z t 13 := fun t => hmu t 13
  have hxp : xPrime c θ' z = xPrime c θ z :=
    xPrime_kept c θ z h (hk 3 (by decide)) (hk 4 (by decide)) (hk 5 (by decide))
  have haux : aux10 c θ' z = aux10 c θ z :=
    aux10_kept c θ z h fun t k hk' => hk k (by rintro rfl; revert hk'; decide) t
  have hxs : xSecond c θ' z = xSecond c θ z := by
    refine xSecond_kept c θ z h (fun t => ?_) (fun t => ?_) (hk 11 (by decide))
    · rw [hxp, hk 8 (by decide), hk 10 (by decide)]
    · rw [haux, hk 9 (by decide)]; rfl
  refine h.forward_eq z hxs (h10_kept c θ z hxs (hk 12 (by decide)) fun t nr => ?_)
  have hW : Function.update θ.Ww 10 (κ⁻¹ • θ.Ww 10) 10 = κ⁻¹ • θ.Ww 10 :=
    Function.update_self _ _ _
  change _ • mlp (θ.Wr 10) (Function.update θ.Ww 10 (κ⁻¹ • θ.Ww 10) 10) nr = _
  rw [hW, mlp_smul_write, h13, smul_smul, mul_right_comm, mul_inv_cancel₀ hκ, one_mul]

omit [DecidableEq P] in
/-- **(S5), line 7, layer 3:** the output `a³_i` times `κ_i`, and `W_{O,i}` of layer 3 divided
by `κ_i`, here for all heads at once. -/
theorem forward_S5_line7_layer3 {κ : Head P → ℝ} (hκ : ∀ i, κ i ≠ 0) :
    forward c
        (Params.scalePre { θ with a3 := AttnParams.scaleWO κ θ.a3 }
          (Sum.elim (fun p => if p.1 = 2 then κ p.2 else 1) fun _ => 1)) z
      = forward c θ z := by
  let s : OutPre P → ℝ := Sum.elim (fun p => if p.1 = 2 then κ p.2 else 1) fun _ => 1
  let θ' := Params.scalePre { θ with a3 := AttnParams.scaleWO κ θ.a3 } s
  have hs : ∀ x o, θ'.pre c.act x o = s o * θ.pre c.act x o := fun x o =>
    pre_scalePre { θ with a3 := AttnParams.scaleWO κ θ.a3 } c.act s x o
  have h1 : ∀ x (i : Head P), θ'.pre c.act x (Sum.inl (1, i)) = θ.pre c.act x (Sum.inl (1, i)) :=
    fun x i => (hs x _).trans (one_mul _)
  have h2 : ∀ x (i : Head P),
      θ'.pre c.act x (Sum.inl (2, i)) = κ i * θ.pre c.act x (Sum.inl (2, i)) := fun x i => hs x _
  have h : SameBefore c θ θ' :=
    { sameBefore_refl c θ with
      prel_eq := fun x i => (hs x _).trans (one_mul _)
      prer_eq := fun x k => (hs x _).trans (one_mul _)
      layer3 := fun nr y => by
        simp only [h1, h2]
        exact attnWide_scaleWO_gate c θ.a3 (θ.a3.s1 * θ.pa 3) nr 0 _ _ hκ }
  have hmu : muNet c θ' z = muNet c θ z := muNet_kept c θ z rfl rfl rfl (h.states z).2.2.2.2
  have hxp : xPrime c θ' z = xPrime c θ z :=
    xPrime_kept c θ z h (fun t => by rw [hmu]) (fun t => by rw [hmu]) fun t => by rw [hmu]
  have haux : aux10 c θ' z = aux10 c θ z := aux10_kept c θ z h fun t k _ => by rw [hmu]
  have hxs : xSecond c θ' z = xSecond c θ z := by
    refine xSecond_kept c θ z h (fun t => ?_) (fun t => ?_) fun t => by rw [hmu]
    · rw [hxp, hmu]
    · rw [haux, hmu]; rfl
  refine h.forward_eq z hxs (h10_kept c θ z hxs (fun t => by rw [hmu]) fun t nr => ?_)
  rw [hmu]; rfl

omit [DecidableEq P] in
/-- **(S5), line 7, layer 10:** the output `a¹⁰_i` times `κ_i`, and `W_{O,i}` of layer 10
divided by `κ_i`, here for all heads at once. -/
theorem forward_S5_line7_layer10 {κ : Head P → ℝ} (hκ : ∀ i, κ i ≠ 0) :
    forward c
        (Params.scalePost { θ with a10 := AttnParams.scaleWO κ θ.a10 } (Sum.elim κ fun _ => 1)) z
      = forward c θ z := by
  let s : OutPost P → ℝ := Sum.elim κ fun _ => 1
  let θ' := Params.scalePost { θ with a10 := AttnParams.scaleWO κ θ.a10 } s
  have hs : ∀ x o, θ'.post c.act x o = s o * θ.post c.act x o := fun x o =>
    post_scalePost { θ with a10 := AttnParams.scaleWO κ θ.a10 } c.act s x o
  have hl : ∀ x (i : Head P), θ'.post c.act x (Sum.inl i) = κ i * θ.post c.act x (Sum.inl i) :=
    fun x i => hs x _
  have hr : ∀ x (k : Fin 7), θ'.post c.act x (Sum.inr k) = θ.post c.act x (Sum.inr k) :=
    fun x k => (hs x _).trans (one_mul _)
  have h : SameBefore c θ θ' :=
    { sameBefore_refl c θ with
      post_eq := fun x k _ => hr x k
      layer7 := fun x y w => by rw [hr]; rfl }
  have hmu : muNet c θ' z = muNet c θ z := muNet_kept c θ z rfl rfl rfl (h.states z).2.2.2.2
  have hxp : xPrime c θ' z = xPrime c θ z :=
    xPrime_kept c θ z h (fun t => by rw [hmu]) (fun t => by rw [hmu]) fun t => by rw [hmu]
  have haux : aux10 c θ' z = aux10 c θ z := aux10_kept c θ z h fun t k _ => by rw [hmu]
  have hxs : xSecond c θ' z = xSecond c θ z := by
    refine xSecond_kept c θ z h (fun t => ?_) (fun t => ?_) fun t => by rw [hmu]
    · rw [hxp, hmu]
    · rw [haux, hmu]
      simp only [hl]
      exact congrArg (muNet c θ z t 9 • ·)
        (congrFun (attnWide_scaleWO_gate c θ.a10 θ.a10.s1 _ _ _ _ hκ) t)
  refine h.forward_eq z hxs (h10_kept c θ z hxs (fun t => by rw [hmu]) fun t nr => ?_)
  rw [hmu]; rfl

/-- **(S5), line 10:** `r_m⁷` times `κ`, and `r_a⁷` and the output `ξ⁷` divided by `κ`. -/
theorem forward_S5_line10 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        (Params.scalePost
          { θ with
            rm := Function.update θ.rm 7 (κ * θ.rm 7)
            ra := Function.update θ.ra 7 (κ⁻¹ * θ.ra 7) }
          fun o => if o = OutPost.ξ7 then κ⁻¹ else 1) z
      = forward c θ z := by
  let s : OutPost P → ℝ := fun o => if o = OutPost.ξ7 then κ⁻¹ else 1
  let θ₁ : Params P pl hid V NB F cs cg :=
    { θ with
      rm := Function.update θ.rm 7 (κ * θ.rm 7)
      ra := Function.update θ.ra 7 (κ⁻¹ * θ.ra 7) }
  let θ' := Params.scalePost θ₁ s
  have hs : ∀ x o, θ'.post c.act x o = s o * θ.post c.act x o := fun x o =>
    post_scalePost θ₁ c.act s x o
  have hl : ∀ x (i : Head P), θ'.post c.act x (Sum.inl i) = θ.post c.act x (Sum.inl i) :=
    fun x i => by rw [hs, show s (Sum.inl i) = 1 from ite_eq_right Sum.inl_ne_inr, one_mul]
  have hr : ∀ x (k : Fin 7), k ≠ 2 →
      θ'.post c.act x (Sum.inr k) = θ.post c.act x (Sum.inr k) := fun x k hk => by
    rw [hs, show s (Sum.inr k) = 1 from ite_eq_right fun hh => hk (Sum.inr.inj hh), one_mul]
  have h7 : ∀ x, θ'.post c.act x (Sum.inr 2) = κ⁻¹ * θ.post c.act x (Sum.inr 2) := fun x => by
    rw [hs, show s (Sum.inr 2) = κ⁻¹ from ite_eq_left rfl]
  have hrm : θ'.rm 7 = κ * θ.rm 7 := by
    change Function.update θ.rm 7 (κ * θ.rm 7) 7 = _
    rw [Function.update_self]
  have hra : θ'.ra 7 = κ⁻¹ * θ.ra 7 := by
    change Function.update θ.ra 7 (κ⁻¹ * θ.ra 7) 7 = _
    rw [Function.update_self]
  have h : SameBefore c θ θ' :=
    { sameBefore_refl c θ with
      ra_eq := fun j hj => Function.update_of_ne hj _ _
      rm_eq := fun j hj => Function.update_of_ne hj _ _
      post_eq := hr
      layer7 := fun x y w => by
        rw [h7, hrm, hra, mul_smul κ⁻¹, mul_smul κ⁻¹, ← smul_add, smul_smul, mul_right_comm,
          mul_inv_cancel₀ hκ, one_mul] }
  have hmu : muNet c θ' z = muNet c θ z := muNet_kept c θ z rfl rfl rfl (h.states z).2.2.2.2
  have hxp : xPrime c θ' z = xPrime c θ z :=
    xPrime_kept c θ z h (fun t => by rw [hmu]) (fun t => by rw [hmu]) fun t => by rw [hmu]
  have haux : aux10 c θ' z = aux10 c θ z := aux10_kept c θ z h fun t k _ => by rw [hmu]
  have hxs : xSecond c θ' z = xSecond c θ z := by
    refine xSecond_kept c θ z h (fun t => ?_) (fun t => ?_) fun t => by rw [hmu]
    · rw [hxp, hmu]
    · rw [haux, hmu]
      simp only [hl]
      rfl
  refine h.forward_eq z hxs (h10_kept c θ z hxs (fun t => by rw [hmu]) fun t nr => ?_)
  rw [hmu]; rfl

omit [DecidableEq P] in
/-- **(S5), line 11:** the output `μ_8` times `κ`, and the outputs `μ_3`, `μ_4` and `1 + μ_5`
divided by `κ`. -/
theorem forward_S5_line11 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        (Params.scaleMu5
          (Params.scaleMu θ fun k => if k = 8 then κ else if k = 3 ∨ k = 4 then κ⁻¹ else 1)
          κ⁻¹) z
      = forward c θ z := by
  let s : Fin 14 → ℝ := fun k => if k = 8 then κ else if k = 3 ∨ k = 4 then κ⁻¹ else 1
  let θ₁ := Params.scaleMu θ s
  let θ' := Params.scaleMu5 θ₁ κ⁻¹
  have h₁ : SameBefore c θ θ₁ := { sameBefore_refl c θ with }
  have h : SameBefore c θ θ' := { sameBefore_refl c θ with }
  have hc9₁ : c9 c θ₁ z = c9 c θ z := (h₁.states z).2.2.2.2
  obtain ⟨-, hc0, -, hc7, hc9⟩ := h.states z
  have hmu₁ : ∀ t k, muNet c θ₁ z t k = s k * muNet c θ z t k :=
    muNet_scaleMu θ rfl rfl rfl hc9₁
  have hmu : ∀ t k, k ≠ 5 → muNet c θ' z t k = s k * muNet c θ z t k := fun t k hk =>
    (muNet_scaleMu5_ne c θ₁ z (hc9.trans hc9₁.symm) t hk).trans (hmu₁ t k)
  have hk : ∀ k, k ≠ 5 → k ≠ 8 → ¬(k = 3 ∨ k = 4) → ∀ t,
      muNet c θ' z t k = muNet c θ z t k := fun k h5 h8 h34 t => by
    rw [hmu t k h5, show s k = 1 from (ite_eq_right h8).trans (ite_eq_right h34), one_mul]
  have h3 : ∀ t, muNet c θ' z t 3 = κ⁻¹ * muNet c θ z t 3 := fun t => hmu t 3 (by decide)
  have h4 : ∀ t, muNet c θ' z t 4 = κ⁻¹ * muNet c θ z t 4 := fun t => hmu t 4 (by decide)
  have h8 : ∀ t, muNet c θ' z t 8 = κ * muNet c θ z t 8 := fun t => hmu t 8 (by decide)
  have h5 : ∀ t, 1 + muNet c θ' z t 5 = κ⁻¹ * (1 + muNet c θ z t 5) := fun t => by
    rw [muNet_scaleMu5 c θ₁ z (hc9.trans hc9₁.symm) t, hmu₁, show s 5 = 1 from rfl, one_mul]
  have hxp : ∀ t, xPrime c θ' z t = κ⁻¹ • xPrime c θ z t := by
    intro t
    unfold xPrime
    rw [h3, h4, h5, hc0, hc7, hc9, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have haux : aux10 c θ' z = aux10 c θ z :=
    aux10_kept c θ z h fun t k hk' => hk k (by rintro rfl; revert hk'; decide)
      (by rintro rfl; revert hk'; decide) (by rintro (rfl | rfl) <;> revert hk' <;> decide) t
  have hxs : xSecond c θ' z = xSecond c θ z := by
    refine xSecond_kept c θ z h (fun t => ?_) (fun t => ?_)
      (hk 11 (by decide) (by decide) (by decide))
    · rw [hxp, h8, hk 10 (by decide) (by decide) (by decide), smul_smul, mul_right_comm,
        mul_inv_cancel₀ hκ, one_mul]
    · rw [haux, hk 9 (by decide) (by decide) (by decide)]; rfl
  refine h.forward_eq z hxs
    (h10_kept c θ z hxs (hk 12 (by decide) (by decide) (by decide)) fun t nr => ?_)
  rw [hk 13 (by decide) (by decide) (by decide)]; rfl

omit [DecidableEq P] in
/-- **(S5), the last map:** `μ_3 ↦ μ_3 + ι` and `μ_10 ↦ μ_10 − ι μ_8`, that is
`b_μ[3] ↦ b_μ[3] + 10 ι` and
`(B_μ[·, 10], b_μ[10]) ↦ (B_μ[·, 10], b_μ[10]) − ι (B_μ[·, 8], b_μ[8])`. -/
theorem forward_S5_last (ι : ℝ) :
    forward c
        { θ with
          Bmu := Matrix.of fun f k => if k = 10 then θ.Bmu f 10 - ι * θ.Bmu f 8 else θ.Bmu f k
          bmu := fun k =>
            if k = 3 then θ.bmu 3 + 10 * ι
            else if k = 10 then θ.bmu 10 - ι * θ.bmu 8 else θ.bmu k } z
      = forward c θ z := by
  let θ' : Params P pl hid V NB F cs cg :=
    { θ with
      Bmu := Matrix.of fun f k => if k = 10 then θ.Bmu f 10 - ι * θ.Bmu f 8 else θ.Bmu f k
      bmu := fun k =>
        if k = 3 then θ.bmu 3 + 10 * ι
        else if k = 10 then θ.bmu 10 - ι * θ.bmu 8 else θ.bmu k }
  have h : SameBefore c θ θ' := { sameBefore_refl c θ with }
  have hc9 : c9 c θ' z = c9 c θ z := (h.states z).2.2.2.2
  have hc0 : c0 c θ' z = c0 c θ z := (h.states z).2.1
  have hc7 : c7 c θ' z = c7 c θ z := (h.states z).2.2.2.1
  have hk : ∀ k, k ≠ 3 → k ≠ 10 → ∀ t, muNet c θ' z t k = muNet c θ z t k := by
    intro k h3 h10 t
    have hB : (fun f => θ'.Bmu f k) = fun f => θ.Bmu f k := funext fun f => ite_eq_right h10
    have hb : θ'.bmu k = θ.bmu k := (ite_eq_right h3).trans (ite_eq_right h10)
    rw [muNet_apply, muNet_apply, hc9, hB, hb]
  have h3 : ∀ t, muNet c θ' z t 3 = muNet c θ z t 3 + ι := by
    intro t
    rw [muNet_apply, muNet_apply, hc9]
    change 0.1 * (_ + (θ.bmu 3 + 10 * ι)) = _
    have hB : (fun f => θ'.Bmu f 3) = fun f => θ.Bmu f 3 := rfl
    rw [hB]
    ring
  have h10 : ∀ t, muNet c θ' z t 10 = muNet c θ z t 10 - ι * muNet c θ z t 8 := by
    intro t
    rw [muNet_apply, muNet_apply, muNet_apply, hc9]
    have hB : (fun f => θ'.Bmu f 10) = (fun f => θ.Bmu f 10) - ι • fun f => θ.Bmu f 8 := rfl
    have hb : θ'.bmu 10 = θ.bmu 10 - ι * θ.bmu 8 := rfl
    rw [hB, hb, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    change 0.1 * (feats c.act θ.Amu _ ⬝ᵥ _ - ι * (feats c.act θ.Amu _ ⬝ᵥ _) + _) = _
    ring
  have hxp : ∀ t, xPrime c θ' z t = xPrime c θ z t + ι • c0 c θ z t := by
    intro t
    unfold xPrime
    rw [h3, hk 5 (by decide) (by decide), hk 4 (by decide) (by decide), hc0, hc7, hc9,
      add_smul (muNet c θ z t 3)]
    abel
  have haux : aux10 c θ' z = aux10 c θ z :=
    aux10_kept c θ z h fun t k hk' =>
      hk k (by rintro rfl; revert hk'; decide) (by rintro rfl; revert hk'; decide) t
  have hxs : xSecond c θ' z = xSecond c θ z := by
    refine xSecond_kept c θ z h (fun t => ?_) (fun t => ?_) (hk 11 (by decide) (by decide))
    · rw [hxp, hk 8 (by decide) (by decide), h10, smul_add, smul_smul, sub_smul,
        mul_comm ι]
      abel
    · rw [haux, hk 9 (by decide) (by decide)]; rfl
  refine h.forward_eq z hxs
    (h10_kept c θ z hxs (hk 12 (by decide) (by decide)) fun t nr => ?_)
  rw [hk 13 (by decide) (by decide)]

end NanoRecord
