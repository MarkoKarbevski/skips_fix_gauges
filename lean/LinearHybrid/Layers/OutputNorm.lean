import LinearHybrid.Layers.OutputGates

/-!
# Output normalizations

Two places of a normalization in a layer with output gates.

* **Before the gate:** Gated DeltaNet, Kimi Delta Attention and one form of Mamba-3 write
  `f_t = g_t ⊙ γ ⊙ N(o_t)`. So `p_t = γ ⊙ N(o_t)` is a core of its own, `Core.normed`. Paper, proof of
  Lemma 7, equation (9): `ȯ_j = (ϑ'_j + (1/(d_v ε)) ∑_l ϑ'_l o_l²) o_j`, with
  `ϑ'_j = ϑ_j - γ̇_j/γ_j`.
  - `Core.normed_symmetric`: the directions along which `o` does not move, and one rescaling for every
    gain, the maps (ii) of Proposition 2.
  - `Core.normed_rigid`: nothing else.
* **After the gate:** Mamba-2 writes `f_t = γ ⊙ N(g_t ⊙ o_t)` (`gatedNorm`).
  - `gatedNorm_hasSymmetries`: the directions along which `o` does not move, those along which the gates
    do not move, and one rescaling of a gain against a row of `W_O` for every channel.
  - `gatedNorm_isolated`: **the layer can be isolated,** the case of Mamba-2 in the step "The output
    gates" of the proof of Lemma 7.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d] {B : Type} [DecidableEq B] {grp : J → B}
  {ε : B → ℝ}

/-! ### The motion of a normalized row -/

section Rms

/-- The motion of `rmsGroups grp ε x` when the row `x` moves by `x'`. -/
private noncomputable def rmsMove (grp : J → B) (ε : B → ℝ) (x x' : J → ℝ) : J → ℝ := fun j =>
  (Real.sqrt ((∑ l with grp l = grp j, x l ^ 2) /
      ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j)))⁻¹ * (x' j
    - ((∑ l with grp l = grp j, x l ^ 2) /
        ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j))⁻¹
      * ((∑ l with grp l = grp j, x l * x' l) /
        ((Finset.univ.filter fun l => grp l = grp j).card : ℝ)) * x j)

/-- The group of an output channel has at least one element. -/
private theorem card_group_pos (grp : J → B) (j : J) :
    (0 : ℝ) < ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) :=
  Nat.cast_pos.2 (Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩⟩)

/-- The motion of a normalized row is additive in the motion of the row. -/
private theorem rmsMove_add (grp : J → B) (ε : B → ℝ) (x y z : J → ℝ) (j : J) :
    rmsMove grp ε x (y + z) j = rmsMove grp ε x y j + rmsMove grp ε x z j := by
  simp only [rmsMove, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- The motion of a normalized row is homogeneous in the motion of the row. -/
private theorem rmsMove_smul (grp : J → B) (ε : B → ℝ) (x : J → ℝ) (c : ℝ) (y : J → ℝ) (j : J) :
    rmsMove grp ε x (c • y) j = c * rmsMove grp ε x y j := by
  have h1 : ∑ l with grp l = grp j, x l * (c • y) l = c * ∑ l with grp l = grp j, x l * y l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [rmsMove]
  rw [h1, Pi.smul_apply, smul_eq_mul]
  ring

/-- A row that does not move has a normalization that does not move. -/
private theorem rmsMove_zero (grp : J → B) (ε : B → ℝ) (x : J → ℝ) (j : J) :
    rmsMove grp ε x 0 j = 0 := by
  have h1 := rmsMove_smul grp ε x 0 0 j
  rwa [zero_smul, zero_mul] at h1

/-- The number under the root, for a row that is multiplied by `u`. -/
private theorem norm_scaled (grp : J → B) (ε : B → ℝ) (u : ℝ) (x : J → ℝ) (j : J) :
    (∑ l with grp l = grp j, (u * x l) ^ 2) /
        ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j) * u ^ 2
      = u ^ 2 * ((∑ l with grp l = grp j, x l ^ 2) /
        ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j)) := by
  simp only [mul_pow, ← Finset.mul_sum]
  ring

/-- **A row that is multiplied by a positive number `u`** has the same normalization, with the
constant `ε u²` in place of `ε`. -/
private theorem rmsGroups_scaled (grp : J → B) (ε : B → ℝ) {u : ℝ} (hu : 0 < u) (x : J → ℝ)
    (j : J) : rmsGroups grp (fun b => ε b * u ^ 2) (fun l => u * x l) j = rmsGroups grp ε x j := by
  show (Real.sqrt _)⁻¹ * (u * x j) = (Real.sqrt _)⁻¹ * x j
  rw [norm_scaled, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le, mul_inv]
  field_simp

/-- The motion of a normalized row does not change either if the row and its motion are multiplied
by a positive number `u`. -/
private theorem rmsMove_scaled (grp : J → B) (ε : B → ℝ) {u : ℝ} (hu : 0 < u) (x x' : J → ℝ)
    (j : J) : rmsMove grp (fun b => ε b * u ^ 2) (fun l => u * x l) (fun l => u * x' l) j
      = rmsMove grp ε x x' j := by
  have h1 : ∑ l with grp l = grp j, u * x l * (u * x' l)
      = u ^ 2 * ∑ l with grp l = grp j, x l * x' l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [rmsMove]
  rw [norm_scaled, h1, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le, mul_inv, mul_inv]
  field_simp

/-- **Equation (9) of the paper:** if every entry of a normalized row moves by a multiple `ϑ_j` of
itself, then the row itself moves by `ȯ_j = (ϑ_j + (1/(m ε)) ∑_l ϑ_l o_l²) o_j`, with the sum over
the `m` entries of the group of `j`. -/
private theorem eq_of_rmsMove (hε : ∀ b, 0 < ε b) {o o' ϑ : J → ℝ}
    (h : ∀ j, rmsMove grp ε o o' j = ϑ j * rmsGroups grp ε o j) (j : J) :
    o' j = (ϑ j + (((Finset.univ.filter fun l => grp l = grp j).card : ℝ) * ε (grp j))⁻¹
      * ∑ l with grp l = grp j, ϑ l * o l ^ 2) * o j := by
  have hn := rmsGroups_pos grp hε o j
  have hm := card_group_pos grp j
  have hs := inv_ne_zero (Real.sqrt_pos.2 hn).ne'
  -- the equation without the root, for every entry of the group
  have h1 : ∀ l, grp l = grp j → o' l = ϑ l * o l
      + ((∑ l with grp l = grp j, o l ^ 2) /
          ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j))⁻¹
        * ((∑ l with grp l = grp j, o l * o' l) /
          ((Finset.univ.filter fun l => grp l = grp j).card : ℝ)) * o l := by
    intro l hl
    have h2 := h l
    simp only [rmsMove, rmsGroups, hl] at h2
    refine mul_left_cancel₀ hs ?_
    linear_combination h2
  -- the sum over the group
  have h3 : ∑ l with grp l = grp j, o l * o' l = ∑ l with grp l = grp j, ϑ l * o l ^ 2
      + ((∑ l with grp l = grp j, o l ^ 2) /
          ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j))⁻¹
        * ((∑ l with grp l = grp j, o l * o' l) /
          ((Finset.univ.filter fun l => grp l = grp j).card : ℝ))
        * ∑ l with grp l = grp j, o l ^ 2 := by
    conv_lhs => rw [Finset.sum_congr rfl fun l hl => by rw [h1 l (Finset.mem_filter.1 hl).2]]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1 j rfl]
  generalize ∑ l with grp l = grp j, o l * o' l = A at *
  generalize ∑ l with grp l = grp j, o l ^ 2 = S at *
  generalize ∑ l with grp l = grp j, ϑ l * o l ^ 2 = Θ at *
  generalize ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) = m at *
  have he := (hε (grp j)).ne'
  have h4 : (S / m + ε (grp j))⁻¹ * (A / m) = (m * ε (grp j))⁻¹ * Θ := by
    have hn' := hn.ne'
    have hm' := hm.ne'
    have h5 : S + m * ε (grp j) ≠ 0 := by
      have h6 : S + m * ε (grp j) = m * (S / m + ε (grp j)) := by field_simp
      rw [h6]
      exact mul_ne_zero hm' hn'
    field_simp at h3 ⊢
    linear_combination h3
  rw [h4]
  ring

/-- **A row with a single entry that is not zero:** if all entries of the row `x` and of its motion
`x'` but the entry `j` vanish, then an equation for the normalized row is one for this entry,
without the root. Here `w` are the motions of the numbers that multiply the normalized row. -/
private theorem rmsMove_single (hε : ∀ b, 0 < ε b) {x x' w : J → ℝ} {j : J}
    (hx : ∀ l, l ≠ j → x l = 0) (hx' : ∀ l, l ≠ j → x' l = 0)
    (h : ∑ l, (rmsMove grp ε x x' l + rmsGroups grp ε x l * w l) = 0) :
    ε (grp j) * x' j + x j * (x j ^ 2 / ((Finset.univ.filter fun l => grp l = grp j).card : ℝ)
      + ε (grp j)) * w j = 0 := by
  have hj : j ∈ Finset.univ.filter fun l => grp l = grp j :=
    Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩
  have hn := rmsGroups_pos grp hε x j
  have hm := (card_group_pos grp j).ne'
  have h1 : ∑ l with grp l = grp j, x l ^ 2 = x j ^ 2 :=
    Finset.sum_eq_single_of_mem j hj fun l _ hl => by rw [hx l hl, zero_pow two_ne_zero]
  have h2 : ∑ l with grp l = grp j, x l * x' l = x j * x' j :=
    Finset.sum_eq_single_of_mem j hj fun l _ hl => by rw [hx l hl, zero_mul]
  rw [Finset.sum_eq_single j (fun l _ hl => by
    simp only [rmsMove, rmsGroups, hx l hl, hx' l hl, mul_zero, sub_zero, zero_mul, add_zero])
      fun h => absurd (Finset.mem_univ j) h] at h
  simp only [rmsMove, rmsGroups, h1, h2] at h
  rw [h1] at hn
  generalize ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) = m at *
  have hs := inv_ne_zero (Real.sqrt_pos.2 hn).ne'
  -- the equation without the root
  have h3 : x' j - (x j ^ 2 / m + ε (grp j))⁻¹ * (x j * x' j / m) * x j + x j * w j = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hs
    linear_combination h
  have h4 : (x j ^ 2 / m + ε (grp j)) * (x j ^ 2 / m + ε (grp j))⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  linear_combination (x j ^ 2 / m + ε (grp j)) * h3 + (x j * x' j / m) * x j * h4

end Rms

/-! ### A normalization before the gate -/

section Normed

variable {K : Core T J} {Γ : Type} [Fintype Γ] {gi : J → Γ}

/-- A core with an output normalization is analytic. -/
private theorem normed_analytic (hK : K.Analytic) (hε : ∀ b, 0 < ε b) :
    (K.normed grp ε gi).Analytic := by
  suffices h : AnalyticOnNhd ℝ (fun x : Matrix T K.C ℝ × (K.E × (Γ → ℝ)) =>
      (Matrix.of fun t j => x.2.2 (gi j) * rmsGroups grp ε (K.p x.1 x.2.1 t) j : Matrix T J ℝ))
        Set.univ from h
  intro x _
  have h1 : AnalyticAt ℝ (fun x : Matrix T K.C ℝ × (K.E × (Γ → ℝ)) => K.p x.1 x.2.1) x :=
    (hK (x.1, x.2.1) (Set.mem_univ _)).comp_of_eq
      (f := fun x : Matrix T K.C ℝ × (K.E × (Γ → ℝ)) => (x.1, x.2.1))
        (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl
  have h2 : AnalyticAt ℝ (fun x : Matrix T K.C ℝ × (K.E × (Γ → ℝ)) => x.2.2) x :=
    analyticAt_snd.comp analyticAt_snd
  exact analyticAt_matrix fun t j => (analyticAt_pi_iff.1 h2 (gi j)).fun_mul
    (analyticAt_rmsGroups grp hε (fun l => analyticAt_entry h1 t l) j)

/-- **The motion of a core with an output normalization,** along a direction of the weights of the
core and of the gains. -/
private theorem normed_dot (hK : K.Analytic) (hε : ∀ b, 0 < ε b) (θ η : K.Wt d) (γ γ' : Γ → ℝ)
    (v : Matrix T d ℝ) (t : T) (j : J) :
    (K.normed grp ε gi).dot ((θ.1, (θ.2, γ)) : (K.normed grp ε gi).Wt d) v
        ((η.1, (η.2, γ')) : (K.normed grp ε gi).Wt d) t j
      = γ' (gi j) * rmsGroups grp ε (K.val θ v t) j
        + γ (gi j) * rmsMove grp ε (K.val θ v t) (K.dot θ v η t) j := by
  have h1 := (normed_analytic (gi := gi) hK hε).hasDerivAt_line
    ((θ.1, (θ.2, γ)) : (K.normed grp ε gi).Wt d) ((η.1, (η.2, γ')) : (K.normed grp ε gi).Wt d) v t j
  have h2 : HasDerivAt (fun r : ℝ => γ (gi j) + r * γ' (gi j)) (γ' (gi j)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (γ' (gi j))).const_add (γ (gi j))
  have h3 := h2.fun_mul (hasDerivAt_rmsGroups grp hε (fun l => hK.hasDerivAt_line θ η v t l) j)
  simp only [zero_smul, add_zero, zero_mul] at h3
  exact h1.unique h3

/-- **The symmetries of a core with an output normalization:** the directions along which the outputs
do not move, and one rescaling for every gain. -/
theorem Core.normed_symmetric {s : ℕ} (hK : K.Fixed d s) (hε : ∀ b, 0 < ε b) :
    (K.normed grp ε gi).Symmetric d (s + Fintype.card Γ) := by
  have hKa := hK.analytic
  refine ⟨normed_analytic hKa hε, ?_⟩
  -- at generic weights
  have h1 : Generically fun θ : Matrix d K.C ℝ × (K.E × (Γ → ℝ)) =>
      s ≤ Module.finrank ℝ (K.still ((θ.1, θ.2.1) : K.Wt d)) ∧ ∀ i, θ.2.2 i ≠ 0 :=
    (hK.generic.comp_linearMap ((ContinuousLinearMap.fst ℝ (Matrix d K.C ℝ) (K.E × (Γ → ℝ))).prod
      ((ContinuousLinearMap.fst ℝ K.E (Γ → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Matrix d K.C ℝ) (K.E × (Γ → ℝ)))))
          fun x => ⟨(x.1, (x.2, 0)), rfl⟩).and
    (Generically.all fun i => ⟨fun θ => θ.2.2 i, fun _ _ => analyticAt_pi_iff.1
      (analyticAt_snd.comp analyticAt_snd) i, ⟨(0, (0, fun _ => 1)), one_ne_zero⟩, fun _ h => h⟩)
  have h2 : Generically fun θ : Matrix d K.C ℝ × (K.E × (Γ → ℝ)) => s + Fintype.card Γ
      ≤ Module.finrank ℝ ((K.normed grp ε gi).constPairs (θ : (K.normed grp ε gi).Wt d)) := by
    refine h1.mono fun θ hθ => ?_
    obtain ⟨W, e, γ⟩ := θ
    obtain ⟨hs, hγ⟩ := hθ
    -- the directions of the symmetries
    let L : (K.still ((W, e) : K.Wt d) × (Γ → ℝ)) →ₗ[ℝ]
        (K.normed grp ε gi).constPairs ((W, (e, γ)) : (K.normed grp ε gi).Wt d) :=
      { toFun := fun x => ⟨((((x.1 : K.Wt d).1, ((x.1 : K.Wt d).2, x.2)) :
            (K.normed grp ε gi).Wt d), fun j => x.2 (gi j) / γ (gi j)), fun v t j => by
          have h3 := normed_dot (grp := grp) (gi := gi) hKa hε ((W, e) : K.Wt d) (x.1 : K.Wt d) γ
            x.2 v t j
          have h4 : K.dot ((W, e) : K.Wt d) v (x.1 : K.Wt d) t = 0 :=
            congrFun (x.1.2 v) t
          rw [h4, rmsMove_zero, mul_zero, add_zero] at h3
          refine h3.trans ?_
          show _ = x.2 (gi j) / γ (gi j)
            * (γ (gi j) * rmsGroups grp ε (K.val ((W, e) : K.Wt d) v t) j)
          rw [← mul_assoc, div_mul_cancel₀ _ (hγ (gi j))]⟩
        map_add' := fun x y => Subtype.ext (Prod.ext rfl (funext fun j => add_div _ _ _))
        map_smul' := fun c x => Subtype.ext (Prod.ext rfl (funext fun j => mul_div_assoc _ _ _)) }
    have hL : Function.Injective L := by
      intro x y h
      have e1 : (x.1 : K.Wt d).1 = (y.1 : K.Wt d).1 := congrArg (fun z => z.1.1.1) h
      have e2 : (x.1 : K.Wt d).2 = (y.1 : K.Wt d).2 := congrArg (fun z => z.1.1.2.1) h
      have e3 : x.2 = y.2 := congrArg (fun z => z.1.1.2.2) h
      exact Prod.ext (Subtype.ext (Prod.ext e1 e2)) e3
    have h3 := LinearMap.finrank_le_finrank_of_injective hL
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at h3
    exact (Nat.add_le_add_right hs _).trans h3
  exact h2

/-- **A core with an output normalization has no other symmetries.** -/
theorem Core.normed_rigid {s : ℕ} (hKa : K.Analytic) (hK : K.NormRigid d grp s)
    (hε : ∀ b, 0 < ε b) : (K.normed grp ε gi).Rigid d (s + Fintype.card Γ) := by
  obtain ⟨θ, hθ, hval, hrig⟩ := hK
  refine ⟨((θ.1, (θ.2, fun _ => 1)) : (K.normed grp ε gi).Wt d), ?_, fun t j => ?_⟩
  · -- a pair is given by a direction that does not move the outputs and by the motion of the gains
    have h1 : ∀ x ∈ (K.normed grp ε gi).pairs ((θ.1, (θ.2, fun _ => 1)) : (K.normed grp ε gi).Wt d),
        (∀ v, K.dot θ v ((x.1.1, x.1.2.1) : K.Wt d) = 0) ∧ ∀ t j, x.2 t j = x.1.2.2 (gi j) := by
      rintro ⟨⟨W', e', γ'⟩, ϑ⟩ hx
      -- equation (9)
      have h2 : ∀ v t j, K.dot θ v ((W', e') : K.Wt d) t j
          = ((ϑ t j - γ' (gi j)) + (max 1 ((Finset.univ.filter fun l => grp l = grp j).card : ℝ)
              * ε (grp j))⁻¹ * ∑ l with grp l = grp j, (ϑ t l - γ' (gi l)) * K.val θ v t l ^ 2)
            * K.val θ v t j := by
        intro v t j
        have h3 : (1 : ℝ) ≤ ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) :=
          Nat.one_le_cast.2 (Nat.cast_pos.1 (card_group_pos grp j))
        rw [max_eq_right h3]
        refine eq_of_rmsMove (ϑ := fun l => ϑ t l - γ' (gi l)) hε (fun l => ?_) j
        have h4 := (normed_dot (gi := gi) hKa hε θ ((W', e') : K.Wt d) (fun _ => 1) γ' v t
          l).symm.trans (hx v t l)
        have h5 : (K.normed grp ε gi).val ((θ.1, (θ.2, fun _ => 1)) : (K.normed grp ε gi).Wt d) v t
            l = 1 * rmsGroups grp ε (K.val θ v t) l := rfl
        rw [h5] at h4
        linear_combination h4
      have h3 := hrig ((W', e') : K.Wt d) (fun t j => ϑ t j - γ' (gi j))
        (fun b => (max 1 ((Finset.univ.filter fun l => grp l = b).card : ℝ) * ε b)⁻¹)
        (fun b => inv_pos.2 (mul_pos (lt_max_of_lt_left one_pos) (hε b))) h2
      have h4 : ∀ t j, ϑ t j - γ' (gi j) = 0 := fun t j => congrFun (congrFun h3 t) j
      refine ⟨fun v => funext fun t => funext fun j => ?_, fun t j => sub_eq_zero.1 (h4 t j)⟩
      refine (h2 v t j).trans ?_
      simp only [h4, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
      rfl
    let g : (K.normed grp ε gi).pairs ((θ.1, (θ.2, fun _ => 1)) : (K.normed grp ε gi).Wt d) →ₗ[ℝ]
        K.still θ × (Γ → ℝ) :=
      { toFun := fun x => (⟨((x.1.1.1, x.1.1.2.1) : K.Wt d), (h1 x.1 x.2).1⟩, x.1.1.2.2)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hg : Function.Injective g := by
      intro x y h
      have e1 : x.1.1.1 = y.1.1.1 := congrArg (fun z => z.1.1.1) h
      have e2 : x.1.1.2.1 = y.1.1.2.1 := congrArg (fun z => z.1.1.2) h
      have e3 : x.1.1.2.2 = y.1.1.2.2 := congrArg (fun z => z.2) h
      have e4 : x.1.2 = y.1.2 := funext fun t => funext fun j => by
        rw [(h1 x.1 x.2).2 t j, (h1 y.1 y.2).2 t j, e3]
      exact Subtype.ext (Prod.ext (Prod.ext e1 (Prod.ext e2 e3)) e4)
    have h2 := LinearMap.finrank_le_finrank_of_injective hg
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at h2
    exact h2.trans (Nat.add_le_add_right hθ _)
  · obtain ⟨v, hv⟩ := hval t j
    refine ⟨v, ?_⟩
    show 1 * ((Real.sqrt _)⁻¹ * K.val θ v t j) ≠ 0
    rw [one_mul]
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (rmsGroups_pos grp hε (K.val θ v t) j)).ne') hv

end Normed

/-! ### A normalization after the gate -/

section GatedNorm

variable {K : Core T J} {G : Gate J} {a : Act}

/-- A layer with a normalization after the gate is analytic in its weights and its input. -/
private theorem gatedNorm_analytic (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ)
    (hε : ∀ b, 0 < ε b) :
    AnalyticOnNhd ℝ (fun x : (gatedNorm (d := d) K G a grp ε).Wt × Matrix T d ℝ =>
      (gatedNorm K G a grp ε).out x.1 x.2) Set.univ := by
  suffices h : AnalyticOnNhd ℝ
      (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
        (Matrix.of fun t i => ∑ j, x.1.1.2 j * rmsGroups grp ε (fun l =>
          a.fn ((x.2 * G.col x.1.1.1.2) t l) * K.val x.1.1.1.1 x.2 t l) j * x.1.2 j i :
            Matrix T d ℝ)) Set.univ from h
  intro x _
  have h0 : AnalyticAt ℝ (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
      x.1.1.1) x := analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)
  have h1 : AnalyticAt ℝ (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
      x.1.1.1.1) x := analyticAt_fst.comp h0
  have h2 : AnalyticAt ℝ (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
      x.1.1.1.2) x := analyticAt_snd.comp h0
  have h3 : AnalyticAt ℝ (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
      x.1.1.2) x := analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have h4 : AnalyticAt ℝ (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
      x.1.2) x := analyticAt_snd.comp analyticAt_fst
  have h5 : AnalyticAt ℝ (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
      K.val x.1.1.1.1 x.2) x :=
    (hK.val (x.1.1.1.1, x.2) (Set.mem_univ _)).comp_of_eq
      (f := fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
        (x.1.1.1.1, x.2)) (h1.prod analyticAt_snd) rfl
  have h6 : AnalyticAt ℝ (fun x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × Matrix T d ℝ =>
      G.col x.1.1.1.2) x := (Gate.analyticOnNhd_col hG _ (Set.mem_univ _)).comp_of_eq h2 rfl
  refine analyticAt_matrix fun t i => Finset.analyticAt_fun_sum _ fun j _ => ?_
  refine ((analyticAt_pi_iff.1 h3 j).fun_mul (analyticAt_rmsGroups grp hε (fun l => ?_) j)).fun_mul
    (analyticAt_entry h4 j i)
  exact (analyticAt_act a (analyticAt_mul_apply (fun k => analyticAt_entry analyticAt_snd t k)
    fun k => analyticAt_entry h6 k l)).fun_mul (analyticAt_entry h5 t l)

/-- **The motion of a sum of gated numbers behind a normalization,** `∑_j γ_j N(X)_j ω_j` with
`X_j = a(z_j) p_j`. -/
private theorem hasDerivAt_gatedNormSum (a : Act) (hε : ∀ b, 0 < ε b) {z p γ ω : ℝ → J → ℝ}
    {z' p' γ' ω' : J → ℝ} (hz : ∀ j, HasDerivAt (fun r => z r j) (z' j) 0)
    (hp : ∀ j, HasDerivAt (fun r => p r j) (p' j) 0)
    (hγ : ∀ j, HasDerivAt (fun r => γ r j) (γ' j) 0)
    (hω : ∀ j, HasDerivAt (fun r => ω r j) (ω' j) 0) :
    HasDerivAt (fun r => ∑ j, γ r j * rmsGroups grp ε (fun l => a.fn (z r l) * p r l) j * ω r j)
      (∑ j, (γ 0 j * rmsMove grp ε (fun l => a.fn (z 0 l) * p 0 l)
          (fun l => a.slope 1 (z 0 l) (Real.sigmoid (z 0 l)) * (z' l * p 0 l)
            + a.fn (z 0 l) * p' l) j * ω 0 j
        + rmsGroups grp ε (fun l => a.fn (z 0 l) * p 0 l) j
          * (γ' j * ω 0 j + γ 0 j * ω' j))) 0 := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h1 : ∀ l, HasDerivAt (fun r => a.fn (z r l) * p r l)
      (a.slope 1 (z 0 l) (Real.sigmoid (z 0 l)) * (z' l * p 0 l) + a.fn (z 0 l) * p' l) 0 := by
    intro l
    have h2 := ((a.hasDerivAt (z 0 l)).comp (0 : ℝ) (hz l)).fun_mul (hp l)
    refine h2.congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have h2 : HasDerivAt (fun r => rmsGroups grp ε (fun l => a.fn (z r l) * p r l) j)
      (rmsMove grp ε (fun l => a.fn (z 0 l) * p 0 l)
        (fun l => a.slope 1 (z 0 l) (Real.sigmoid (z 0 l)) * (z' l * p 0 l)
          + a.fn (z 0 l) * p' l) j) 0 :=
    hasDerivAt_rmsGroups grp hε (v := fun r l => a.fn (z r l) * p r l) h1 j
  refine (((hγ j).fun_mul h2).fun_mul (hω j)).congr_deriv ?_
  ring

/-- **The motion of a layer with a normalization after the gate** at an input `v`, if the motions of
the columns of the gates are `c'`. -/
private theorem fderiv_gatedNorm (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ)
    (hε : ∀ b, 0 < ε b) (θ θ' : K.Wt d) {φ φ' : G.Wt d} {c' : Matrix d J ℝ}
    (hc : ∀ i j, HasDerivAt (fun r : ℝ => G.col (φ + r • φ') i j) (c' i j) 0) (γ γ' : J → ℝ)
    (ω ω' : Matrix J d ℝ) (v : Matrix T d ℝ) (t : T) (i : d) :
    fderiv ℝ (fun q' : (gatedNorm (d := d) K G a grp ε).Wt => (gatedNorm K G a grp ε).out q' v)
        (((θ, φ), γ), ω) (((θ', φ'), γ'), ω') t i
      = ∑ j, (γ j * rmsMove grp ε (fun l => a.fn ((v * G.col φ) t l) * K.val θ v t l)
            (fun l => a.slope 1 ((v * G.col φ) t l) (Real.sigmoid ((v * G.col φ) t l))
                * ((v * c') t l * K.val θ v t l)
              + a.fn ((v * G.col φ) t l) * K.dot θ v θ' t l) j * ω j i
          + rmsGroups grp ε (fun l => a.fn ((v * G.col φ) t l) * K.val θ v t l) j
            * (γ' j * ω j i + γ j * ω' j i)) := by
  have h1 := hasDerivAt_out (gatedNorm_analytic (grp := grp) (a := a) hK hG hε) (((θ, φ), γ), ω)
    (((θ', φ'), γ'), ω') v t i
  have h2 := hasDerivAt_gatedNormSum (grp := grp) a hε
    (z := fun r j => (v * G.col (φ + r • φ')) t j) (p := fun r j => K.val (θ + r • θ') v t j)
    (γ := fun r j => γ j + r * γ' j) (ω := fun r j => ω j i + r * ω' j i)
    (z' := fun j => (v * c') t j) (p' := fun j => K.dot θ v θ' t j) (γ' := γ')
    (ω' := fun j => ω' j i)
    (fun j => Gate.hasDerivAt_arg v (fun i => hc i j) t) (fun j => hK.hasDerivAt_line θ θ' v t j)
    (fun j => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (γ' j)).const_add (γ j))
    (fun j => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ω' j i)).const_add (ω j i))
  simp only [zero_smul, add_zero, zero_mul] at h2
  exact h1.unique h2

/-- **The symmetries of a layer with a normalization after the gate.** -/
theorem gatedNorm_hasSymmetries [Nonempty d] {s₁ s₂ : ℕ} (hK : K.Fixed d s₁)
    (hG : G.Symmetric d s₂) (hε : ∀ b, 0 < ε b) :
    (gatedNorm (d := d) K G a grp ε).HasSymmetries (s₁ + s₂ + Fintype.card J) := by
  have hKa := hK.analytic
  have hGa := hG.analytic
  refine ⟨gatedNorm_analytic hKa hGa hε, ?_, fun q => ?_⟩
  · -- at generic weights
    have h1 : Generically fun q : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) =>
        (s₁ ≤ Module.finrank ℝ (K.still q.1.1.1) ∧ s₂ ≤ Module.finrank ℝ (G.still q.1.1.2)) ∧
          ∀ j, q.1.2 j ≠ 0 :=
      ((hK.generic.comp_linearMap ((ContinuousLinearMap.fst ℝ (K.Wt d) (G.Wt d)).comp
        ((ContinuousLinearMap.fst ℝ (K.Wt d × G.Wt d) (J → ℝ)).comp
          (ContinuousLinearMap.fst ℝ ((K.Wt d × G.Wt d) × (J → ℝ)) (Matrix J d ℝ))))
            fun x => ⟨(((x, 0), 0), 0), rfl⟩).and
      (hG.generic.comp_linearMap ((ContinuousLinearMap.snd ℝ (K.Wt d) (G.Wt d)).comp
        ((ContinuousLinearMap.fst ℝ (K.Wt d × G.Wt d) (J → ℝ)).comp
          (ContinuousLinearMap.fst ℝ ((K.Wt d × G.Wt d) × (J → ℝ)) (Matrix J d ℝ))))
            fun x => ⟨(((0, x), 0), 0), rfl⟩)).and
      (Generically.all fun j => ⟨fun q => q.1.2 j, fun _ _ => analyticAt_pi_iff.1
        (analyticAt_snd.comp analyticAt_fst) j, ⟨((0, fun _ => 1), 0), one_ne_zero⟩, fun _ h => h⟩)
    have h2 : Generically fun q : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) =>
        ∃ V : Submodule ℝ (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ),
          s₁ + s₂ + Fintype.card J ≤ Module.finrank ℝ V ∧
            ∀ η ∈ V, ∀ v, fderiv ℝ (fun q' : (gatedNorm (d := d) K G a grp ε).Wt =>
              (gatedNorm K G a grp ε).out q' v) q η = 0 := by
      refine h1.mono fun q hq => ?_
      obtain ⟨⟨hs₁, hs₂⟩, hγ⟩ := hq
      -- the directions of the symmetries
      let L : ((K.still q.1.1.1 × G.still q.1.1.2) × (J → ℝ)) →ₗ[ℝ]
          (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) :=
        { toFun := fun x => (((x.1.1, x.1.2), x.2),
            Matrix.of fun j i => -(x.2 j / q.1.2 j * q.2 j i))
          map_add' := fun x y => Prod.ext rfl (funext fun j => funext fun i => by
            show -((x.2 j + y.2 j) / q.1.2 j * q.2 j i)
              = -(x.2 j / q.1.2 j * q.2 j i) + -(y.2 j / q.1.2 j * q.2 j i)
            rw [add_div, add_mul, neg_add])
          map_smul' := fun c x => Prod.ext rfl (funext fun j => funext fun i => by
            show -(c * x.2 j / q.1.2 j * q.2 j i) = c * -(x.2 j / q.1.2 j * q.2 j i)
            rw [mul_div_assoc, mul_assoc, mul_neg]) }
      have hL : Function.Injective L := by
        intro x y h
        have e1 := congrArg (fun z => z.1.1.1) h
        have e2 := congrArg (fun z => z.1.1.2) h
        have e3 := congrArg (fun z => z.1.2) h
        exact Prod.ext (Prod.ext (Subtype.ext e1) (Subtype.ext e2)) e3
      refine ⟨LinearMap.range L, ?_, ?_⟩
      · rw [LinearMap.finrank_range_of_inj hL, Module.finrank_prod, Module.finrank_prod,
          Module.finrank_fintype_fun_eq_card]
        exact Nat.add_le_add_right (add_le_add hs₁ hs₂) _
      · rintro _ ⟨x, rfl⟩ v
        refine funext fun t => funext fun i => ?_
        have hp : K.dot q.1.1.1 v (x.1.1 : K.Wt d) t = 0 := congrFun (x.1.1.2 v) t
        have hc := G.mem_still.1 (x.1.2).2
        refine (fderiv_gatedNorm (grp := grp) (a := a) hKa hGa hε q.1.1.1 (x.1.1 : K.Wt d)
          (Gate.hasDerivAt_col hGa q.1.1.2 (x.1.2 : G.Wt d)) q.1.2 x.2 q.2 (L x).2 v t i).trans ?_
        refine Finset.sum_eq_zero fun j _ => ?_
        have hx : (L x).2 j i = -(x.2 j / q.1.2 j * q.2 j i) := rfl
        have h3 : (fun l => a.slope 1 ((v * G.col q.1.1.2) t l)
              (Real.sigmoid ((v * G.col q.1.1.2) t l))
                * ((v * G.dotCol q.1.1.2 (x.1.2 : G.Wt d)) t l * K.val q.1.1.1 v t l)
              + a.fn ((v * G.col q.1.1.2) t l) * K.dot q.1.1.1 v (x.1.1 : K.Wt d) t l) = 0 := by
          funext l
          rw [hc, hp, Matrix.mul_zero, Matrix.zero_apply, Pi.zero_apply, zero_mul, mul_zero,
            mul_zero, add_zero]
        have h4 : x.2 j * q.2 j i + q.1.2 j * (L x).2 j i = 0 := by
          rw [hx, mul_neg, ← mul_assoc, mul_div_cancel₀ _ (hγ j), add_neg_cancel]
        rw [h3, rmsMove_zero, h4, mul_zero, zero_mul, mul_zero, add_zero]
    exact h2
  · -- a change of basis is undone by the columns and by `W_O`
    let ρ : Matrix d d ℝ →ₗ[ℝ] (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) :=
      ((((undo q.1.1.1.1).prod 0).prod ((undo q.1.1.2.1).prod 0)).prod 0).prod (follow q.2)
    refine ⟨ρ, fun Y v => funext fun t => funext fun i => ?_⟩
    have h1 := hasDerivAt_out_both (gatedNorm_analytic (grp := grp) (a := a) hKa hGa hε) q (ρ Y) v
      (v * Y) t i
    have h2 := hasDerivAt_gatedNormSum (grp := grp) a hε
      (z := fun r j =>
        ((v + r • (v * Y)) * G.col (q.1.1.2 + r • ((-(Y * q.1.1.2.1), 0) : G.Wt d))) t j)
      (p := fun r j =>
        K.val (q.1.1.1 + r • ((-(Y * q.1.1.1.1), 0) : K.Wt d)) (v + r • (v * Y)) t j)
      (γ := fun r j => q.1.2 j + r * 0) (ω := fun r j => q.2 j i + r * (q.2 * Y : Matrix J d ℝ) j i)
      (z' := fun _ => 0) (p' := fun _ => 0) (γ' := fun _ => 0)
      (ω' := fun j => (q.2 * Y : Matrix J d ℝ) j i)
      (fun j => Gate.hasDerivAt_moved q.1.1.2 v Y t j)
      (fun j => hKa.hasDerivAt_moved q.1.1.1 v Y t j)
      (fun j => by simpa using hasDerivAt_const (0 : ℝ) (q.1.2 j))
      (fun j => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        ((q.2 * Y : Matrix J d ℝ) j i)).const_add (q.2 j i))
    refine (h1.unique h2).trans ?_
    have h3 : ∀ x : J → ℝ, ∀ j, rmsMove grp ε x (fun _ => 0) j = 0 := rmsMove_zero grp ε
    simp only [zero_smul, add_zero, zero_mul, mul_zero, zero_add, h3]
    show _ = (((gatedNorm K G a grp ε).f q.1 v * q.2) * Y) t i
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mul_comm (rmsGroups grp ε _ j)]
    rfl

/-! ### The layer can be isolated -/

/-- The numbers behind the gates at one token, times `a.unit μ`: the arguments of the gates are
`z / μ`, the numbers of the gates are `s`, and the outputs of the core are `o`. -/
private noncomputable def gatedRow (a : Act) (z s o : J → ℝ) : J → ℝ := fun l =>
  a.level (z l) (s l) * o l

/-- The motion of these numbers, times `a.unit μ`, when the arguments of the gates move by `z'` and
the outputs of the core by `o'`. -/
private noncomputable def gatedRowMove (a : Act) (μ : ℝ) (z s o z' o' : J → ℝ) : J → ℝ := fun l =>
  a.slope μ (z l) (s l) * (z' l * o l) + a.level (z l) (s l) * o' l

omit [Fintype J] in
/-- `gatedRowMove` is additive in the two motions. -/
private theorem gatedRowMove_add (a : Act) (μ : ℝ) (z s o x y x' y' : J → ℝ) :
    gatedRowMove a μ z s o (x + y) (x' + y')
      = gatedRowMove a μ z s o x x' + gatedRowMove a μ z s o y y' := by
  funext l
  simp only [gatedRowMove, Pi.add_apply]
  ring

omit [Fintype J] in
/-- `gatedRowMove` is homogeneous in the two motions. -/
private theorem gatedRowMove_smul (a : Act) (μ : ℝ) (z s o : J → ℝ) (c : ℝ) (x x' : J → ℝ) :
    gatedRowMove a μ z s o (c • x) (c • x') = c • gatedRowMove a μ z s o x x' := by
  funext l
  simp only [gatedRowMove, Pi.smul_apply, smul_eq_mul]
  ring

section Isolated

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **The motion of a layer with a normalization after the gate, beside other terms** `R(h) u`, as a
function of `p = (μ, h, ς)`: of `μ = 1/λ`, of the hidden state `h` and of the numbers `ς` of the
output gates. The columns of the gates are `λ` times those at the weights `φ`, and all gains and all
entries of `W_O` are `1`. The rows behind the gates are multiplied by `a.unit μ`, and the constants
of the normalization by its square, which does not change the normalized rows. -/
private noncomputable def gatedNormMap (K : Core T J) (G : Gate J) (a : Act) (grp : J → B)
    (ε : B → ℝ) (χ : Normalization) (θ : K.Wt d) (φ : G.Wt d)
    (R : Matrix T d ℝ → U →ₗ[ℝ] Matrix T d ℝ) (p : ℝ × Matrix T d ℝ × (T × J → ℝ)) :
    ((((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × U) →ₗ[ℝ] Matrix T d ℝ where
  toFun x := Matrix.of fun t i => ∑ j,
      (rmsMove grp (fun b => ε b * a.unit p.1 ^ 2)
          (gatedRow a ((χ.map p.2.1 * G.col φ) t) (fun l => p.2.2 (t, l)) (K.val θ (χ.map p.2.1) t))
          (gatedRowMove a p.1 ((χ.map p.2.1 * G.col φ) t) (fun l => p.2.2 (t, l))
            (K.val θ (χ.map p.2.1) t) ((χ.map p.2.1 * G.dotCol φ x.1.1.1.2) t)
            (K.dot θ (χ.map p.2.1) x.1.1.1.1 t)) j
        + rmsGroups grp (fun b => ε b * a.unit p.1 ^ 2)
          (gatedRow a ((χ.map p.2.1 * G.col φ) t) (fun l => p.2.2 (t, l))
            (K.val θ (χ.map p.2.1) t)) j * (x.1.1.2 j + x.1.2 j i))
    + R p.2.1 x.2 t i
  map_add' x y := by
    funext t i
    have h1 : (χ.map p.2.1 * G.dotCol φ (x + y).1.1.1.2) t
        = (χ.map p.2.1 * G.dotCol φ x.1.1.1.2) t + (χ.map p.2.1 * G.dotCol φ y.1.1.1.2) t := by
      show (χ.map p.2.1 * G.dotCol φ (x.1.1.1.2 + y.1.1.1.2)) t = _
      rw [map_add, Matrix.mul_add]
      rfl
    have h2 : K.dot θ (χ.map p.2.1) (x + y).1.1.1.1 t
        = K.dot θ (χ.map p.2.1) x.1.1.1.1 t + K.dot θ (χ.map p.2.1) y.1.1.1.1 t := by
      show K.dot θ (χ.map p.2.1) (x.1.1.1.1 + y.1.1.1.1) t = _
      rw [map_add]
      rfl
    have h3 : R p.2.1 (x + y).2 t i = R p.2.1 x.2 t i + R p.2.1 y.2 t i := by
      show R p.2.1 (x.2 + y.2) t i = _
      rw [map_add]
      rfl
    simp only [Matrix.of_apply, Matrix.add_apply, h1, h2, h3, gatedRowMove_add, rmsMove_add]
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ + _ * (x.1.1.2 j + y.1.1.2 j + (x.1.2 j i + y.1.2 j i)) = _
    ring
  map_smul' c x := by
    funext t i
    have h1 : (χ.map p.2.1 * G.dotCol φ (c • x).1.1.1.2) t
        = c • (χ.map p.2.1 * G.dotCol φ x.1.1.1.2) t := by
      show (χ.map p.2.1 * G.dotCol φ (c • x.1.1.1.2)) t = _
      rw [map_smul, Matrix.mul_smul]
      rfl
    have h2 : K.dot θ (χ.map p.2.1) (c • x).1.1.1.1 t = c • K.dot θ (χ.map p.2.1) x.1.1.1.1 t := by
      show K.dot θ (χ.map p.2.1) (c • x.1.1.1.1) t = _
      rw [map_smul]
      rfl
    have h3 : R p.2.1 (c • x).2 t i = c * R p.2.1 x.2 t i := by
      show R p.2.1 (c • x.2) t i = _
      rw [map_smul]
      rfl
    simp only [Matrix.of_apply, Matrix.smul_apply, h1, h2, h3, gatedRowMove_smul, rmsMove_smul,
      RingHom.id_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ + _ * (c * x.1.1.2 j + c * x.1.2 j i) = _
    ring

variable {χ : Normalization} {θ : K.Wt d} {φ : G.Wt d} {R : Matrix T d ℝ → U →ₗ[ℝ] Matrix T d ℝ}

omit [Fintype T] in
/-- The entries of `gatedNormMap`. -/
private theorem gatedNormMap_apply (μ : ℝ) (h : Matrix T d ℝ) (ς : T × J → ℝ)
    (x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × U) (t : T) (i : d) :
    gatedNormMap K G a grp ε χ θ φ R (μ, h, ς) x t i = ∑ j,
      (rmsMove grp (fun b => ε b * a.unit μ ^ 2)
          (gatedRow a ((χ.map h * G.col φ) t) (fun l => ς (t, l)) (K.val θ (χ.map h) t))
          (gatedRowMove a μ ((χ.map h * G.col φ) t) (fun l => ς (t, l)) (K.val θ (χ.map h) t)
            ((χ.map h * G.dotCol φ x.1.1.1.2) t) (K.dot θ (χ.map h) x.1.1.1.1 t)) j
        + rmsGroups grp (fun b => ε b * a.unit μ ^ 2)
          (gatedRow a ((χ.map h * G.col φ) t) (fun l => ς (t, l)) (K.val θ (χ.map h) t)) j
          * (x.1.1.2 j + x.1.2 j i))
      + R h x.2 t i := rfl

/-- `gatedNormMap` is analytic where the numbers under the roots are positive. -/
private theorem analyticAt_gatedNormMap (hχ : χ.Pos) (hK : K.Analytic)
    (hR : ∀ u, AnalyticOnNhd ℝ (fun h => R h u) Set.univ)
    (x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × U)
    {p : ℝ × Matrix T d ℝ × (T × J → ℝ)}
    (hpos : ∀ t j, 0 < (∑ l with grp l = grp j, gatedRow a ((χ.map p.2.1 * G.col φ) t)
        (fun l => p.2.2 (t, l)) (K.val θ (χ.map p.2.1) t) l ^ 2) /
          ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j) * a.unit p.1 ^ 2) :
    AnalyticAt ℝ (fun p => gatedNormMap K G a grp ε χ θ φ R p x) p := by
  have e1 : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.2.1) p :=
    analyticAt_fst.comp analyticAt_snd
  have e2 : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.2.2) p :=
    analyticAt_snd.comp analyticAt_snd
  have hv : AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => χ.map p.2.1) p :=
    (Normalization.analyticOnNhd_map hχ _ (Set.mem_univ _)).comp_of_eq e1 rfl
  have hς : ∀ i, AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => p.2.2 i) p := fun i =>
    analyticAt_pi_iff.1 e2 i
  have hz : ∀ (c : Matrix d J ℝ) t j,
      AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => (χ.map p.2.1 * c) t j) p :=
    fun c t j => analyticAt_mul_apply (fun l => analyticAt_entry hv t l) fun _ => analyticAt_const
  have hp : ∀ t j,
      AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) => K.val θ (χ.map p.2.1) t j) p :=
    fun t j => analyticAt_entry ((hK.val_right θ _ (Set.mem_univ _)).comp_of_eq hv rfl) t j
  have hp' : ∀ t j, AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) =>
      K.dot θ (χ.map p.2.1) x.1.1.1.1 t j) p :=
    fun t j => analyticAt_entry ((hK.dot θ x.1.1.1.1 _ (Set.mem_univ _)).comp_of_eq hv rfl) t j
  -- the rows behind the gates, their motions and the constants
  have hX : ∀ t l, AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) =>
      gatedRow a ((χ.map p.2.1 * G.col φ) t) (fun l => p.2.2 (t, l))
        (K.val θ (χ.map p.2.1) t) l) p :=
    fun t l => (a.analyticAt_level (hz _ t l) (hς _)).fun_mul (hp t l)
  have hX' : ∀ t l, AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) =>
      gatedRowMove a p.1 ((χ.map p.2.1 * G.col φ) t) (fun l => p.2.2 (t, l))
        (K.val θ (χ.map p.2.1) t) ((χ.map p.2.1 * G.dotCol φ x.1.1.1.2) t)
        (K.dot θ (χ.map p.2.1) x.1.1.1.1 t) l) p := fun t l =>
    ((a.analyticAt_slope analyticAt_fst (hz _ t l) (hς _)).fun_mul
      ((hz _ t l).fun_mul (hp t l))).fun_add
        ((a.analyticAt_level (hz _ t l) (hς _)).fun_mul (hp' t l))
  have hn : ∀ t j, AnalyticAt ℝ (fun p : ℝ × Matrix T d ℝ × (T × J → ℝ) =>
      (∑ l with grp l = grp j, gatedRow a ((χ.map p.2.1 * G.col φ) t) (fun l => p.2.2 (t, l))
        (K.val θ (χ.map p.2.1) t) l ^ 2) /
          ((Finset.univ.filter fun l => grp l = grp j).card : ℝ) + ε (grp j) * a.unit p.1 ^ 2) p :=
    fun t j => ((Finset.analyticAt_fun_sum _ fun l _ => (hX t l).fun_pow 2).div_const).fun_add
      (analyticAt_const.fun_mul ((a.analyticAt_unit analyticAt_fst).fun_pow 2))
  have hs := fun t j => ((analyticAt_sqrt (hpos t j)).comp_of_eq (hn t j) rfl).fun_inv
    (Real.sqrt_pos.2 (hpos t j)).ne'
  refine analyticAt_matrix fun t i => ?_
  refine (Finset.analyticAt_fun_sum _ fun j _ => ?_).fun_add
    (analyticAt_entry ((hR x.2 _ (Set.mem_univ _)).comp_of_eq e1 rfl) t i)
  refine ((hs t j).fun_mul ((hX' t j).fun_sub ((((hn t j).fun_inv (hpos t j).ne').fun_mul
    ((Finset.analyticAt_fun_sum _ fun l _ => (hX t l).fun_mul (hX' t l)).div_const)).fun_mul
      (hX t j)))).fun_add (((hs t j).fun_mul (hX t j)).fun_mul analyticAt_const)

/-- **The layer at large weights:** `gatedNormMap` is the motion of the layer at the weights
`G.grow λ φ` of the output gates, beside the other terms. -/
private theorem gatedNormMap_eq (hK : K.Analytic) (hG : AnalyticOnNhd ℝ G.up Set.univ)
    (hε : ∀ b, 0 < ε b) {lam : ℝ} (hlam : 0 < lam)
    (x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × U) (h : Matrix T d ℝ) :
    gatedNormMap K G a grp ε χ θ φ R (lam⁻¹, h, fun i =>
        Real.sigmoid (lam * (χ.map h * G.col φ) i.1 i.2)) x
      = motion (gatedNorm K G a grp ε) χ
          (((θ, G.grow lam φ), fun _ => 1), Matrix.of fun _ _ => 1) h
          (((x.1.1.1.1, G.growDir lam x.1.1.1.2), x.1.1.2), x.1.2) + R h x.2 := by
  funext t i
  have h1 := fderiv_gatedNorm (grp := grp) (a := a) hK hG hε θ x.1.1.1.1
    (Gate.hasDerivAt_col_grow hG hlam.ne' φ x.1.1.1.2) (fun _ => 1) x.1.1.2 (Matrix.of fun _ _ => 1)
      x.1.2 (χ.map h) t i
  have hz : ∀ l, (χ.map h * G.col (G.grow lam φ)) t l = lam * (χ.map h * G.col φ) t l := by
    intro l
    rw [Gate.col_grow, Matrix.mul_smul]
    rfl
  have h2 : (motion (gatedNorm K G a grp ε) χ
      (((θ, G.grow lam φ), fun _ => 1), Matrix.of fun _ _ => 1) h
        (((x.1.1.1.1, G.growDir lam x.1.1.1.2), x.1.1.2), x.1.2)) t i = _ := h1
  have hu := a.unit_pos (inv_pos.2 hlam)
  -- the rows behind the gates, times `a.unit μ`
  have h3 : gatedRow a ((χ.map h * G.col φ) t)
      (fun l => Real.sigmoid (lam * (χ.map h * G.col φ) t l)) (K.val θ (χ.map h) t)
        = fun l => a.unit lam⁻¹
            * (a.fn (lam * (χ.map h * G.col φ) t l) * K.val θ (χ.map h) t l) := by
    funext l
    have h4 := a.unit_mul_fn (inv_ne_zero hlam.ne') ((χ.map h * G.col φ) t l)
    rw [inv_inv] at h4
    rw [← mul_assoc, h4]
    rfl
  have h5 : gatedRowMove a lam⁻¹ ((χ.map h * G.col φ) t)
      (fun l => Real.sigmoid (lam * (χ.map h * G.col φ) t l)) (K.val θ (χ.map h) t)
        ((χ.map h * G.dotCol φ x.1.1.1.2) t) (K.dot θ (χ.map h) x.1.1.1.1 t)
          = fun l => a.unit lam⁻¹ * (a.slope 1 (lam * (χ.map h * G.col φ) t l)
              (Real.sigmoid (lam * (χ.map h * G.col φ) t l))
                * ((χ.map h * G.dotCol φ x.1.1.1.2) t l * K.val θ (χ.map h) t l)
              + a.fn (lam * (χ.map h * G.col φ) t l) * K.dot θ (χ.map h) x.1.1.1.1 t l) := by
    funext l
    exact a.scaled hlam ((χ.map h * G.col φ) t l) _ _
  rw [gatedNormMap_apply, Matrix.add_apply, h2]
  simp only [h3, h5, hz, rmsMove_scaled grp ε hu, rmsGroups_scaled grp ε hu, Matrix.of_apply,
    one_mul, mul_one]

/-- **With free numbers the gates, the core and the gains separate:** the other terms vanish, the
columns of the gates and the outputs of the core do not move, and the rows of `W_O` move against the
gains. -/
private theorem gatedNormMap_free [Nonempty T] [Nonempty d] (hχ : χ.Pos) (hK : K.Analytic)
    (hR : ∀ u, AnalyticOnNhd ℝ (fun h => R h u) Set.univ) (hε : ∀ b, 0 < ε b)
    {𝒳 : Set (Matrix T d ℝ)} (h𝒳 : IsOpen 𝒳) (hne : 𝒳.Nonempty)
    (hz : ∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * G.col φ) t j)
    (hp : ∀ h ∈ 𝒳, ∀ i : T × J, K.val θ (χ.map h) i.1 i.2 ≠ 0)
    {x : (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × U}
    (hx : ∀ h ∈ 𝒳, ∀ ς : T × J → ℝ, (∀ i, 0 < ς i) →
      gatedNormMap K G a grp ε χ θ φ R (1, h, ς) x = 0) :
    (∀ h, R h x.2 = 0) ∧ G.dotCol φ x.1.1.1.2 = 0 ∧ (∀ v, K.dot θ v x.1.1.1.1 = 0) ∧
      ∀ j i, x.1.2 j i = -x.1.1.2 j := by
  classical
  have hε₁ : (fun b => ε b * a.unit 1 ^ 2) = ε := funext fun b => by
    rw [a.unit_one, one_pow, mul_one]
  -- the equations hold for all numbers of the gates, as they are analytic in these numbers
  have h0 : ∀ h ∈ 𝒳, ∀ ς, gatedNormMap K G a grp ε χ θ φ R (1, h, ς) x = 0 := by
    intro h hh ς
    have h1 : AnalyticOnNhd ℝ
        (fun ς : T × J → ℝ => gatedNormMap K G a grp ε χ θ φ R (1, h, ς) x) Set.univ := fun ς _ =>
      (analyticAt_gatedNormMap hχ hK hR x (p := (1, h, ς)) fun t j => by
        rw [a.unit_one, one_pow, mul_one]
        exact rmsGroups_pos grp hε _ j).comp_of_eq (f := fun ς : T × J → ℝ => ((1 : ℝ), h, ς))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
    have h2 : IsOpen {ς : T × J → ℝ | ∀ i, 0 < ς i} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    exact h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ fun _ => 1) (Filter.eventually_of_mem (h2.mem_nhds fun _ => one_pos)
        fun ς hς => hx h hh ς hς) (Set.mem_univ ς)
  -- all numbers zero
  have h1 : ∀ h ∈ 𝒳, R h x.2 = 0 := by
    intro h hh
    funext t i
    have h2 := congrFun (congrFun (h0 h hh fun _ => 0) t) i
    rw [gatedNormMap_apply, Finset.sum_eq_zero fun j _ => by
      simp only [rmsMove, rmsGroups, gatedRow, gatedRowMove, Act.slope_zero, Act.level_zero,
        zero_mul, mul_zero, add_zero, sub_zero], zero_add] at h2
    exact h2
  -- all numbers but one zero
  have h2 : ∀ h ∈ 𝒳, ∀ t j i, (χ.map h * G.dotCol φ x.1.1.1.2) t j * K.val θ (χ.map h) t j = 0 ∧
      K.dot θ (χ.map h) x.1.1.1.1 t j = 0 ∧ x.1.1.2 j + x.1.2 j i = 0 := by
    intro h hh t j i
    refine a.norm_eq_zero_of_forall (hz h hh t j).ne' (hp h hh (t, j)) (hε (grp j))
      (card_group_pos grp j) fun s => ?_
    have h3 := congrFun (congrFun (h0 h hh (Pi.single (t, j) s)) t) i
    rw [gatedNormMap_apply, h1 h hh, hε₁, Matrix.zero_apply, add_zero] at h3
    have h4 : ∀ l, l ≠ j → (Pi.single (t, j) s : T × J → ℝ) (t, l) = 0 := fun l hl =>
      Pi.single_eq_of_ne (fun h => hl (congrArg Prod.snd h)) _
    have h5 := rmsMove_single (w := fun l => x.1.1.2 l + x.1.2 l i) (j := j) hε
      (fun l hl => by simp only [gatedRow, h4 l hl, Act.level_zero, zero_mul])
      (fun l hl => by
        simp only [gatedRowMove, h4 l hl, Act.level_zero, Act.slope_zero, zero_mul, add_zero]) h3
    simp only [gatedRow, gatedRowMove, Pi.single_eq_same] at h5
    exact h5
  obtain ⟨h₀, hh₀⟩ := hne
  obtain ⟨i₀⟩ := ‹Nonempty d›
  obtain ⟨t₀⟩ := ‹Nonempty T›
  refine ⟨fun h => ?_, ?_, fun v => ?_, fun j i => ?_⟩
  · exact (hR x.2).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ h₀) (Filter.eventually_of_mem (h𝒳.mem_nhds hh₀) h1) (Set.mem_univ h)
  · -- the arguments of the gates do not move, for all inputs
    funext l j
    have h3 : AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => (v * G.dotCol φ x.1.1.1.2) t₀ j) Set.univ :=
      fun v _ => analyticAt_mul_apply (fun l => analyticAt_entry analyticAt_id t₀ l)
        fun _ => analyticAt_const
    have h4 := eq_zero_of_nhd hχ h3 h𝒳 ⟨h₀, hh₀⟩ (fun h hh =>
      (mul_eq_zero.1 (h2 h hh t₀ j l).1).resolve_right (hp h hh (t₀, j)))
        (Matrix.of fun s => if s = t₀ then Pi.single l 1 else 0)
    have h5 : ((Matrix.of fun s => if s = t₀ then Pi.single l (1 : ℝ) else 0)
        * G.dotCol φ x.1.1.1.2) t₀ j = G.dotCol φ x.1.1.1.2 l j := by
      simp only [Matrix.mul_apply, Matrix.of_apply, ite_true, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    exact h5.symm.trans h4
  · exact eq_zero_of_nhd hχ (hK.dot θ x.1.1.1.1) h𝒳 ⟨h₀, hh₀⟩ (fun h hh =>
      funext fun t => funext fun j => (h2 h hh t j i₀).2.1) v
  · exact eq_neg_of_add_eq_zero_right (h2 h₀ hh₀ t₀ j i).2.2

end Isolated

/-- The directions along which no number of a core moves are among the pairs of equation (8). -/
private theorem finrank_still_le (K : Core T J) (θ : K.Wt d) :
    Module.finrank ℝ (K.still θ) ≤ Module.finrank ℝ (K.pairs θ) := by
  let g : K.still θ →ₗ[ℝ] K.pairs θ :=
    { toFun := fun x => ⟨((x : K.Wt d), 0), fun v t j => by
        have h1 : K.dot θ v (x : K.Wt d) = 0 := x.2 v
        show K.dot θ v (x : K.Wt d) t j = 0 * _
        rw [h1, zero_mul]
        rfl⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero (0 : T → J → ℝ)).symm)
      map_smul' := fun c _ => Subtype.ext (Prod.ext rfl (smul_zero c).symm) }
  have hg : Function.Injective g := fun x y h =>
    Subtype.ext (congrArg (fun z : K.pairs θ => (z : K.Wt d × (T → J → ℝ)).1) h)
  exact LinearMap.finrank_le_finrank_of_injective hg

/-- **A layer with a normalization after the gate can be isolated,** if neither its core nor its output
gates have other symmetries. -/
theorem gatedNorm_isolated [Nonempty T] [Nonempty d] {s₁ s₂ : ℕ} (hKa : K.Analytic)
    (hGa : AnalyticOnNhd ℝ G.up Set.univ) (hK : K.Rigid d s₁) (hG : G.Rigid d s₂)
    (hε : ∀ b, 0 < ε b) :
    Isolated (gatedNorm (d := d) K G a grp ε) (s₁ + s₂ + Fintype.card J) := by
  classical
  intro χ hχ U _ _ _ R hR
  obtain ⟨θ, hθ, hval⟩ := hK
  obtain ⟨φ, hφ, y, hy, hyi⟩ := hG
  obtain ⟨𝒳, h𝒳, h𝒳c, hne, hz, hp⟩ := exists_nhd_of_gates (T := T) hχ hy
    (f := fun (i : T × J) v => K.val θ v i.1 i.2)
    (fun i v hv => analyticAt_entry (hKa.val_right θ v hv) i.1 i.2) (fun i => hval i.1 i.2)
  -- for positive numbers of the gates no number under a root vanishes
  have h𝒱 : IsPreconnected {ς : T × J → ℝ | ∀ i, 0 < ς i} := Convex.isPreconnected
    fun _ hx _ hy _ _ ha hb hab i => convex_Ioi (0 : ℝ) (hx i) (hy i) ha hb hab
  have h𝒯 : ∀ x, AnalyticOnNhd ℝ (fun p => gatedNormMap K G a grp ε χ θ φ R p x)
      (Set.univ ×ˢ 𝒳 ×ˢ {ς : T × J → ℝ | ∀ i, 0 < ς i}) := by
    rintro x ⟨μ, h, ς⟩ ⟨_, hh, hς⟩
    refine analyticAt_gatedNormMap hχ hKa hR x fun t j => ?_
    refine add_pos_of_pos_of_nonneg (div_pos (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩, ?_⟩) (card_group_pos grp j))
        (mul_nonneg (hε _).le (sq_nonneg _))
    exact sq_pos_of_ne_zero (mul_ne_zero
      (a.level_ne_zero (hz h hh t j).ne' (hς (t, j)).ne') (hp h hh (t, j)))
  -- large weights of the output gates
  obtain ⟨lam, hle, hlam⟩ := ((eventually_finrank_le_of_gates hχ hyi h𝒳 h𝒳c hne hz h𝒱
    (fun _ => one_pos) (𝒯 := gatedNormMap K G a grp ε χ θ φ R) h𝒯).and
      (eventually_gt_atTop 0)).exists
  refine ⟨(((θ, G.grow lam φ), fun _ => 1), Matrix.of fun _ _ => 1), ?_⟩
  -- the solutions with free numbers
  have hfree : Module.finrank ℝ
      (⨅ p : (𝒳 ×ˢ {ς : T × J → ℝ | ∀ i, 0 < ς i} : Set (Matrix T d ℝ × (T × J → ℝ))),
        LinearMap.ker (gatedNormMap K G a grp ε χ θ φ R (1, p)) :
          Submodule ℝ ((((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × U))
            ≤ s₁ + s₂ + Fintype.card J + Module.finrank ℝ (commonKer R) := by
    set S : Submodule ℝ ((((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × U) :=
      ⨅ p : (𝒳 ×ˢ {ς : T × J → ℝ | ∀ i, 0 < ς i} : Set (Matrix T d ℝ × (T × J → ℝ))),
        LinearMap.ker (gatedNormMap K G a grp ε χ θ φ R (1, p)) with hS
    have hmem : ∀ x ∈ S, (∀ h, R h x.2 = 0) ∧ G.dotCol φ x.1.1.1.2 = 0 ∧
        (∀ v, K.dot θ v x.1.1.1.1 = 0) ∧ ∀ j i, x.1.2 j i = -x.1.1.2 j := fun x hx =>
      gatedNormMap_free (a := a) hχ hKa hR hε h𝒳 hne hz hp fun h hh ς hς =>
        LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx ⟨(h, ς), hh, hς⟩)
    let g : S →ₗ[ℝ] ((K.still θ × G.still φ) × (J → ℝ)) × commonKer R :=
      { toFun := fun x => (((⟨x.1.1.1.1.1, (hmem x.1 x.2).2.2.1⟩,
          ⟨x.1.1.1.1.2, G.mem_still.2 (hmem x.1 x.2).2.1⟩), x.1.1.1.2),
            ⟨x.1.2, mem_commonKer.2 (hmem x.1 x.2).1⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hg : Function.Injective g := by
      refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx => ?_)
      have e1 : x.1.1.1.1.1 = 0 := congrArg (fun z => z.1.1.1.1) hx
      have e2 : x.1.1.1.1.2 = 0 := congrArg (fun z => z.1.1.2.1) hx
      have e3 : x.1.1.1.2 = 0 := congrArg (fun z => z.1.2) hx
      have e4 : x.1.2 = 0 := congrArg (fun z => z.2.1) hx
      have e5 : x.1.1.2 = 0 := by
        funext j i
        rw [(hmem x.1 x.2).2.2.2 j i, e3]
        exact neg_zero
      exact Subtype.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext e1 e2) e3) e5) e4)
    refine (LinearMap.finrank_le_finrank_of_injective hg).trans ?_
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card]
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (add_le_add ((finrank_still_le K θ).trans hθ) hφ) _) _
  -- the solutions at the weights of the layer are images of solutions of `gatedNormMap`
  refine le_trans ?_ (hle.trans hfree)
  let σ : ((((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × U) →ₗ[ℝ]
      ((((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × U) :=
    (((LinearMap.id.prodMap (G.growDir lam)).prodMap LinearMap.id).prodMap LinearMap.id).prodMap
      LinearMap.id
  have key : ∀ S S' : Submodule ℝ ((((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ) × U),
      S ≤ S'.map σ → Module.finrank ℝ S ≤ Module.finrank ℝ S' := fun S S' h =>
    (Submodule.finrank_mono h).trans (Submodule.finrank_map_le σ _)
  refine key _ _ ?_
  rintro ⟨⟨⟨⟨θ', φ'⟩, γ'⟩, ω'⟩, u⟩ hx
  obtain ⟨φ₁, rfl⟩ := G.growDir_surjective hlam.ne' φ'
  refine ⟨((((θ', φ₁), γ'), ω'), u), (Submodule.mem_iInf _).2 fun h => LinearMap.mem_ker.2 ?_, rfl⟩
  rw [gatedNormMap_eq hKa hGa hε hlam]
  exact (mem_commonKer (U := (gatedNorm (d := d) K G a grp ε).Wt × U)).1 hx (h : Matrix T d ℝ)

end GatedNorm

end LinearHybrid
