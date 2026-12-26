import LinearHybrid.Layers.Mamba3Second
import LinearHybrid.Layers.Mamba3Symmetries

/-!
# The memory of Mamba-3 has no other symmetries

This is the part "Mamba-3" of the proof of Lemma 7. The memory is `mamba3Core`
(`LinearHybrid/Layers/Mamba3Defs.lean`), and its symmetries are in
`LinearHybrid/Layers/Mamba3Symmetries.lean`: the maps (iv) of Proposition 2, and without output
normalization the rescalings (ii) of the columns of `W_V`.

* `mamba3Core_rigid`: without output normalization there are no other symmetries.
* `mamba3Core_normRigid`: with an output normalization there are none either.

The proof looks at one set of weights (`LinearHybrid/Layers/Mamba3Special.lean`), at inputs with one
row that is not zero, and at the second token (`LinearHybrid/Layers/Mamba3Second.lean`).
-/

namespace LinearHybrid

open Matrix HyperLatent SoftmaxHead Mamba3Head
open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {H R U V : Type} [Fintype H] [Fintype R] [Fintype U] [Fintype V] [DecidableEq H]
  [DecidableEq R] [DecidableEq U] [DecidableEq V] {εq εk : ℝ} {d : Type} [Fintype d]

section Special

variable [DecidableEq d] {ι : RotChan R U → d} {κ : R → d} {ρ : V → d} {l₀ : RotChan R U}
  {r : Fin 3 → ℝ} {g : RotChan R U → ℝ} {W' : Matrix d (Mamba3Col H R U V) ℝ}
  {e' : Mamba3Params H R U}

/-- **The directions of equation (8) at the special weights.** If the numbers `ϑ` of one token, the
motions of `γ^K` and that of `δ` for one head are zero, then the direction is zero. -/
private theorem special_eq_zero [Nonempty V] (hn : 2 ≤ n) (hq : 0 < εq) (hk : 0 < εk)
    (hι : Function.Injective (Sum.elim ι κ)) (hg : ∀ l, 0 < g l)
    (hg2 : ∀ l j, l ≠ j → g l ^ 2 ≠ g j ^ 2) (hr0 : ∀ i, 0 < r i) (hr : LinearIndependent ℚ r)
    {ϑ : Fin n → H × V → ℝ}
    (hE : ∀ v t hj, (mamba3Core n H R U V εq εk).dot (specialW H ι κ ρ l₀ r, specialE H g) v
        (W', e') t hj
      = ϑ t hj * (mamba3Core n H R U V εq εk).val (specialW H ι κ ρ l₀ r, specialE H g) v t hj)
    {t₀ : Fin n} (h1 : ϑ t₀ = 0) (h2 : ∀ m, e'.2.1 (.inl (m, 0)) = 0)
    (h3 : ∀ u, e'.2.1 (.inr u) = 0)
    {h₀ : H} (h4 : e'.2.2.2.2.2 h₀ = 0) : W' = 0 ∧ e' = 0 ∧ ϑ = 0 := by
  have hK := mamba3Core_analytic (n := n) (H := H) (R := R) (U := U) (V := V) hq hk
  have hι' : Function.Injective ι := hι.comp Sum.inl_injective
  -- step 1, for every token
  have h5 := fun t h => stepOne (ρ := ρ) (l₀ := l₀) (r := r) (W' := W') (e' := e') (h := h)
    (ϑ := fun j => ϑ t (h, j)) hq hk hι' (fun l => (hg l).ne') fun j =>
      oneRowEq_free hq hk hr0 hr (oneRowEq_of_dot hK hq hk (t := t) (fun v j => by
        rw [hE v t (h, j), zero_mul, add_zero]) j)
  -- step 2, for every head
  have h6 := fun h => stepTwo (V := V) (ρ := ρ) (l₀ := l₀) (r := r) (W' := W') (e' := e') (h := h)
    hq hk hι hg hg2 fun x x₀ => by
      obtain ⟨j⟩ := ‹Nonempty V›
      obtain ⟨hm, hs, hv, hκ⟩ := h5 ⟨1, hn⟩ h
      exact secondEq_free hq (fun m hm => Sum.inr_ne_inl (hι (a₁ := .inr m) (a₂ := .inl l₀) hm))
        hr0 hr x₀ (fun x => secondEq_of_dot hK hq hk hn (ϑ := fun j => ϑ ⟨1, hn⟩ (h, j)) j hm hs
          (fun x => hv x j) (fun x => hκ x j) (fun v => hE v _ _) x x₀) x
  -- the gains
  have h7 : ∀ μ : RotChan R U → ℝ, (∀ m, μ (.inl (m, 0)) = μ (.inl (m, 1))) →
      (∀ l, e'.2.1 l = g l * μ l) → μ = 0 := by
    intro μ hμ hγ
    have h8 : ∀ l, e'.2.1 l = 0 → μ l = 0 := fun l hl =>
      (mul_eq_zero.1 ((hγ l).symm.trans hl)).resolve_left (hg l).ne'
    funext l
    rcases l with ⟨m, a⟩ | u
    · fin_cases a
      · exact h8 _ (h2 m)
      · exact (hμ m).symm.trans (h8 _ (h2 m))
    · exact h8 _ (h3 u)
  have h8 : e'.2.1 = 0 ∧ ∀ h l, e'.1 l = e'.2.2.2.2.2 h := by
    refine ⟨?_, fun h l => ?_⟩
    · obtain ⟨-, -, -, -, -, -, μ, hμ, hγK, -⟩ := h6 h₀
      funext l
      rw [hγK, h7 μ hμ hγK, Pi.zero_apply, mul_zero]
    · obtain ⟨-, -, -, -, -, -, μ, hμ, hγK, hγQ⟩ := h6 h
      rw [hγQ, h7 μ hμ hγK, Pi.zero_apply, sub_zero]
  have hδ : ∀ h, e'.2.2.2.2.2 h = 0 := fun h => ((h8.2 h l₀).symm.trans (h8.2 h₀ l₀)).trans h4
  have hϑ : ∀ t h j, ϑ t (h, j) = 0 := by
    intro t h j
    have e1 := (h5 t h).2.2.1 (Pi.single (ρ j) 1) j
    have e2 := (h5 t₀ h).2.2.1 (Pi.single (ρ j) 1) j
    rw [e1, hδ, h1, Pi.single_eq_same, mul_one, mul_one, sub_zero, sub_zero] at e2
    exact e2
  -- a column that no input sees is zero
  have h9 : ∀ c, (∀ x : d → ℝ, (x ᵥ* W') c = 0) → ∀ i, W' i c = 0 := by
    intro c hc i
    have e1 := hc (Pi.single i 1)
    rwa [Matrix.single_one_vecMul] at e1
  have h10 : W' = 0 := by
    ext i c
    cases c with
    | q l => exact congrFun (congrFun (h6 h₀).2.1 i) l
    | k l => exact congrFun (congrFun (h6 h₀).2.2.1 i) l
    | v h j => exact h9 _ (fun x => by rw [(h5 t₀ h).2.2.1 x j, hϑ, hδ, sub_zero, zero_mul]) i
    | step h => exact h9 _ (fun x => by
        have e1 := (h5 t₀ h).2.1 x
        have e2 := (h5 t₀ h).2.1 0
        rw [Matrix.zero_vecMul, Pi.zero_apply, zero_add] at e2
        rwa [e2, add_zero] at e1) i
    | decay h => exact h9 _ (h6 h).1 i
    | mix h => exact h9 _ (h5 t₀ h).1 i
    | angle m => exact congrFun (congrFun (h6 h₀).2.2.2.1 i) m
  refine ⟨h10, ?_, funext fun t => funext fun hj => hϑ t hj.1 hj.2⟩
  refine Prod.ext (funext fun l => (h8.2 h₀ l).trans h4) (Prod.ext h8.1 (Prod.ext
    (funext fun h => (h6 h).2.2.2.2.1) (Prod.ext (funext fun h => (h6 h).2.2.2.2.2.1)
      (Prod.ext (funext fun h => ?_) (funext hδ)))))
  have e1 := (h5 t₀ h).2.1 0
  rwa [Matrix.zero_vecMul, Pi.zero_apply, zero_add] at e1

/-- At the special weights no output vanishes for all inputs. -/
private theorem special_val_ne (hq : 0 < εq) (hk : 0 < εk) (hg : ∀ l, 0 < g l) (t : Fin n)
    (hj : H × V) : ∃ v, (mamba3Core n H R U V εq εk).val
      (specialW H ι κ ρ l₀ r, specialE H g) v t hj ≠ 0 := by
  let x : d → ℝ := Pi.single (ρ hj.2) 1
  refine ⟨fun s => if s = t then x else 0, ?_⟩
  have h1 : 0 ≤ ownScore εq εk (specialW (V := V) H ι κ ρ l₀ r) (specialE H g) hj.1 x := by
    rw [special_ownScore]
    refine Finset.sum_nonneg fun l _ => ?_
    rw [gainRow_eq, gainRow_eq]
    have h2 := normFactor_pos hq (unitCols ι) x
    have h3 := normFactor_pos hk (unitCols ι) x
    have h4 : 0 ≤ g l * (normFactor εq (unitCols ι) x * normFactor εk (unitCols ι) x)
        * ((x ᵥ* unitCols ι) l * (x ᵥ* unitCols ι) l) :=
      mul_nonneg (mul_pos (hg l) (mul_pos h2 h3)).le (mul_self_nonneg _)
    refine h4.trans_eq ?_
    ring
  have h2 : 0 < ownWeight εq εk (x ᵥ* specialW (V := V) H ι κ ρ l₀ r) (specialE H g) hj.1 := by
    rw [special_ownWeight]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_pos (Real.sigmoid_pos _) (softplus_pos _)).le h1) one_pos
  rw [val_oneRow (t := t) _ (fun s hs => ite_eq_right hs.ne) hj.1 hj.2, ite_eq_left rfl]
  refine mul_ne_zero h2.ne' ?_
  have h3 := special_v (V := V) (ι := ι) (κ := κ) (ρ := ρ) (l₀ := l₀) (r := r) x hj.1 hj.2
  refine fun h4 => one_ne_zero (α := ℝ) ?_
  rw [← h4]
  refine Eq.trans ?_ h3.symm
  exact (Pi.single_eq_same (M := fun _ => ℝ) (ρ hj.2) 1).symm

end Special

omit [DecidableEq R] [DecidableEq U] in
/-- Weights as in `special_eq_zero` exist. -/
private theorem exists_special [Nonempty (RotChan R U)]
    (hd : 2 * Fintype.card R + Fintype.card U + Fintype.card R ≤ Fintype.card d) :
    ∃ (ι : RotChan R U → d) (κ : R → d) (r : Fin 3 → ℝ) (g : RotChan R U → ℝ),
      Function.Injective (Sum.elim ι κ) ∧ (∀ l, 0 < g l) ∧ (∀ l j, l ≠ j → g l ^ 2 ≠ g j ^ 2) ∧
        (∀ i, 0 < r i) ∧ LinearIndependent ℚ r := by
  have h1 : Fintype.card (RotChan R U ⊕ R) ≤ Fintype.card d := by
    refine le_trans (le_of_eq ?_) hd
    simp [Fintype.card_sum, Fintype.card_prod, mul_comm]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h1
  obtain ⟨r, hr0, hr⟩ := exists_pos_independent (Fin 3)
  have h2 : ∀ l : RotChan R U, 0 < ((Fintype.equivFin (RotChan R U) l : ℕ) : ℝ) + 1 := fun l =>
    Nat.cast_add_one_pos _
  refine ⟨fun l => f (.inl l), fun m => f (.inr m), r,
    fun l => ((Fintype.equivFin (RotChan R U) l : ℕ) : ℝ) + 1, ?_, h2, fun l j hlj h3 => hlj ?_,
      hr0, hr⟩
  · have h3 : Sum.elim (fun l => f (.inl l)) (fun m => f (.inr m)) = f := by
      funext a
      rcases a with a | a <;> rfl
    rw [h3]
    exact f.injective
  · have h4 := (pow_left_inj₀ (h2 l).le (h2 j).le two_ne_zero).1 h3
    exact (Fintype.equivFin (RotChan R U)).injective
      (Fin.ext (by exact_mod_cast add_right_cancel h4))

/-- **The memory has no other symmetries,** without output normalization. -/
theorem mamba3Core_rigid [Nonempty H] [Nonempty (RotChan R U)] [Nonempty V] (hn : 2 ≤ n)
    (hd : 2 * Fintype.card R + Fintype.card U + Fintype.card R ≤ Fintype.card d)
    (hq : 0 < εq) (hk : 0 < εk) :
    (mamba3Core n H R U V εq εk).Rigid d (Fintype.card H * Fintype.card V
      + (Fintype.card R + Fintype.card U) + 1) := by
  classical
  obtain ⟨ι, κ, r, g, hι, hg, hg2, hr0, hr⟩ := exists_special (R := R) (U := U) (d := d) hd
  obtain ⟨l₀⟩ := ‹Nonempty (RotChan R U)›
  obtain ⟨h₀⟩ := ‹Nonempty H›
  let ρ : V → d := fun _ => ι l₀
  let θ : (mamba3Core n H R U V εq εk).Wt d := (specialW H ι κ ρ l₀ r, specialE H g)
  refine ⟨θ, ?_, special_val_ne hq hk hg⟩
  -- a pair is determined by the numbers `ϑ` of one token and the motions of `γ^K` and `δ`
  let t₀ : Fin n := ⟨0, zero_lt_two.trans_le hn⟩
  let l : (mamba3Core n H R U V εq εk).pairs θ →ₗ[ℝ] (H × V → ℝ) × (R ⊕ U → ℝ) × ℝ :=
    { toFun := fun x => (x.1.2 t₀, Sum.elim (fun m => x.1.1.2.2.1 (.inl (m, 0)))
        (fun u => x.1.1.2.2.1 (.inr u)), x.1.1.2.2.2.2.2.2 h₀)
      map_add' := fun x y => Prod.ext rfl (Prod.ext (funext fun a => by cases a <;> rfl) rfl)
      map_smul' := fun c x => Prod.ext rfl (Prod.ext (funext fun a => by cases a <;> rfl) rfl) }
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun x hx => Subtype.ext ?_
    obtain ⟨⟨⟨W', e'⟩, ϑ⟩, hE⟩ := x
    have h1 : ϑ t₀ = 0 := congrArg Prod.fst hx
    have h2 := congrArg (fun p => p.2.1) hx
    have h3 : e'.2.2.2.2.2 h₀ = 0 := congrArg (fun p => p.2.2) hx
    obtain ⟨h4, h5, h6⟩ := special_eq_zero (ρ := ρ) (l₀ := l₀) hn hq hk hι hg hg2 hr0 hr
      (W' := W') (e' := e') (ϑ := ϑ) (fun v t hj => hE v t hj) h1 (fun m => congrFun h2 (.inl m))
        (fun u => congrFun h2 (.inr u)) h3
    exact Prod.ext (Prod.ext h4 h5) h6
  have h1 := LinearMap.finrank_le_finrank_of_injective hl
  rwa [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Module.finrank_self, Fintype.card_prod, Fintype.card_sum,
    ← add_assoc] at h1

/-- **The memory has no other symmetries,** in the form that an output normalization needs. -/
theorem mamba3Core_normRigid [Nonempty H] [Nonempty (RotChan R U)] [Nonempty V] (hn : 2 ≤ n)
    (hd : 2 * Fintype.card R + Fintype.card U + Fintype.card R ≤ Fintype.card d)
    (hdv : Fintype.card V ≤ Fintype.card d) (hq : 0 < εq) (hk : 0 < εk) :
    (mamba3Core n H R U V εq εk).NormRigid d Prod.fst
      (Fintype.card R + Fintype.card U + 1) := by
  classical
  obtain ⟨ι, κ, r, g, hι, hg, hg2, hr0, hr⟩ := exists_special (R := R) (U := U) (d := d) hd
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hdv
  obtain ⟨l₀⟩ := ‹Nonempty (RotChan R U)›
  obtain ⟨h₀⟩ := ‹Nonempty H›
  let θ : (mamba3Core n H R U V εq εk).Wt d := (specialW H ι κ ρ l₀ r, specialE H g)
  refine ⟨θ, ?_, special_val_ne hq hk hg, fun η ϑ c hc hE => ?_⟩
  · -- a direction that does not move the outputs is determined by the motions of `γ^K` and `δ`
    let t₀ : Fin n := ⟨0, zero_lt_two.trans_le hn⟩
    let l : (mamba3Core n H R U V εq εk).still θ →ₗ[ℝ] (R ⊕ U → ℝ) × ℝ :=
      { toFun := fun x => (Sum.elim (fun m => x.1.2.2.1 (.inl (m, 0)))
          (fun u => x.1.2.2.1 (.inr u)), x.1.2.2.2.2.2.2 h₀)
        map_add' := fun x y => Prod.ext (funext fun a => by cases a <;> rfl) rfl
        map_smul' := fun c x => Prod.ext (funext fun a => by cases a <;> rfl) rfl }
    have hl : Function.Injective l := by
      refine (injective_iff_map_eq_zero l).2 fun x hx => Subtype.ext ?_
      obtain ⟨⟨W', e'⟩, hE⟩ := x
      have h2 := congrArg Prod.fst hx
      have h3 : e'.2.2.2.2.2 h₀ = 0 := congrArg Prod.snd hx
      obtain ⟨h4, h5, -⟩ := special_eq_zero (ρ := ρ) (l₀ := l₀) hn hq hk hι hg hg2 hr0 hr
        (W' := W') (e' := e') (ϑ := 0) (t₀ := t₀) (fun v t hj => by
          rw [show (mamba3Core n H R U V εq εk).dot θ v (W', e') = 0 from hE v]
          exact (zero_mul _).symm) rfl (fun m => congrFun h2 (.inl m))
          (fun u => congrFun h2 (.inr u)) h3
      exact Prod.ext h4 h5
    have h1 := LinearMap.finrank_le_finrank_of_injective hl
    rwa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self,
      Fintype.card_sum] at h1
  · -- the equation (9)
    have hK := mamba3Core_analytic (n := n) (H := H) (R := R) (U := U) (V := V) hq hk
    obtain ⟨W', e'⟩ := η
    funext t hj
    obtain ⟨h, j⟩ := hj
    -- the sum over the channels of the head `h`
    have h1 : ∀ f : H × V → ℝ, ∑ l with l.1 = h, f l = ∑ j, f (h, j) := by
      intro f
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single h]
      · exact Finset.sum_congr rfl fun j _ => ite_eq_left rfl
      · exact fun h' _ hh => Finset.sum_eq_zero fun j _ => ite_eq_right hh
      · exact fun hh => absurd (Finset.mem_univ _) hh
    have h2 : ∀ v j, (mamba3Core n H R U V εq εk).dot (specialW H ι κ ρ l₀ r, specialE H g) v
          (W', e') t (h, j)
        = (ϑ t (h, j) + c h * ∑ l, ϑ t (h, l) * (mamba3Core n H R U V εq εk).val
            (specialW H ι κ ρ l₀ r, specialE H g) v t (h, l) ^ 2)
          * (mamba3Core n H R U V εq εk).val (specialW H ι κ ρ l₀ r, specialE H g) v t (h, j) := by
      intro v j
      have h3 := hE v t (h, j)
      rw [h1] at h3
      exact h3
    have hι' : Function.Injective ι := hι.comp Sum.inl_injective
    exact congrFun (stepOne_ratio (κ := κ) (l₀ := l₀) (r := r) (ϑ := fun j => ϑ t (h, j)) hq hk hι'
      ρ.injective (fun l => (hg l).ne') (hc h) fun j => oneRowEq_free hq hk hr0 hr
        (oneRowEq_of_dot hK hq hk h2 j)) j

end LinearHybrid
