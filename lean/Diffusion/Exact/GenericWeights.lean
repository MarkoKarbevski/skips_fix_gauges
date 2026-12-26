import Diffusion.Exact.GenericFieldsB
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Theorem 5: almost all weights are good

Paper, Appendix B.5: "We choose finitely many timesteps, `0` and at most `d - 1` others […]. The
modulations at these timesteps take all values in an open set […]. *Generic* refers to the
modulations and to all weights."

* `generically_goodAt`: the conditions of `GoodAt` hold for generic weights and modulations.
* `generically_mods`: a generic condition on the matrices and the modulations holds for generic
  weights of the network, whose modulations come from the timestep pathway.
* `generically_good`: generic weights are good for given timesteps.
-/

namespace Diffusion.Qwen21.Design

open Matrix
open HyperLatent (Generically)
open scoped Matrix.Norms.Elementwise

variable {N : Design} [NeZero N.B] {T : Type*} [Fintype T] [DecidableEq T]

/-- **The conditions of `GoodAt`** hold for generic matrices and modulations, for at least `d - 1`
timesteps. -/
theorem generically_goodAt (hN : N.InScope) (hT : N.d ≤ Fintype.card T + 1) :
    Generically fun p : N.Wts × (Fin 5 → Option T → Fin N.d → ℝ) => GoodAt p.1 p.2 := by
  have hd := hN.le_d
  have hd0 : 0 < N.d := by omega
  have hH : 0 < N.H := lt_of_lt_of_le two_pos hN.two_le_H
  have hp := hN.p_pos
  -- the conditions, one after the other
  have h1 := (((GenericFields.mod_ne (N := N) (T := T)).and GenericFields.WV_unit).and
    GenericFields.WO_unit).and (GenericFields.inv_scale_heads hp)
  have h2 := (((GenericFields.inv_mod (N := N) (T := T) hd).and
    (GenericFields.gate_row hp hN.two_le_H)).and (GenericFields.gate_mono (by omega))).and
      (GenericFields.E_cols hd hN.two_le_dIn)
  have h3 := (((GenericFields.scale_span (N := N) hT).and
    (GenericFields.D_rows hN.three_le_dOut)).and GenericFields.ratio).and
      (GenericFields.T_onto hN.d_le_text)
  have h4 := (((GenericFields.T₂_unit (N := N) (T := T)).and GenericFields.T₂_row).and
    (Generically.all fun a => GenericFields.weight_ne (.gain a))).and GenericFields.WQ_rank
  have h5 := (((GenericFields.WK_onto (N := N) (T := T) hd0 hp hN.two_le_H).and
    (GenericFields.WQ_onto hd0 hp hN.two_le_H)).and
      (Generically.all fun b => .all fun x => GenericFields.weight_ne (.gQ b x))).and
        (Generically.all fun b => .all fun x => GenericFields.weight_ne (.gK b x))
  have h6 := (((GenericFields.gK_sq (N := N) (T := T)).and (GenericFields.read_span hN hT)).and
    (GenericFields.read_diag hN hT)).and (GenericFields.read_out hN)
  have h7 := (((GenericFields.head_out (T := T) hN).and (GenericFields.text_pair hN)).and
    (GenericFields.image_pair hN)).and (GenericFields.fill_image hN)
  have h8 := (((GenericFields.fill_text (N := N) (T := T)).and
    (GenericFields.head_visible hN)).and (GenericFields.gate_rows hN.three_le_hid)).and
      (GenericFields.output_cols hN.three_le_hid)
  have h9 := (((GenericFields.value_indep (T := T) hN).and (GenericFields.gate_ne hN)).and
    (GenericFields.value_ne hN)).and (GenericFields.output_ne hN)
  have h10 := ((GenericFields.WV_top (N := N) (T := T) hH).and
    (Generically.all fun b => .all fun i => .all fun a =>
      GenericFields.weight_ne (.value b i a))).and
        (Generically.all fun a => .all fun i => .all fun x =>
          GenericFields.weight_ne (.WQ 0 i a x))
  refine ((((h1.and h2).and (h3.and h4)).and ((h5.and h6).and (h7.and h8))).and
    (h9.and h10)).mono ?_
  rintro p ⟨⟨⟨⟨⟨⟨⟨mod_ne, WV_unit⟩, WO_unit⟩, inv_scale_heads⟩,
    ⟨⟨⟨inv_mod, gate_row⟩, gate_mono⟩, E_cols⟩⟩,
    ⟨⟨⟨⟨scale_span, D_rows⟩, ratio⟩, T_onto⟩, ⟨⟨⟨T₂_unit, T₂_row⟩, gain_ne⟩, WQ_rank⟩⟩⟩,
    ⟨⟨⟨⟨⟨WK_onto, WQ_onto⟩, gQ_ne⟩, gK_ne⟩, ⟨⟨⟨gK_sq, read_span⟩, read_diag⟩, read_out⟩⟩,
    ⟨⟨⟨⟨head_out, text_pair⟩, image_pair⟩, fill_image⟩,
    ⟨⟨⟨fill_text, head_visible⟩, gate_rows⟩, output_cols⟩⟩⟩⟩,
    ⟨⟨⟨⟨value_indep, gate_ne⟩, value_ne⟩, output_ne⟩, ⟨⟨WV_top, value_top⟩, WQ_row⟩⟩⟩
  exact {
    mod_ne := mod_ne
    WV_unit := WV_unit 0
    WO_unit := WO_unit 0
    inv_scale_heads := inv_scale_heads
    inv_gate := fun j₁ j₂ hj => inv_mod 1 _ _ fun h => hj (Option.some.inj h)
    gate_row := gate_row
    gate_mono := gate_mono
    E_cols := E_cols
    scale_span := scale_span
    D_rows := D_rows
    ratio := ratio
    T_onto := T_onto
    T₂_unit := T₂_unit
    T₂_row := T₂_row
    gain_ne := gain_ne
    WQ_rank := WQ_rank
    WK_onto := WK_onto
    WQ_onto := WQ_onto
    gQ_ne := gQ_ne
    gK_ne := gK_ne
    gK_sq := gK_sq
    read_span := read_span
    read_diag := read_diag 0
    read_out := read_out
    inv_scale := inv_mod 0
    head_out := head_out 0
    text_pair := fun j i => text_pair 0 j none i
    image_pair := image_pair 0
    fill_image := fill_image 0
    fill_text := fill_text 0
    -- the inverse of all heads together gives one for every head
    WV_inj := fun b i => (WV_unit b).imp' (fun U => U i) fun U hU => by
      rw [hU.1 i i, ite_eq_left rfl]
    WO_surj := fun b i => (WO_unit b).imp' (fun R => R i) fun R hR => by
      rw [hR.1 i i, ite_eq_left rfl]
    head_visible := head_visible
    gate_rows := gate_rows
    output_cols := output_cols
    value_indep := value_indep
    gate_ne := gate_ne
    value_ne := value_ne
    output_ne := output_ne
    WV_top := WV_top
    value_top := fun b i a _ => value_top b i a
    WQ_row := fun a => ⟨⟨0, hH⟩, (⟨0, hp⟩, 0), WQ_row a _ _⟩ }

/-! ### The modulations of the network -/

/-- The weights `θ`, with the matrices `A`, `B` and `M` of the pathway from `θ'`. -/
private def mix (θ θ' : N.Wts) : N.Wts := fun e => match e with
  | .A r j => θ' (.A r j)
  | .B i j => θ' (.B i j)
  | .M k i j => θ' (.M k i j)
  | e => θ e

omit [NeZero N.B] [DecidableEq T] in
/-- The modulations at given timesteps are smooth in the weights. -/
private theorem contDiff_modsAt (t : T → ℝ) :
    ContDiff ℝ ⊤ fun θ : N.Wts => modsAt θ t := by
  refine contDiff_pi.2 fun k => contDiff_pi.2 fun j => ?_
  simp only [modsAt, modAt]
  by_cases hk : k = 1 ∨ k = 3
  · simp only [hk, ite_true]
    exact contDiff_gates_of contDiff_id k _
  · simp only [hk, ite_false]
    exact contDiff_scale_of contDiff_id k _

omit [NeZero N.B] [DecidableEq T] in
/-- **All modulations near zero are modulations of the network:** for modulations `m` between `-1`
and `1` and weights `θ'` there are weights with these modulations that differ from `θ'` only in the
matrices `A`, `B` and `M` of the pathway. -/
private theorem exists_pathway (hN : N.InScope) (hT : Fintype.card T + 1 ≤ N.d) {t : T → ℝ}
    (ht : Function.Injective fun j : Option T => timeEmb N.ω (j.elim 0 t)) (θ' : N.Wts)
    {m : Fin 5 → Option T → Fin N.d → ℝ} (hm : ∀ k j i, m k j i ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ θ : N.Wts, mix θ θ' = θ' ∧ modsAt θ t = m := by
  have : Nonempty (Fin N.R) := ⟨⟨0, hN.R_pos⟩⟩
  have hd := hN.le_d
  have : Nonempty (Fin N.d) := ⟨⟨0, by omega⟩⟩
  -- number the timesteps, and take matrices `A` and `B` with independent rows `φ`
  let e : Option T ≃ Fin (Fintype.card T + 1) :=
    Fintype.equivFinOfCardEq Fintype.card_option
  obtain ⟨⟨A, B⟩, hAB⟩ := (generically_linearIndependent_noBias (m := Fin N.d) (k := Fin N.d) N.ω
    (S := Fintype.card T + 1) (by rwa [Fintype.card_fin])
    (t := fun s => (e.symm s).elim 0 t) (ht.comp e.symm.injective)).exists_mem
  -- the rows `φ(τ_j) M_k` can take all values
  obtain ⟨M, hM⟩ := exists_sum_smul_eq (E := Fin 5 → Fin N.d → ℝ) hAB fun s k i =>
    if k = 1 ∨ k = 3 then Real.artanh (m k (e.symm s) i) else m k (e.symm s) i - 1
  let θ : N.Wts := fun e => match e with
    | .A r j => A r j
    | .B i j => B i j
    | .M k i j => M i k j
    | e => θ' e
  have h1 : ∀ k j i, mod θ k (j.elim 0 t) i
      = if k = 1 ∨ k = 3 then Real.artanh (m k j i) else m k j i - 1 := by
    intro k j i
    have h2 := congrFun (congrFun (hM (e j)) k) i
    simp only [Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    exact h2
  refine ⟨θ, ?_, ?_⟩
  · funext e
    cases e <;> rfl
  · funext k j i
    by_cases hk : k = 1 ∨ k = 3
    · have h2 := h1 k j i
      rw [ite_eq_left hk] at h2
      simp only [modsAt, modAt, hk, ite_true, gates, h2]
      exact Real.tanh_artanh (hm k j i)
    · have h2 := h1 k j i
      rw [ite_eq_right hk] at h2
      simp only [modsAt, modAt, hk, ite_false, scale, h2]
      ring

omit [NeZero N.B] in
/-- **Generic modulations come from generic weights of the pathway:** let a condition on the weights
and on the modulations at the timestep `0` and at the timesteps `t j` hold generically, and let it
not depend on the matrices `A`, `B` and `M` of the pathway. If `τ` takes different values at these
timesteps, at most `d` in number, then the condition holds for generic weights with their own
modulations. -/
theorem generically_mods (hN : N.InScope) (hT : Fintype.card T + 1 ≤ N.d) {t : T → ℝ}
    (ht : Function.Injective fun j : Option T => timeEmb N.ω (j.elim 0 t))
    {P : N.Wts → (Fin 5 → Option T → Fin N.d → ℝ) → Prop}
    (hP : ∀ (θ θ' : N.Wts) (m : Fin 5 → Option T → Fin N.d → ℝ),
      (∀ e, (∀ r j, e ≠ .A r j) → (∀ i j, e ≠ .B i j) → (∀ k i j, e ≠ .M k i j) → θ e = θ' e) →
      P θ m → P θ' m)
    (h : Generically fun p : N.Wts × (Fin 5 → Option T → Fin N.d → ℝ) => P p.1 p.2) :
    Generically fun θ : N.Wts => P θ (modsAt θ t) := by
  obtain ⟨G, hG, ⟨⟨θ', m'⟩, h0⟩, hGP⟩ := h
  -- `G` at the modulations of `θ`; the pathway in the first argument is that of `θ'`
  have hmix : ContDiff ℝ ⊤ fun θ : N.Wts => mix θ θ' := by
    refine contDiff_pi.2 fun e => ?_
    cases e <;> simp only [mix] <;> fun_prop
  refine ⟨fun θ => G (mix θ θ', modsAt θ t), ?_, ?_, fun θ hθ => ?_⟩
  · exact hG.comp (hmix.prodMk (contDiff_modsAt t)).analyticOnNhd (Set.mapsTo_univ _ _)
  · -- `G` does not vanish at all modulations near zero
    obtain ⟨m, hm, hm0⟩ : ∃ m ∈ Metric.ball (0 : Fin 5 → Option T → Fin N.d → ℝ) 1,
        G (θ', m) ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 : AnalyticOnNhd ℝ (fun m => G (θ', m)) Set.univ :=
        hG.comp (analyticOnNhd_const.prod analyticOnNhd_id) (Set.mapsTo_univ _ _)
      exact h0 (h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ 0) (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) hall)
          (Set.mem_univ m'))
    -- these are the modulations of some weights
    obtain ⟨θ, h1, h2⟩ := exists_pathway hN hT ht θ' (m := m) fun k j i => by
      rw [mem_ball_zero_iff] at hm
      exact abs_lt.1 (lt_of_le_of_lt ((norm_le_pi_norm (m k j) i).trans
        ((norm_le_pi_norm (m k) j).trans (norm_le_pi_norm m k))) hm)
    refine ⟨θ, ?_⟩
    show G (mix θ θ', modsAt θ t) ≠ 0
    rwa [h1, h2]
  · -- the condition does not depend on the pathway in the first argument
    refine hP (mix θ θ') θ _ (fun e hA hB hM => ?_) (hGP _ hθ)
    cases e with
    | A r j => exact absurd rfl (hA r j)
    | B i j => exact absurd rfl (hB i j)
    | M k i j => exact absurd rfl (hM k i j)
    | _ => rfl

omit [Fintype T] [DecidableEq T] in
/-- `GoodAt` does not depend on the matrices `A`, `B` and `M` of the pathway. -/
private theorem goodAt_mix {θ θ' : N.Wts} {m : Fin 5 → Option T → Fin N.d → ℝ}
    (h : GoodAt θ m) : GoodAt (mix θ θ') m :=
  { h with }

/-- **Generic weights are good** for `d - 1` timesteps at which, and at `0`, `τ` takes different
values. -/
theorem generically_good (hN : N.InScope) (hT : Fintype.card T + 1 = N.d) {t : T → ℝ}
    (ht : Function.Injective fun j : Option T => timeEmb N.ω (j.elim 0 t)) :
    Generically fun θ : N.Wts => Good θ t := by
  refine generically_mods hN hT.le ht (fun θ θ' m h hθ => ?_) (generically_goodAt hN hT.ge)
  -- `θ'` is `θ` with another pathway
  have h1 : θ' = mix θ θ' := by
    funext e
    cases e with
    | A r j => rfl
    | B i j => rfl
    | M k i j => rfl
    | _ => exact (h _ (by simp) (by simp) (by simp)).symm
  rw [h1]
  exact goodAt_mix hθ

end Diffusion.Qwen21.Design
