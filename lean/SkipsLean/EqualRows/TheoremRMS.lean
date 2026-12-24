import SkipsLean.EqualRows.GoodRMS
import SkipsLean.EqualRows.MixedKinds

/-!
# Theorem 5.2 for `ε > 0` along the proof of the paper

Paper (dimension paper), Theorem 5.2 under pre-RMSNorm with `ε > 0`, with the proof of its
Appendix D: a readout of rank `d` is good at the last hidden state (Lemma D.2), good weights stay
good one block earlier (Proposition D.3), and good weights at the first hidden state give the
functional dimension at almost all weights (Lemma D.2). `EqualRows/MixedKinds.lean` proves the same
statement by another route, along rays of hidden states.

* `exists_goodAt_zero_rmsNorm`: all blocks, one after the other.
* `ae_funDim_ofBlocks_rmsNorm_of_goodAt`: the theorem, for any order and any mixture of the kinds of
  block.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise Topology

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees] {κ : Fin L → BlockSpec} {ε : ℝ}

omit [Fintype T] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: a row at which the later hidden states have no zero row is not zero. -/
private theorem ne_zero_thr {A : Arch T d L} {θ : Params A dIn dOut} {j : Fin (L + 1)} {v : d → ℝ}
    (h : NonzeroFrom A θ j (rowsEq T v)) (t : T) : v ≠ 0 := by
  rcases Fin.eq_castSucc_or_eq_last j with ⟨ℓ, rfl⟩ | rfl
  · exact ((nonzeroFrom_castSucc A θ ℓ _).1 h).1 t
  · exact (nonzeroFrom_last A θ _).1 h t

/-- **All blocks, one after the other, for `ε > 0`:** if every block has `BlockDataRMS` with the
number `d (d - 1) / 2 + s_ℓ` around every `1 v'`, `v' ≠ 0`, then some `θ` is good at the first
hidden state with the number `(L + 1) d (d - 1) / 2 + ∑ s_ℓ`. -/
theorem exists_goodAt_zero_rmsNorm [Nonempty T] (A : Arch T d L) (hε : 0 < ε)
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (s : Fin L → ℕ)
    (hdata : ∀ (k : Fin L) (v' : d → ℝ), v' ≠ 0 → ∀ O ∈ 𝓝 (rowsEq T v'),
      Nonempty (BlockDataRMS A k ε (Fintype.card d * (Fintype.card d - 1) / 2 + s k) O)) :
    ∃ (θ : Params A dIn dOut) (v : d → ℝ), GoodAt A false θ 0 v
      ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, s ℓ) := by
  classical
  generalize hg : Fintype.card d * (Fintype.card d - 1) / 2 = g at hdata ⊢
  -- at every hidden state: weights that are good there, with the number for the later blocks
  have key : ∀ j : Fin (L + 1), ∃ (θ : Params A dIn dOut) (v : d → ℝ) (n : ℕ),
      GoodAt A false θ j v n ∧
        n + (j : ℕ) * g + ∑ ℓ : Fin L, (if ℓ.castSucc < j then s ℓ else 0)
          = (L + 1) * g + ∑ ℓ, s ℓ := by
    intro j
    induction j using Fin.reverseInduction with
    | last =>
      -- a readout of rank `d`, and any row `v ≠ 0`
      obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hdOut
      obtain ⟨θ, hD⟩ : ∃ θ : Params A dIn dOut, θ.D.rank = Fintype.card d := by
        refine ⟨⟨0, fun _ => 0, fun _ => 0, Matrix.of fun i o => if o = ι i then 1 else 0⟩, ?_⟩
        refine Matrix.mulVec_surjective_iff_rank_eq_card.1
          (Matrix.mulVec_surjective_iff_exists_right_inverse.2
            ⟨Matrix.of fun o i => if o = ι i then 1 else 0, ?_⟩)
        ext i i'
        show ∑ o, (if o = ι i then (1 : ℝ) else 0) * (if o = ι i' then 1 else 0) = _
        rw [Finset.sum_eq_single_of_mem (ι i) (Finset.mem_univ _) fun o _ ho => by
          simp only [ho, ite_false, zero_mul]]
        simp only [ite_true, one_mul, ι.apply_eq_iff_eq, Matrix.one_apply]
      obtain ⟨i₀⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
      refine ⟨θ, fun _ => 1, g, hg ▸
        goodAt_last_rmsNorm A hε hχ θ hD hd _ fun h0 => one_ne_zero (congrFun h0 i₀), ?_⟩
      simp only [Fin.castSucc_lt_last, ite_true, Fin.val_last]
      ring
    | cast k ih =>
      obtain ⟨θ, v', n, hgood, hn⟩ := ih
      obtain ⟨t₀⟩ := ‹Nonempty T›
      have hv' : v' ≠ 0 := ne_zero_thr hgood.nonzero t₀
      obtain ⟨X, V, v, hg'⟩ := hgood.exists_setBlock_rmsNorm hε hχ hf hd (hdata k v' hv')
      refine ⟨_, v, _, hg', ?_⟩
      -- the sum over the blocks before `h_{k+1}` has one more term, `s k`
      have hsum : ∑ ℓ : Fin L, (if ℓ.castSucc < k.succ then s ℓ else 0)
          = s k + ∑ ℓ : Fin L, (if ℓ.castSucc < k.castSucc then s ℓ else 0) := by
        have e : ∀ ℓ : Fin L, (if ℓ.castSucc < k.succ then s ℓ else 0)
            = (if ℓ = k then s ℓ else 0) + (if ℓ.castSucc < k.castSucc then s ℓ else 0) := by
          intro ℓ
          rcases lt_trichotomy ℓ k with h | h | h
          · have h1 : ℓ.castSucc < k.succ := (Fin.castSucc_lt_castSucc_iff.2 h).trans
              (Fin.castSucc_lt_succ)
            simp only [h1, h.ne, Fin.castSucc_lt_castSucc_iff.2 h, ite_true, ite_false, zero_add]
          · subst h
            simp only [Fin.castSucc_lt_succ, lt_irrefl, ite_true, ite_false, add_zero]
          · have h1 : ¬ℓ.castSucc < k.succ := by
              rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
              have := Fin.lt_def.1 h
              omega
            have h2 : ¬ℓ.castSucc < k.castSucc := fun h0 =>
              absurd (Fin.castSucc_lt_castSucc_iff.1 h0) h.not_gt
            simp only [h1, h.ne', h2, ite_false, zero_add]
        rw [Finset.sum_congr rfl fun ℓ _ => e ℓ, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]
      rw [hsum, Fin.val_succ] at hn
      rw [Fin.val_castSucc, ← hn]
      ring
  obtain ⟨θ, v, n, hθ, hn⟩ := key 0
  have e : n = (L + 1) * g + ∑ ℓ, s ℓ := by
    rw [← hn]
    simp
  exact ⟨θ, v, e ▸ hθ⟩

/-- Helper: the map of every kind of block is real-analytic. -/
private theorem analyticOnNhd_f_thr (s : BlockSpec) :
    AnalyticOnNhd ℝ (s.f sees) Set.univ := by
  cases s with
  | attention H dh =>
    exact analyticOnNhd_f_attention (d := Unit) sees id (fun _ : Fin 1 => H) (fun _ => dh) 0
  | tanh hid =>
    exact analyticOnNhd_f_mlp (d := Unit) (χ := id) (hid := fun _ : Fin 1 => hid)
      analyticOnNhd_tanh 0
  | gelu hid =>
    exact analyticOnNhd_f_mlp (d := Unit) (χ := id) (hid := fun _ : Fin 1 => hid)
      analyticOnNhd_gelu 0
  | swiglu hid =>
    exact analyticOnNhd_f_gated (d := Unit) (χ := id) (hid := fun _ : Fin 1 => hid)
      analyticOnNhd_silu 0
  | geglu hid =>
    exact analyticOnNhd_f_gated (d := Unit) (χ := id) (hid := fun _ : Fin 1 => hid)
      analyticOnNhd_gelu 0

/-- Helper: an attention block is an attention block with the position kernel `1` and no bias. -/
private def isAttentionPosBlock_one_thr {A : Arch T d L} {k : Fin L} {H dh : Type} [Fintype H]
    [Fintype dh] [DecidableEq dh] (h : IsAttentionBlock A k sees H dh) :
    IsAttentionPosBlock A k sees H dh (fun _ _ => 1) (fun _ _ _ => 0) where
  er := h.er
  ew := h.ew
  f_eq := by
    intro M t p
    rw [h.f_eq]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, add_zero]

/-- Helper: every matrix commutes with `1`. -/
private theorem finrank_commutant_one_thr (p : Type) [Fintype p] [DecidableEq p] :
    Module.finrank ℝ (commutant (1 : Matrix p p ℝ)) = Fintype.card p ^ 2 := by
  have htop : commutant (1 : Matrix p p ℝ) = ⊤ :=
    eq_top_iff.2 fun Γ _ => by simp [mem_commutant]
  rw [htop, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

/-- Helper: the case distinction. -/
private theorem nonempty_blockDataRMS_thr [Nonempty T] (hε : 0 < ε) (A : Arch T d L) (k : Fin L)
    (s : BlockSpec) (er : A.r k ≃ s.r) (ew : A.w k ≃ s.w)
    (hf : ∀ M t p, A.f k M t p = s.f sees (M.submatrix id er.symm) t (ew p))
    (hs : s.Wide d) (hd : 2 ≤ Fintype.card d)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (h21 : sees t₂ t₁)
    (v' : d → ℝ) (hv' : v' ≠ 0) (O : Set (Matrix T d ℝ)) (hO : O ∈ 𝓝 (rowsEq T v')) :
    Nonempty (BlockDataRMS A k ε (Fintype.card d * (Fintype.card d - 1) / 2 + s.sym) O) := by
  classical
  cases s with
  | attention H dh =>
    have hdh : Nonempty dh := by
      by_contra h
      have h0 : Fintype.card dh = 0 := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 h)
      have h1 : Fintype.card d ≤ Fintype.card H * Fintype.card dh := hs.2
      rw [h0, mul_zero] at h1
      omega
    have h := nonempty_blockDataRMS_attentionPos hε sees hrefl H dh (fun _ _ => 1) (fun _ _ _ => 0)
      (isAttentionPosBlock_one_thr (A := A) ⟨er, ew, hf⟩) t₂ t₁ t₁ h12 h12 h21 h21 1 (by simp) rfl
      (Matrix.mul_one 1).symm (fun _ _ _ => one_ne_zero) hd hs.1 hs.2 v' hv' O hO
    rw [finrank_commutant_one_thr] at h
    have e : (BlockSpec.attention H dh).sym
        = Fintype.card H * (Fintype.card dh ^ 2 + Fintype.card dh ^ 2) := by
      show 2 * (Fintype.card H * Fintype.card dh ^ 2) = _
      ring
    rw [e]
    exact h
  | tanh hid => exact nonempty_blockDataRMS_tanh hε hid ⟨er, ew, hf⟩ hd hs v' hv' O hO
  | gelu hid => exact nonempty_blockDataRMS_gelu hε hid ⟨er, ew, hf⟩ hd hs v' hv' O hO
  | swiglu hid => exact nonempty_blockDataRMS_swiglu hε hid ⟨er, ew, hf⟩ hd hs v' hv' O hO
  | geglu hid => exact nonempty_blockDataRMS_geglu hε hid ⟨er, ew, hf⟩ hd hs v' hv' O hO

/-- **Theorem 5.2 under pre-RMSNorm with `ε > 0`, along the proof of the paper,** for any order and
any mixture of the kinds of block. -/
theorem ae_funDim_ofBlocks_rmsNorm_of_goodAt (hε : 0 < ε) (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (Params (Arch.ofBlocks (d := d) sees (rmsNorm ε) κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hrefl : ∀ t, sees t t) (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.ofBlocks sees (rmsNorm ε) κ) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (Params (Arch.ofBlocks (d := d) sees (rmsNorm ε) κ) dIn dOut) := by
  have : Nonempty T := ⟨t₁⟩
  have hf : ∀ ℓ, AnalyticOnNhd ℝ ((Arch.ofBlocks (d := d) sees (rmsNorm ε) κ).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_thr (κ ℓ)
  -- the lower bound, from one good parameter
  obtain ⟨θ₀, v, hgood⟩ := exists_goodAt_zero_rmsNorm (dIn := dIn) (dOut := dOut)
    (Arch.ofBlocks (d := d) sees (rmsNorm ε) κ) hε rfl hf hd hdOut (fun ℓ => (κ ℓ).sym)
    fun k v' hv' O hO => nonempty_blockDataRMS_thr hε _ k (κ k) (Equiv.refl _) (Equiv.refl _)
      (fun _ _ _ => rfl) (hκ k) hd hrefl t₁ t₂ h12 hs v' hv' O hO
  have h1 := ae_finrank_le_funDim_of_goodAt_rmsNorm (Arch.ofBlocks (d := d) sees (rmsNorm ε) κ) hε
    rfl hf hd hdIn θ₀ v _ hgood μ
  filter_upwards [h1, ae_funDim_add_le_ofBlocks_rmsNorm (by omega) hκ μ hdIn] with θ h1 h2
  exact le_antisymm h2 h1

end Skips
