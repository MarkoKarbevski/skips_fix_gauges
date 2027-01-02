import MoE.WordsTail

/-!
# One-hot inputs: networks with any later layers

In a language model every token of the input is a word, so the rows of `x` are one-hot. The first
layer is softmax attention; the later layers are any layers with one read matrix (`ReadForm`) that
are `Isolated` (with skips) or `Chained` (without skips). Mixtures of experts are such layers.

* `AttentionFirst`: what the theorems need of the first layer.
* `exists_ae_funDimWords_residual`: **with skips,** for a large enough vocabulary the functional
  dimension on one-hot inputs is `Params - dim 𝔤 - ∑ sym ℓ`, the value for real inputs.
* `exists_ae_funDimWords_skipless`: **without skips** it is `Params - d² - L dim 𝔤 - ∑ sym ℓ` for
  `L` layers. Without normalization this is the value for real inputs. Under pre-RMSNorm it is
  smaller by `d (d + 1)/2`.
* `…_softmax`: with a softmax at the end, `d` more parameters are redundant.
-/

namespace MoE

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

open private exists_output from LinearHybrid.MainWords

variable {T d dOut : Type} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dOut] {L : ℕ}

/-- **The first layer is softmax attention** with the heads `H` of width `d_h`, `|H| d_h = d`, a
position kernel `K` and a position bias `b`, in which every token attends to itself. Some token `t`
attends to two others `s₁, s₂`, or to one if `s₁ = s₂`, with the kernels `R` and `R²`. The number
`sym` counts the symmetries inside the heads. -/
structure AttentionFirst (s : LayerSpec T d) (φ : ReadForm s) (sym : ℕ) where
  sees : T → T → Prop
  [dec : DecidableRel sees]
  refl : ∀ t, sees t t
  H : Type
  dh : Type
  [fH : Fintype H]
  [fdh : Fintype dh]
  [ddh : DecidableEq dh]
  K : T → T → Matrix dh dh ℝ
  b : H → T → T → ℝ
  er : φ.r ≃ H × (dh ⊕ (dh ⊕ dh))
  ew : s.w ≃ H × dh
  f_eq : ∀ (M : Matrix T φ.r ℝ) (t : T) (p : s.w), φ.g M t p
    = ∑ s, Skips.attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card dh))⁻¹
          * (∑ j, ∑ j', M t' (er.symm ((ew p).1, Sum.inl j)) * K t' s' j j'
              * M s' (er.symm ((ew p).1, Sum.inr (Sum.inl j'))))
          + b (ew p).1 t' s') t s
        * M s (er.symm ((ew p).1, Sum.inr (Sum.inr (ew p).2)))
  width : Fintype.card H * Fintype.card dh = Fintype.card d
  t : T
  s₁ : T
  s₂ : T
  ne₁ : s₁ ≠ t
  ne₂ : s₂ ≠ t
  sees₁ : sees t s₁
  sees₂ : sees t s₂
  R : Matrix dh dh ℝ
  unit : IsUnit R.det
  kernel₁ : K t s₁ = R
  kernel₂ : K t s₂ = R * R
  kernel_ne : ∀ t' s', t' ≠ s' → K t' s' ≠ 0
  sym_eq : sym = Fintype.card H * (Module.finrank ℝ (Skips.commutant R) + Fintype.card dh ^ 2)

attribute [instance] AttentionFirst.dec AttentionFirst.fH AttentionFirst.fdh AttentionFirst.ddh

/-! ### Weights that attain the value, for one readout -/

section Exists

variable {κ : Fin (L + 1) → LayerSpec T d} {φ : ∀ ℓ, ReadForm (κ ℓ)} {ν : Normalization}

omit [Fintype T] [DecidableEq d] in
theorem norm_cases (hν : ν.Pos) : (ν.map : Matrix T d ℝ → Matrix T d ℝ) = id
    ∨ ∃ ε : ℝ, 0 < ε ∧ (ν.map : Matrix T d ℝ → Matrix T d ℝ) = Skips.rmsNorm ε := by
  cases ν with
  | none => exact Or.inl rfl
  | rms ε => exact Or.inr ⟨ε, hν, rfl⟩

private theorem exists_words_residual [DecidableEq T] (hν : ν.Pos) (hd : 2 ≤ Fintype.card d)
    (sym : Fin (L + 1) → ℕ) (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ))
    (hiso : ∀ ℓ, Isolated (κ ℓ) (sym ℓ)) (a : AttentionFirst (κ 0) (φ 0) (sym 0))
    (hOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∃ θ : NetParams d V dOut (LayerWts κ), Module.finrank ℝ (NetParams d V dOut (LayerWts κ))
        ≤ funDimWords (netFam true κ (constNorm (L + 1) ν)) θ
          + (ν.dim (Fintype.card d) + ∑ ℓ, sym ℓ) := by
  have : Nonempty T := ⟨a.t⟩
  obtain ⟨θ', hgood⟩ := exists_tailGood_residual (dOut := dOut) (κ := fun ℓ : Fin L => κ ℓ.succ)
    (φ := fun ℓ => φ ℓ.succ) hν (fun ℓ => sym ℓ.succ) (fun ℓ => hsym ℓ.succ)
      (fun ℓ => hiso ℓ.succ) hOut (dIn := Fin 0)
  obtain ⟨m₀, h⟩ := Skips.exists_weights_oneHot_residual (arch κ φ ν) (norm_cases hν)
    (fun ℓ => (φ ℓ).analytic) hd a.sees a.refl a.width (K := a.K) (b := a.b) ⟨a.er, a.ew, a.f_eq⟩
      a.ne₁ a.ne₂ a.sees₁ a.sees₂ a.unit a.kernel₁ a.kernel₂ a.kernel_ne θ' hgood
  refine ⟨m₀, fun V _ _ hV => ?_⟩
  obtain ⟨θ, hθ⟩ := h V hV
  refine ⟨(toParams κ φ ν V dOut).symm θ, ?_⟩
  have e := funDimOneHot_toParams (φ := φ) (ν := ν) true ((toParams κ φ ν V dOut).symm θ)
  rw [LinearEquiv.apply_symm_apply] at e
  rw [← e, (toParams κ φ ν V dOut).finrank_eq, Fin.sum_univ_succ, a.sym_eq]
  refine hθ.trans (le_of_eq ?_)
  show _ + _ = Skips.funDimOneHot (arch κ φ ν) 1 θ + _
  ring

private theorem exists_words_skipless [DecidableEq T] (hν : ν.Pos) (hd : 2 ≤ Fintype.card d)
    (sym : Fin (L + 1) → ℕ) (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ))
    (hch : ∀ ℓ, Chained (κ ℓ) (sym ℓ)) (a : AttentionFirst (κ 0) (φ 0) (sym 0))
    (hOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∃ θ : NetParams d V dOut (LayerWts κ), Module.finrank ℝ (NetParams d V dOut (LayerWts κ))
        ≤ funDimWords (netFam false κ (constNorm (L + 1) ν)) θ
          + (Fintype.card d ^ 2 + (L + 1) * ν.dim (Fintype.card d) + ∑ ℓ, sym ℓ) := by
  have : Nonempty T := ⟨a.t⟩
  obtain ⟨θ', hgood⟩ := exists_tailGood_skipless (dOut := dOut) (κ := fun ℓ : Fin L => κ ℓ.succ)
    (φ := fun ℓ => φ ℓ.succ) hν (fun ℓ => sym ℓ.succ) (fun ℓ => hsym ℓ.succ)
      (fun ℓ => hch ℓ.succ) hOut (dIn := Fin 0)
  obtain ⟨m₀, h⟩ := Skips.exists_weights_oneHot_skipless (arch κ φ ν) (norm_cases hν)
    (fun ℓ => (φ ℓ).analytic) hd a.sees a.refl a.width (K := a.K) (b := a.b) ⟨a.er, a.ew, a.f_eq⟩
      a.ne₁ a.ne₂ a.sees₁ a.sees₂ a.unit a.kernel₁ a.kernel₂ a.kernel_ne θ' hgood
  refine ⟨m₀, fun V _ _ hV => ?_⟩
  obtain ⟨θ, hθ⟩ := h V hV
  refine ⟨(toParams κ φ ν V dOut).symm θ, ?_⟩
  have e := funDimOneHot_toParams (φ := φ) (ν := ν) false ((toParams κ φ ν V dOut).symm θ)
  rw [LinearEquiv.apply_symm_apply] at e
  rw [← e, (toParams κ φ ν V dOut).finrank_eq, Fin.sum_univ_succ, a.sym_eq]
  refine hθ.trans (le_of_eq ?_)
  show _ + _ = Skips.funDimOneHot (arch κ φ ν) 0 θ + _
  ring

end Exists

/-! ### From one choice of weights to almost all, and one bound for all readouts -/

section All

variable {κ : Fin L → LayerSpec T d} {χ : HiddenNorm L}

/-- What the readout reads: the network with the readout `1`. -/
noncomputable def netRead {dIn : Type} [Fintype dIn] (b : Bool) (κ : Fin L → LayerSpec T d)
    (χ : HiddenNorm L) (p : Matrix dIn d ℝ × LayerWts κ) (x : Matrix T dIn ℝ) : Matrix T d ℝ :=
  netFam b κ χ ((p.1, p.2, 1) : NetParams d dIn d (LayerWts κ)) x

omit [Fintype T] [Fintype dOut] in
theorem netFam_eq_readoutFam {dIn : Type} [Fintype dIn] (b : Bool) :
    (netFam b κ χ : NetParams d dIn dOut (LayerWts κ) → _) = readoutFam (netRead b κ χ) := by
  funext θ x
  show _ * θ.2.2 = _ * (1 : Matrix d d ℝ) * θ.2.2
  rw [Matrix.mul_one]

theorem analyticOnNhd_netRead {dIn : Type} [Fintype dIn]
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hχ : χ.Pos) (b : Bool) (x : Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ (fun p => netRead b κ χ p x) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun p : Matrix dIn d ℝ × LayerWts κ =>
      ((p.1, p.2, 1) : NetParams d dIn d (LayerWts κ))) Set.univ :=
    analyticOnNhd_fst.prod (analyticOnNhd_snd.prod analyticOnNhd_const)
  exact (analyticOnNhd_netFam hκ hχ x).comp h1 (Set.mapsTo_univ _ _)

omit [DecidableEq d] in
/-- The value at almost all weights, from the upper bound and one choice of weights. -/
private theorem ae_words_eq {V : Type} [Fintype V] [DecidableEq V] [DecidableEq T]
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hχ : χ.Pos) (b : Bool) {c : ℕ} (μ : Measure (NetParams d V dOut (LayerWts κ)))
    [μ.IsAddHaarMeasure]
    (hle : ∀ᵐ θ ∂μ, funDimWords (netFam b κ χ) θ + c
      ≤ Module.finrank ℝ (NetParams d V dOut (LayerWts κ)))
    (h : ∃ θ : NetParams d V dOut (LayerWts κ), Module.finrank ℝ (NetParams d V dOut (LayerWts κ))
      ≤ funDimWords (netFam b κ χ) θ + c) :
    ∀ᵐ θ ∂μ, funDimWords (netFam b κ χ) θ + c
      = Module.finrank ℝ (NetParams d V dOut (LayerWts κ)) := by
  obtain ⟨θ₀, h₀⟩ := h
  filter_upwards [hle, ae_funDimWords_ge μ (netFam b κ χ)
    (fun x => analyticOnNhd_netFam hκ hχ x) θ₀] with θ h1 h2
  omega

/-- **One bound on the vocabulary for all readouts, and for a softmax at the end.** -/
private theorem exists_bound [DecidableEq T]
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hχ : χ.Pos) (b : Bool) {c : ℕ}
    (hle : ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card d ≤ Fintype.card V →
      ∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
        ∀ (μ : Measure (NetParams d V dOut (LayerWts κ))) [μ.IsAddHaarMeasure],
          ∀ᵐ θ ∂μ, funDimWords (netFam b κ χ) θ + c
            ≤ Module.finrank ℝ (NetParams d V dOut (LayerWts κ)))
    (h : ∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
      ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∃ θ : NetParams d V dOut (LayerWts κ),
          Module.finrank ℝ (NetParams d V dOut (LayerWts κ))
            ≤ funDimWords (netFam b κ χ) θ + c) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      (∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
        ∀ (μ : Measure (NetParams d V dOut (LayerWts κ))) [μ.IsAddHaarMeasure],
          ∀ᵐ θ ∂μ, funDimWords (netFam b κ χ) θ + c
            = Module.finrank ℝ (NetParams d V dOut (LayerWts κ))) ∧
      ∀ (dOut : Type) [Fintype dOut], Fintype.card d < Fintype.card dOut →
        ∀ (μ : Measure (NetParams d V dOut (LayerWts κ))) [μ.IsAddHaarMeasure],
          ∀ᵐ θ ∂μ, funDimWords (fun θ x => Skips.softmaxRows (netFam b κ χ θ x)) θ
              + (Fintype.card d + c)
            = Module.finrank ℝ (NetParams d V dOut (LayerWts κ)) := by
  have hd : Fintype.card d ≤ Fintype.card (Option d) := by
    rw [Fintype.card_option]
    exact Nat.le_succ _
  obtain ⟨n₁, hn₁⟩ := h d le_rfl
  obtain ⟨n₂, hn₂⟩ := h (Option d) hd
  refine ⟨max (Fintype.card d) (max n₁ n₂), fun V _ _ hV => ?_⟩
  have hV0 : Fintype.card d ≤ Fintype.card V := (le_max_left _ _).trans hV
  have hV1 : n₁ ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_right _ _)).trans hV
  have hV2 : n₂ ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_right _ _)).trans hV
  have h1 : ∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
      ∀ (μ : Measure (NetParams d V dOut (LayerWts κ))) [μ.IsAddHaarMeasure],
        ∀ᵐ θ ∂μ, funDimWords (readoutFam (netRead b κ χ)) θ + c
          = Module.finrank ℝ (NetParams d V dOut (LayerWts κ)) := by
    intro dOut _ hOut μ _
    refine ae_funDimWords_readout (netRead b κ χ) (fun x => analyticOnNhd_netRead hκ hχ b x)
      (fun μ _ => ?_) (fun μ _ => ?_) hOut μ
    · rw [← netFam_eq_readoutFam]
      exact ae_words_eq hκ hχ b μ (hle V hV0 d le_rfl μ) (hn₁ V hV1)
    · rw [← netFam_eq_readoutFam]
      exact ae_words_eq hκ hχ b μ (hle V hV0 (Option d) hd μ) (hn₂ V hV2)
  refine ⟨fun dOut _ hOut μ _ => ?_, fun dOut _ hOut μ _ => ?_⟩
  · rw [netFam_eq_readoutFam]
    exact h1 dOut hOut μ
  · classical
    obtain ⟨o, ho⟩ := exists_output hOut
    have h2 := ae_funDimWords_softmaxFam (netRead b κ χ) o μ fun μ' _ => h1 _ ho μ'
    rw [netFam_eq_readoutFam]
    exact h2

end All

/-! ### The theorems -/

variable {κ : Fin (L + 1) → LayerSpec T d} {ν : Normalization}

/-- **One-hot inputs, with skips** (see the header). The bound on the vocabulary is the same for all
readouts and with a softmax at the end. -/
theorem exists_ae_funDimWords_residual [DecidableEq T] (φ : ∀ ℓ, ReadForm (κ ℓ)) (hν : ν.Pos)
    (hd : 2 ≤ Fintype.card d) (sym : Fin (L + 1) → ℕ)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (hiso : ∀ ℓ, Isolated (κ ℓ) (sym ℓ))
    (a : AttentionFirst (κ 0) (φ 0) (sym 0)) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      (∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
        ∀ (μ : Measure (NetParams d V dOut (LayerWts κ))) [μ.IsAddHaarMeasure],
          ∀ᵐ θ ∂μ, funDimWords (residualFam κ (constNorm (L + 1) ν)) θ
              + (ν.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
            = Module.finrank ℝ (NetParams d V dOut (LayerWts κ))) ∧
      ∀ (dOut : Type) [Fintype dOut], Fintype.card d < Fintype.card dOut →
        ∀ (μ : Measure (NetParams d V dOut (LayerWts κ))) [μ.IsAddHaarMeasure],
          ∀ᵐ θ ∂μ, funDimWords (fun θ x =>
              Skips.softmaxRows (residualFam κ (constNorm (L + 1) ν) θ x)) θ
              + (Fintype.card d + (ν.dim (Fintype.card d) + ∑ ℓ, sym ℓ))
            = Module.finrank ℝ (NetParams d V dOut (LayerWts κ)) := by
  have : Nonempty T := ⟨a.t⟩
  have h := exists_bound (χ := constNorm (L + 1) ν) (fun ℓ => (hsym ℓ).analytic)
    (constNorm_pos hν) true (c := ν.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
    (fun V _ _ hV dOut _ hOut μ _ => ?_)
    fun dOut _ hOut => exists_words_residual hν hd sym hsym hiso a hOut
  · simpa only [netFam_true] using h
  · rw [netFam_true]
    filter_upwards [ae_funDimOf_residualFam_of_isolated κ sym (constNorm (L + 1) ν)
      (constNorm_pos hν) hV hOut hsym hiso μ] with θ h1
    rw [constNorm_dim] at h1
    have h2 := funDimWords_le_funDimOf (residualFam κ (constNorm (L + 1) ν)) θ
    omega

/-- **One-hot inputs, without skips** (see the header). -/
theorem exists_ae_funDimWords_skipless [DecidableEq T] (φ : ∀ ℓ, ReadForm (κ ℓ)) (hν : ν.Pos)
    (hd : 2 ≤ Fintype.card d) (sym : Fin (L + 1) → ℕ)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (hch : ∀ ℓ, Chained (κ ℓ) (sym ℓ))
    (a : AttentionFirst (κ 0) (φ 0) (sym 0)) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      (∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
        ∀ (μ : Measure (NetParams d V dOut (LayerWts κ))) [μ.IsAddHaarMeasure],
          ∀ᵐ θ ∂μ, funDimWords (skiplessFam κ (constNorm (L + 1) ν)) θ
              + (Fintype.card d ^ 2 + (L + 1) * ν.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
            = Module.finrank ℝ (NetParams d V dOut (LayerWts κ))) ∧
      ∀ (dOut : Type) [Fintype dOut], Fintype.card d < Fintype.card dOut →
        ∀ (μ : Measure (NetParams d V dOut (LayerWts κ))) [μ.IsAddHaarMeasure],
          ∀ᵐ θ ∂μ, funDimWords (fun θ x =>
              Skips.softmaxRows (skiplessFam κ (constNorm (L + 1) ν) θ x)) θ
              + (Fintype.card d
                + (Fintype.card d ^ 2 + (L + 1) * ν.dim (Fintype.card d) + ∑ ℓ, sym ℓ))
            = Module.finrank ℝ (NetParams d V dOut (LayerWts κ)) := by
  have : Nonempty T := ⟨a.t⟩
  have h := exists_bound (χ := constNorm (L + 1) ν) (fun ℓ => (hsym ℓ).analytic)
    (constNorm_pos hν) false
    (c := Fintype.card d ^ 2 + (L + 1) * ν.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
    (fun V _ _ hV dOut _ hOut μ _ => ?_)
    fun dOut _ hOut => exists_words_skipless hν hd sym hsym hch a hOut
  · simpa only [netFam_false] using h
  · rw [netFam_false]
    have h1 := ae_funDimWords_skiplessFam_le (dOut := dOut) κ sym (constNorm (L + 1) ν)
      (constNorm_pos hν) hV hsym hch μ
    rw [constNorm_dim] at h1
    exact h1

end MoE
