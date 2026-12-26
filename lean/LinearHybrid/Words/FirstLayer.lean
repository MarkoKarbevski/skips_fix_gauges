import LinearHybrid.Layers.GoodWeights
import LinearHybrid.Words.Memories
import LinearHybrid.Words.WordStep

/-!
# Layers with output gates can read words

Paper, proof of Theorem 10: the conditions on the weights of the first layer hold for almost all
weights. Here they are shown at some weights that have in addition any given generic property.

* `exists_wordWeights`: weights with the properties `WordWeights`.
* `gated_readsWords`, `gatedNorm_readsWords`: the two kinds of layers, `f_t = g_t ⊙ p_t` and
  `f_t = γ ⊙ N(g_t ⊙ o_t)`, have the property `ReadsWords`.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d]

/-! ### Generic matrices -/

omit [Fintype d] in
/-- Two rows with a minor that is not zero are linearly independent. -/
private theorem linearIndependent_of_minor {x y : d → ℝ} {p q : d}
    (h : x p * y q - x q * y p ≠ 0) : LinearIndependent ℝ ![x, y] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hp : s * x p + t * y p = 0 := congrFun hst p
  have hq : s * x q + t * y q = 0 := congrFun hst q
  have h1 : s * (x p * y q - x q * y p) = 0 := by linear_combination y q * hp - y p * hq
  have h2 : t * (x p * y q - x q * y p) = 0 := by linear_combination x p * hq - x q * hp
  exact ⟨(mul_eq_zero.1 h1).resolve_right h, (mul_eq_zero.1 h2).resolve_right h⟩

/-- **No two rows of a generic matrix are parallel,** if they have at least two entries. -/
private theorem generically_apart (hd : 2 ≤ Fintype.card d) :
    Generically fun Ω : Matrix J d ℝ => ∀ j k, j ≠ k → LinearIndependent ℝ ![Ω j, Ω k] := by
  classical
  obtain ⟨p, q, hpq⟩ := Fintype.one_lt_card_iff.1 hd
  refine Generically.all fun j => Generically.all fun k => ?_
  by_cases hjk : j = k
  · exact Generically.of_forall fun _ h => absurd hjk h
  refine ⟨fun Ω => Ω j p * Ω k q - Ω j q * Ω k p, fun Ω _ => ?_, ⟨Matrix.of fun l i =>
    if l = j then (if i = p then 1 else 0) else (if i = q then 1 else 0), ?_⟩,
      fun Ω hΩ _ => linearIndependent_of_minor hΩ⟩
  · have h1 : ∀ l i, AnalyticAt ℝ (fun Ω : Matrix J d ℝ => Ω l i) Ω := fun l i =>
      analyticAt_entry analyticAt_id l i
    exact ((h1 j p).fun_mul (h1 k q)).fun_sub ((h1 j q).fun_mul (h1 k p))
  · simp [Ne.symm hjk, hpq, Ne.symm hpq]

/-- **The rows of a generic matrix span the space,** if there are enough of them. -/
private theorem generically_rows_span (hJ : Fintype.card d ≤ Fintype.card J) :
    Generically fun Ω : Matrix J d ℝ => ∀ x : d → ℝ, (∀ k, Ω k ⬝ᵥ x = 0) → x = 0 := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hJ
  refine (generically_injective (P := Matrix J d ℝ) (fun Ω => Ω.mulVecLin) (fun x Ω _ => ?_)
    (p₀ := Matrix.of fun j i => if f i = j then 1 else 0) fun x x' hx => ?_).mono
      fun Ω hΩ x hx => ?_
  · refine analyticAt_pi_iff.2 fun j => ?_
    show AnalyticAt ℝ (fun Ω : Matrix J d ℝ => ∑ i, Ω j i * x i) Ω
    exact Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_entry analyticAt_id j i).fun_mul
      analyticAt_const
  · have h1 : ∀ x : d → ℝ, ∀ i, ((Matrix.of fun j i => if f i = j then (1 : ℝ) else 0 :
        Matrix J d ℝ) *ᵥ x) (f i) = x i := by
      intro x i
      simp [Matrix.mulVec, dotProduct, f.injective.eq_iff]
    exact funext fun i => (h1 x i).symm.trans ((congrFun hx (f i)).trans (h1 x' i))
  · exact (injective_iff_map_eq_zero (Ω.mulVecLin)).1 hΩ x (funext hx)

/-- **The columns of the gates span the space of the rows** at generic weights, if they do so at
some weights. -/
private theorem generically_cols_span {G : Gate J} (hG : AnalyticOnNhd ℝ G.up Set.univ)
    (h : G.Spans d) : Generically fun φ : G.Wt d => ∀ x : d → ℝ, x ᵥ* G.col φ = 0 → x = 0 := by
  obtain ⟨φ₀, hφ₀⟩ := h
  refine (generically_injective (P := G.Wt d) (fun φ => (G.col φ).vecMulLinear) (fun x φ hφ => ?_)
    (p₀ := φ₀) ((injective_iff_map_eq_zero _).2 hφ₀)).mono fun φ hφ =>
      (injective_iff_map_eq_zero _).1 hφ
  refine analyticAt_pi_iff.2 fun j => ?_
  show AnalyticAt ℝ (fun φ => ∑ i, x i * G.col φ i j) φ
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.fun_mul
    (analyticAt_entry (Gate.analyticOnNhd_col hG φ hφ) i j)

/-! ### Numbers that depend on another token -/

variable {K : Core T J} {G : Gate J} {a : Act} {χ : Normalization}

/-- The state `h` with `0` in the place of all rows but that of the token `t`. -/
private def keepRow [DecidableEq T] (t : T) (h : Matrix T d ℝ) : Matrix T d ℝ :=
  Matrix.of fun s => if s = t then h s else 0

omit [Fintype T] in
/-- A normalization acts on every row by itself, and takes `0` to `0`. -/
private theorem map_keepRow [DecidableEq T] (χ : Normalization) (t : T) (h : Matrix T d ℝ) :
    χ.map (keepRow t h) = keepRow t (χ.map h) := by
  cases χ with
  | none => rfl
  | rms ε =>
    funext s
    show Skips.rmsRow ε (if s = t then h s else 0) = if s = t then Skips.rmsRow ε (h s) else 0
    split_ifs
    · rfl
    · exact smul_zero _

/-- **Some number of the core depends on the row of another token,** also as a function of the
hidden state `h`, for the input `χ(h)`. -/
private theorem exists_sees [DecidableEq T] (hχ : χ.Pos) (hK : K.Analytic) (hvar : K.Varies d)
    (j : J) : ∃ t s : T, s ≠ t ∧ ∃ (θ : K.Wt d) (h : Matrix T d ℝ) (x : d → ℝ),
      fderiv ℝ (fun h : Matrix T d ℝ => K.val θ (χ.map h) t j) h (rowAt s x) ≠ 0 := by
  obtain ⟨θ, t, v, v', hv, h0, h1⟩ := hvar j
  by_contra hcon
  push Not at hcon
  have hf : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => K.val θ (χ.map h) t j) Set.univ := fun h _ =>
    analyticAt_entry ((hK.val_right θ _ (Set.mem_univ _)).comp_of_eq
      (Normalization.analyticOnNhd_map hχ h (Set.mem_univ _)) rfl) t j
  -- the number does not change when the other rows change
  have h2 : ∀ h : Matrix T d ℝ, K.val θ (χ.map h) t j = K.val θ (χ.map (keepRow t h)) t j := by
    intro h
    have h3 : ∀ r : ℝ, HasDerivAt (fun r : ℝ =>
        K.val θ (χ.map (keepRow t h + r • (h - keepRow t h))) t j) 0 r := by
      intro r
      have h4 : HasDerivAt (fun r : ℝ => keepRow t h + r • (h - keepRow t h))
          (h - keepRow t h) r := by
        have h5 := ((hasDerivAt_id r).smul_const (h - keepRow t h)).const_add (keepRow t h)
        rwa [one_smul] at h5
      refine ((hf _ (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt r
        h4).congr_deriv ?_
      have h5 : h - keepRow t h = ∑ s, rowAt s ((h - keepRow t h) s) := by
        funext s i
        rw [Matrix.sum_apply, Finset.sum_eq_single s]
        · simp [rowAt]
        · intro s' _ hs'
          simp [rowAt, Ne.symm hs']
        · exact fun hs => absurd (Finset.mem_univ s) hs
      rw [h5, map_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hs : s = t
      · have h6 : (rowAt s ((h - keepRow t h) s) : Matrix T d ℝ) = 0 := by
          funext s' i
          show (if s' = s then (h s - if s = t then h s else 0) else 0) i = 0
          rw [ite_eq_left hs, sub_self]
          split_ifs <;> rfl
        rw [h6, map_zero]
      · exact hcon t s hs θ _ _
    have h6 := is_const_of_deriv_eq_zero (fun r => (h3 r).differentiableAt)
      (fun r => (h3 r).deriv) 1 0
    simpa only [one_smul, zero_smul, add_zero, add_sub_cancel] using h6
  -- so it depends only on the row of the token, for all inputs
  have h3 : ∀ v : Matrix T d ℝ, K.val θ v t j - K.val θ (keepRow t v) t j = 0 := by
    refine eq_zero_of_comp_map hχ (f := fun v : Matrix T d ℝ =>
      K.val θ v t j - K.val θ (keepRow t v) t j) (fun v _ => ?_) fun u => ?_
    · have h4 : AnalyticAt ℝ (fun v : Matrix T d ℝ => keepRow t v) v :=
        analyticAt_matrix fun s i => by
          show AnalyticAt ℝ (fun v : Matrix T d ℝ => (if s = t then v s else 0) i) v
          split_ifs
          · exact analyticAt_entry analyticAt_id s i
          · exact analyticAt_const
      exact (analyticAt_entry (hK.val_right θ v (Set.mem_univ _)) t j).fun_sub
        (analyticAt_entry ((hK.val_right θ _ (Set.mem_univ _)).comp_of_eq h4 rfl) t j)
    · show K.val θ (χ.map u) t j - K.val θ (keepRow t (χ.map u)) t j = 0
      rw [← map_keepRow]
      exact sub_eq_zero.2 (h2 u)
  have h4 : keepRow t v = keepRow t v' := by
    funext s
    show (if s = t then v s else 0) = if s = t then v' s else 0
    split_ifs with hs
    · rw [hs, hv]
    · rfl
  refine h1 ?_
  rw [sub_eq_zero.1 (h3 v'), ← h4, ← sub_eq_zero.1 (h3 v), h0]

/-- **At generic weights some number of the core depends on the row of another token** along every
row of the matrix `Ω`. -/
private theorem generically_sees [DecidableEq T] [Nonempty J] (hχ : χ.Pos) (hK : K.Analytic)
    (hvar : K.Varies d) : ∃ (t s : T) (j : J), s ≠ t ∧
      Generically fun x : K.Wt d × Matrix J d ℝ => ∀ k, ∃ h : Matrix T d ℝ,
        fderiv ℝ (fun h : Matrix T d ℝ => K.val x.1 (χ.map h) t j) h (rowAt s (x.2 k)) ≠ 0 := by
  obtain ⟨j⟩ := id ‹Nonempty J›
  obtain ⟨t, s, hst, θ₀, h₀, x₀, h1⟩ := exists_sees hχ hK hvar j
  refine ⟨t, s, j, hst, Generically.all fun k => ?_⟩
  -- a derivative in the state and in the weights together
  have hF : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × K.Wt d => K.val p.2 (χ.map p.1) t j)
      Set.univ := fun p _ =>
    analyticAt_entry ((hK.val (p.2, χ.map p.1) (Set.mem_univ _)).comp_of_eq
      (f := fun p : Matrix T d ℝ × K.Wt d => (p.2, χ.map p.1))
      (analyticAt_snd.prod ((Normalization.analyticOnNhd_map hχ p.1 (Set.mem_univ _)).comp_of_eq
        analyticAt_fst rfl)) rfl) t j
  have h2 : ∀ x : K.Wt d × Matrix J d ℝ,
      fderiv ℝ (fun h : Matrix T d ℝ => K.val x.1 (χ.map h) t j) h₀ (rowAt s (x.2 k))
        = fderiv ℝ (fun p : Matrix T d ℝ × K.Wt d => K.val p.2 (χ.map p.1) t j) (h₀, x.1)
          (rowAt s (x.2 k), 0) := fun x =>
    DFunLike.congr_fun ((hF (h₀, x.1) (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp
      (f := fun h : Matrix T d ℝ => (h, x.1)) h₀
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) h₀ x.1)).fderiv (rowAt s (x.2 k))
  refine ⟨fun x => fderiv ℝ (fun h : Matrix T d ℝ => K.val x.1 (χ.map h) t j) h₀
    (rowAt s (x.2 k)), fun x _ => ?_, ⟨(θ₀, Matrix.of fun _ => x₀), h1⟩, fun x hx => ⟨h₀, hx⟩⟩
  rw [funext h2]
  refine analyticAt_fderiv_apply (b := fun x : K.Wt d × Matrix J d ℝ => (h₀, x.1))
    (c := fun x : K.Wt d × Matrix J d ℝ => (rowAt s (x.2 k), 0)) (hF _ (Set.mem_univ _))
      (analyticAt_const.prod analyticAt_fst) (AnalyticAt.prod ?_ analyticAt_const)
  refine analyticAt_matrix fun s' i => ?_
  show AnalyticAt ℝ (fun x : K.Wt d × Matrix J d ℝ => (if s' = s then x.2 k else 0) i) x
  split_ifs
  · exact analyticAt_entry analyticAt_snd k i
  · exact analyticAt_const

/-! ### The constant `c` -/

omit [Fintype J] in
/-- **Where the columns of the gates span the space of the rows, the constant `c` vanishes.** Paper,
proof of Theorem 10, "The constant `c`": it is seen at `h = 0`, where the arguments of the gates
move by `c` times these columns. -/
private theorem eq_zero_of_cols_span [Nonempty T] (hχ : χ.Pos) {φ φ' : G.Wt d}
    (hφ : ∀ x : d → ℝ, x ᵥ* G.col φ = 0 → x = 0) {c : d → ℝ} {Z : Matrix d d ℝ}
    (h : ∀ h : Matrix T d ℝ, argMove G χ φ φ' h ((Matrix.of fun _ => c) + h * Z) = 0) : c = 0 := by
  obtain ⟨t₀⟩ := id ‹Nonempty T›
  have h1 : χ.map (0 : Matrix T d ℝ) = 0 := by
    cases χ with
    | none => rfl
    | rms ε =>
      funext t
      show Skips.rmsRow ε (0 : d → ℝ) = 0
      exact smul_zero _
  have h2 := h 0
  rw [Matrix.zero_mul, add_zero, argMove, h1, Matrix.zero_mul, add_zero] at h2
  have h3 : fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) 0 (Matrix.of fun _ => c) = 0 :=
    funext fun t => hφ _ (congrFun h2 t)
  exact congrFun (injective_fderiv_map hχ (0 : Matrix T d ℝ) (h3.trans (map_zero _).symm)) t₀

/-! ### All conditions together -/

/-- **Weights for the proof exist** together with any generic property of the weights. The core is
analytic and every channel depends on another token; the gates have rates that tell them apart;
there are at least as many channels as the hidden states have entries, and these have at least two;
and either the columns of the gates can span the space of the rows, or the numbers of the core
determine the constant `c`. -/
theorem exists_wordWeights [DecidableEq T] [Nonempty T] (hχ : χ.Pos) (hK : K.Analytic)
    (hvar : K.Varies d) (hG : AnalyticOnNhd ℝ G.up Set.univ) {s₂ : ℕ} (hGr : G.Rigid d s₂)
    (hcen : G.Spans d ∨ K.Centered d) (hd : 2 ≤ Fintype.card d)
    (hJ : Fintype.card d ≤ Fintype.card J) {Q : (K.Wt d × G.Wt d) × Matrix J d ℝ → Prop}
    (hQ : Generically Q) : ∃ (θ : K.Wt d) (φ : G.Wt d) (Ω : Matrix J d ℝ) (y : d → ℝ),
      Q ((θ, φ), Ω) ∧ WordWeights K G χ θ φ Ω y := by
  have hJ0 : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨φ₀, -, y, hy, hyi⟩ := hGr
  -- the coordinates of a point of the space of all weights
  let l₁ : (K.Wt d × G.Wt d) × Matrix J d ℝ →L[ℝ] K.Wt d :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let l₂ : (K.Wt d × G.Wt d) × Matrix J d ℝ →L[ℝ] G.Wt d :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let l₃ : (K.Wt d × G.Wt d) × Matrix J d ℝ →L[ℝ] Matrix J d ℝ := ContinuousLinearMap.snd ℝ _ _
  have hl₁ : Function.Surjective l₁ := fun θ => ⟨((θ, 0), 0), rfl⟩
  have hl₂ : Function.Surjective l₂ := fun φ => ⟨((0, φ), 0), rfl⟩
  have hl₃ : Function.Surjective l₃ := fun Ω => ⟨((0, 0), Ω), rfl⟩
  have hl₄ : Function.Surjective (l₁.prod l₃) := fun x => ⟨((x.1, 0), x.2), rfl⟩
  -- the generic conditions
  obtain ⟨t, s, j, hst, h1⟩ := generically_sees (d := d) hχ hK hvar
  have h2 := (generically_varies hK hvar).comp_linearMap l₁ hl₁
  have h3 := h1.comp_linearMap (l₁.prod l₃) hl₄
  have h4 := ((generically_apart (J := J) hd).and (generically_rows_span hJ)).comp_linearMap l₃ hl₃
  have h5 : Generically fun x : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
      ∀ (c : d → ℝ) (Z : Matrix d d ℝ) (θ' : K.Wt d) (φ' : G.Wt d) (ϑ : J → ℝ),
        (∀ h : Matrix T d ℝ, argMove G χ x.1.2 φ' h ((Matrix.of fun _ => c) + h * Z) = 0) →
        (∀ (h : Matrix T d ℝ) (t : T) (j : J),
          coreMove K χ x.1.1 θ' h ((Matrix.of fun _ => c) + h * Z) t j
            = ϑ j * K.val x.1.1 (χ.map h) t j) → c = 0 := by
    rcases hcen with hcen | hcen
    · exact ((generically_cols_span hG hcen).comp_linearMap l₂ hl₂).mono
        fun x hx c Z θ' φ' ϑ h _ => eq_zero_of_cols_span hχ hx h
    · exact ((hcen χ hχ).comp_linearMap l₁ hl₁).mono
        fun x hx c Z θ' φ' ϑ _ h => hx c Z θ' ϑ h
  -- one point has all of them, and rates that tell the gates apart
  obtain ⟨⟨⟨θ, φ⟩, Ω⟩, ⟨hQ', h2', h3', h4', h5'⟩, hpos, hind⟩ := exists_rates_and
    (P := (K.Wt d × G.Wt d) × Matrix J d ℝ) (c := fun x j => (y ᵥ* G.col x.1.2) j)
      (fun j x _ => by
        show AnalyticAt ℝ (fun x : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
          ∑ i, y i * G.col x.1.2 i j) x
        exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.fun_mul (analyticAt_entry
          ((Gate.analyticOnNhd_col hG x.1.2 (Set.mem_univ _)).comp_of_eq
            (f := fun x : (K.Wt d × G.Wt d) × Matrix J d ℝ => x.1.2)
              (analyticAt_snd.comp analyticAt_fst) rfl) i j))
        (p₀ := ((0, φ₀), 0)) hy hyi (hQ.and (h2.and (h3.and (h4.and h5))))
  exact ⟨θ, φ, Ω, y, hQ', hpos, hind, h2', ⟨t, s, j, hst, h3'⟩, h4'.1, h4'.2, h5'⟩

/-! ### The two kinds of layers -/

/-- **A layer with `f_t = g_t ⊙ p_t` can read words.** -/
theorem gated_readsWords [Nonempty T] (hK : K.Analytic) (hvar : K.Varies d)
    (hG : AnalyticOnNhd ℝ G.up Set.univ) {s₂ : ℕ} (hGr : G.Rigid d s₂)
    (hcen : G.Spans d ∨ K.Centered d) (hd : 2 ≤ Fintype.card d)
    (hJ : Fintype.card d ≤ Fintype.card J) : ReadsWords (gated (d := d) K G a) := by
  classical
  intro χ hχ Q hQ
  obtain ⟨θ, φ, Ω, y, hQ', hw⟩ := exists_wordWeights hχ hK hvar hG hGr hcen hd hJ hQ
  let F : GatedForm (gated (d := d) K G a) K G a (fun _ x => x) 0 := gatedForm_gated hK hG
  have hF : Function.Injective (F.dir 1 Ω) := by
    refine LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 ?_)
    exact Nat.le_zero.1 (F.finrank_ker 1 Ω one_pos)
  have h1 : F.wt 1 θ φ Ω = ((θ, φ), Ω) := by
    refine Prod.ext (Prod.ext rfl (Prod.ext (one_smul ℝ φ.1) rfl)) ?_
    show a.unit (1 : ℝ)⁻¹ • Ω = Ω
    rw [inv_one, a.unit_one, one_smul]
  have h2 := hw.readsWordsAt hχ hK rowMap_id singleRow_id F (gated_analytic hK hG)
    (LinearMap.surjective_of_injective (f := F.dir 1 Ω) hF) (Nat.zero_le _)
      (Or.inl fun x => analyticAt_snd)
  rw [h1] at h2
  exact ⟨_, hQ', h2⟩

/-- **The property `ReadsWordsAt` passes along a symmetry of the layer,** a linear change of its
weights that preserves its map. -/
theorem ReadsWordsAt.of_symmetry {s : LayerSpec T d} {q : s.Wt} (h : ReadsWordsAt s χ q)
    (S : s.Wt ≃L[ℝ] s.Wt) (hS : ∀ q v, s.out (S q) v = s.out q v) : ReadsWordsAt s χ (S q) := by
  obtain ⟨y, h⟩ := h
  refine ⟨y, fun r hr hinj => ?_⟩
  obtain ⟨n₀, h⟩ := h r hr hinj
  refine ⟨n₀, fun V _ _ hV => ?_⟩
  obtain ⟨E, q', hE⟩ := h V hV
  refine ⟨E, q', hE.trans ?_⟩
  -- the motions of the layer at the two weights
  have h1 : ∀ (v : Matrix T d ℝ) (η : s.Wt), fderiv ℝ (fun q' => s.out q' v) (S q) (S η)
      = fderiv ℝ (fun q' => s.out q' v) q η := by
    intro v η
    have h2 := S.comp_right_fderiv (f := fun q' => s.out q' v) (x := q)
    have h3 : (fun q' => s.out q' v) ∘ S = fun q' => s.out q' v := funext fun q' => hS q' v
    exact DFunLike.congr_fun (h2.symm.trans (congrArg (fun f => fderiv ℝ f q) h3)) η
  have h2 : (r.skip s χ (S q)).B = (r.skip s χ q).B := funext fun h => by
    show r.B (h + s.out (S q) (χ.map h)) = r.B (h + s.out q (χ.map h))
    rw [hS]
  have h3 : ∀ (h : Matrix T d ℝ) (η : s.Wt) (u : r.U),
      (r.skip s χ (S q)).R h (S η, u) = (r.skip s χ q).R h (η, u) := by
    intro h η u
    show fderiv ℝ r.B (h + s.out (S q) (χ.map h)) (fderiv ℝ (fun q' => s.out q' (χ.map h)) (S q)
        (S η)) + r.R (h + s.out (S q) (χ.map h)) u
      = fderiv ℝ r.B (h + s.out q (χ.map h)) (fderiv ℝ (fun q' => s.out q' (χ.map h)) q η)
        + r.R (h + s.out q (χ.map h)) u
    rw [h1, hS]
  -- the pairs of equation (13) correspond to each other
  let f : (r.skip s χ q).pairs →ₗ[ℝ] (r.skip s χ (S q)).pairs :=
    { toFun := fun x => ⟨(x.1.1, S x.1.2.1, x.1.2.2), fun h => by
        have h4 := x.2 h
        show fderiv ℝ (r.skip s χ (S q)).B h (h * x.1.1)
          + (r.skip s χ (S q)).R h (S x.1.2.1, x.1.2.2) = 0
        rw [h3, h2]
        exact h4⟩
      map_add' := fun x x' => Subtype.ext (Prod.ext rfl (Prod.ext (map_add S _ _) rfl))
      map_smul' := fun c x => Subtype.ext (Prod.ext rfl (Prod.ext (map_smul S c _) rfl)) }
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun x x' hx => Subtype.ext ?_
  have e1 : x.1.1 = x'.1.1 := congrArg (fun z => z.1.1) hx
  have e2 : S x.1.2.1 = S x'.1.2.1 := congrArg (fun z => z.1.2.1) hx
  have e3 : x.1.2.2 = x'.1.2.2 := congrArg (fun z => z.1.2.2) hx
  exact Prod.ext e1 (Prod.ext (S.injective e2) e3)

/-- **A layer with `f_t = γ ⊙ N(g_t ⊙ o_t)` can read words,** if at some weights every number of the
core is different from zero at some state with equal rows. -/
theorem gatedNorm_readsWords [Nonempty T] {B : Type} [DecidableEq B] {grp : J → B} {ε : B → ℝ}
    (hK : K.Analytic) (hvar : K.Varies d) (hG : AnalyticOnNhd ℝ G.up Set.univ) {s₂ : ℕ}
    (hGr : G.Rigid d s₂) (hcen : G.Spans d ∨ K.Centered d) (hd : 2 ≤ Fintype.card d)
    (hJ : Fintype.card d ≤ Fintype.card J) (hε : ∀ b, 0 < ε b)
    (hs : AnalyticOnNhd ℝ (fun x : (gatedNorm (d := d) K G a grp ε).Wt × Matrix T d ℝ =>
      (gatedNorm K G a grp ε).out x.1 x.2) Set.univ)
    (hconst : ∃ θ : K.Wt d, ∀ i : T × J, ∃ x : d → ℝ,
      K.val θ (Matrix.of fun _ => x) i.1 i.2 ≠ 0) :
    ReadsWords (gatedNorm (d := d) K G a grp ε) := by
  classical
  intro χ hχ Q hQ
  -- gains that are not zero and have the given property together with some other weights
  have h1 : Generically fun q : ((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ =>
      ∀ j, q.1.2 j ≠ 0 := Generically.all fun j => ⟨fun q => q.1.2 j, fun q _ =>
    analyticAt_pi_iff.1 (analyticAt_snd.comp analyticAt_fst) j,
      ⟨((0, fun _ => 1), 0), one_ne_zero⟩, fun _ h => h⟩
  have hQ1 : Generically fun q : ((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ => Q q := hQ
  obtain ⟨g, hg, ⟨x₀, hx₀⟩, hgQ⟩ := hQ1.and h1
  set γ : J → ℝ := x₀.1.2 with hγ
  have hγ0 : ∀ j, γ j ≠ 0 := (hgQ x₀ hx₀).2
  -- the property of the other weights
  have h2 : Generically fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
      Q ((p.1, γ), Matrix.of fun j i => (γ j)⁻¹ * p.2 j i) := by
    refine ⟨fun p => g ((p.1, γ), Matrix.of fun j i => (γ j)⁻¹ * p.2 j i), fun p _ => ?_,
      ⟨(x₀.1.1, Matrix.of fun j i => γ j * x₀.2 j i), ?_⟩, fun p hp => (hgQ _ hp).1⟩
    · refine (hg _ (Set.mem_univ _)).comp_of_eq
        (f := fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
          (((p.1, γ), Matrix.of fun j i => (γ j)⁻¹ * p.2 j i) :
            ((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ)) ?_ rfl
      exact (analyticAt_fst.prod analyticAt_const).prod (analyticAt_matrix fun j i =>
        analyticAt_const.fun_mul (analyticAt_entry analyticAt_snd j i))
    · have h3 : ((x₀.1.1, γ), Matrix.of fun j i => (γ j)⁻¹ * (γ j * x₀.2 j i)) = x₀ :=
        Prod.ext rfl (Matrix.ext fun j i => inv_mul_cancel_left₀ (hγ0 j) _)
      show g ((x₀.1.1, γ), Matrix.of fun j i => (γ j)⁻¹ * (γ j * x₀.2 j i)) ≠ 0
      rwa [h3]
  have h3 : Generically fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ =>
      ∀ i : T × J, ∃ x : d → ℝ, K.val p.1.1 (Matrix.of fun _ => x) i.1 i.2 ≠ 0 := by
    obtain ⟨θ₀, hθ₀⟩ := hconst
    refine Generically.all fun i => ?_
    obtain ⟨x, hx⟩ := hθ₀ i
    exact ⟨fun p => K.val p.1.1 (Matrix.of fun _ => x) i.1 i.2, fun p _ =>
      analyticAt_entry ((hK.val_left (Matrix.of fun _ => x) p.1.1 (Set.mem_univ _)).comp_of_eq
        (f := fun p : (K.Wt d × G.Wt d) × Matrix J d ℝ => p.1.1)
          (analyticAt_fst.comp analyticAt_fst) rfl) i.1 i.2, ⟨((θ₀, 0), 0), hx⟩,
            fun p hp => ⟨x, hp⟩⟩
  obtain ⟨θ, φ, Ω, y, ⟨hQ', hθ⟩, hw⟩ := exists_wordWeights hχ hK hvar hG hGr hcen hd hJ (h2.and h3)
  let F : GatedForm (gatedNorm (d := d) K G a grp ε) K G a
      (fun μ => rmsGroups grp fun b => ε b * a.unit μ ^ 2) (Fintype.card J) :=
    gatedForm_gatedNorm hK hG hε hs
  have hF : Function.Surjective (F.dir 1 Ω) := by
    rintro ⟨⟨θ', φ'⟩, Ω'⟩
    refine ⟨(((θ', φ'), 0), Ω'), Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Matrix.ext
      fun j i => ?_)⟩
    · show (1 : ℝ)⁻¹ • φ'.1 = φ'.1
      rw [inv_one, one_smul]
    · show (0 : ℝ) * Ω j i + Ω' j i = Ω' j i
      rw [zero_mul, zero_add]
  have hF' : Fintype.card J ≤ Module.finrank ℝ (LinearMap.ker (F.dir 1 Ω)) := by
    have h4 := LinearMap.finrank_range_add_finrank_ker (F.dir 1 Ω)
    rw [LinearMap.range_eq_top.2 hF, finrank_top] at h4
    have h5 : Module.finrank ℝ (((K.Wt d × G.Wt d) × (J → ℝ)) × Matrix J d ℝ)
        = Module.finrank ℝ (K.Wt d × G.Wt d) + Fintype.card J
          + Module.finrank ℝ (Matrix J d ℝ) := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
    have h6 : Module.finrank ℝ ((K.Wt d × G.Wt d) × Matrix J d ℝ)
        = Module.finrank ℝ (K.Wt d × G.Wt d) + Module.finrank ℝ (Matrix J d ℝ) :=
      Module.finrank_prod
    have h7 := h4.trans h5
    omega
  have hε1 : ∀ b, 0 < ε b * a.unit 1 ^ 2 := fun b => by
    rw [a.unit_one, one_pow, mul_one]
    exact hε b
  have h4 := hw.readsWordsAt hχ hK (rowMap_rmsGroups hε a) (singleRow_rmsGroups hε1) F hs hF hF'
    (Or.inr hθ)
  -- the symmetry that changes the gains
  let S : (gatedNorm (d := d) K G a grp ε).Wt ≃ₗ[ℝ] (gatedNorm (d := d) K G a grp ε).Wt :=
    { toFun := fun q => ((q.1.1, fun j => γ j * q.1.2 j), Matrix.of fun j i => (γ j)⁻¹ * q.2 j i)
      invFun := fun q => ((q.1.1, fun j => (γ j)⁻¹ * q.1.2 j), Matrix.of fun j i => γ j * q.2 j i)
      map_add' := fun q q' => Prod.ext (Prod.ext rfl (funext fun j => mul_add _ _ _))
        (Matrix.ext fun j i => mul_add _ _ _)
      map_smul' := fun c q => Prod.ext (Prod.ext rfl (funext fun j => mul_left_comm _ _ _))
        (Matrix.ext fun j i => mul_left_comm _ _ _)
      left_inv := fun q => Prod.ext (Prod.ext rfl (funext fun j =>
        inv_mul_cancel_left₀ (hγ0 j) _)) (Matrix.ext fun j i => mul_inv_cancel_left₀ (hγ0 j) _)
      right_inv := fun q => Prod.ext (Prod.ext rfl (funext fun j =>
        mul_inv_cancel_left₀ (hγ0 j) _)) (Matrix.ext fun j i => inv_mul_cancel_left₀ (hγ0 j) _) }
  have h5 := h4.of_symmetry S.toContinuousLinearEquiv fun q v => by
    have h5 : ∀ c g x w : ℝ, c ≠ 0 → c * g * x * (c⁻¹ * w) = g * x * w := by
      intro c g x w hc
      field_simp
    exact Matrix.ext fun t i => Finset.sum_congr rfl fun j _ => h5 _ _ _ _ (hγ0 j)
  have h6 : S (F.wt 1 θ φ Ω) = (((θ, φ), γ), Matrix.of fun j i => (γ j)⁻¹ * Ω j i) :=
    Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (one_smul ℝ φ.1) rfl))
      (funext fun j => mul_one (γ j))) rfl
  exact ⟨_, hQ', h6 ▸ h5⟩

end LinearHybrid
