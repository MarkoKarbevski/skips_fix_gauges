import Diffusion.Gains.Theorem

/-!
# The layer symmetries of all kinds of layers

Paper, Section 2: "The *layer symmetries* change the matrices of one layer and leave its map
unchanged. We use the same words for their total dimension: `2 d_h²` for an attention head of width
`d_h`, or `d_h² + d_h` with rotary embeddings, and `1` for a hidden unit of a SwiGLU or GeGLU
layer." Appendix B.2, for layers with normalized queries and keys: "`H d_h² + d_h/2` for an
attention layer with rotary embeddings, and `H d_h² + d_h` without. The symmetries are those of
values and outputs, one matrix per head, and those of Lemma 8", the scalings of the gains by `-α`
and `α` on the queries and keys.

* `GainKind.alg`, `GainKind.scal`: the symmetries of a layer of each kind. `gainSyms`: the layer
  symmetries of a network of layers of any kinds in the scope, in the sense of `GainSyms`.
* `GainKind.finrank_alg_add_finrank_scal`: they are as many as `GainKind.sym` says.
* `GainKind.exists_rigid`: every kind has a rigid read, a matrix that reads and two scales at which
  equation (8) has only the trivial solution.
* `finrank_diagCommutant_one`, `finrank_diagCommutant_rotaryPow`: the number of scalings of the
  gains, `d_h` without rotary embeddings and `d_h/2` with them.
-/

namespace Diffusion

open Matrix Skips
open scoped Matrix.Norms.Elementwise

variable {T : Type} {d : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]

/-! ### The number of scalings of the gains -/

/-- Without rotary embeddings all rows commute with `R = 1`: "one number `α` per coordinate". -/
theorem finrank_diagCommutant_one (n : Type*) [Fintype n] [DecidableEq n] :
    Module.finrank ℝ (diagCommutant (1 : Matrix n n ℝ)) = Fintype.card n := by
  have h : diagCommutant (1 : Matrix n n ℝ) = ⊤ := eq_top_iff.2 fun α _ => by
    show diagonal α * 1 = 1 * diagonal α
    rw [Matrix.mul_one, Matrix.one_mul]
  rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- The condition of `diagCommutant R`, entry by entry: `α_i R_{ij} = R_{ij} α_j`. -/
private theorem mem_diagCommutant_iff {n : Type*} [Fintype n] [DecidableEq n] {R : Matrix n n ℝ}
    {α : n → ℝ} : α ∈ diagCommutant R ↔ ∀ i j, α i * R i j = R i j * α j := by
  show diagonal α * R = R * diagonal α ↔ _
  constructor
  · intro h i j
    have h1 := congrFun (congrFun h i) j
    rwa [Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
  · intro h
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact h i j

/-- With rotary embeddings at the standard angles there is one number for each of the `p = d_h/2`
rotation planes. -/
theorem finrank_diagCommutant_rotaryPow (p : ℕ) :
    Module.finrank ℝ (diagCommutant (rotaryPow (standardAngle p) 1)) = p := by
  -- the rows with one number for each plane
  have h : diagCommutant (rotaryPow (standardAngle p) 1)
      = LinearMap.range (LinearMap.funLeft ℝ ℝ (Prod.fst : Fin p × Fin 2 → Fin p)) := by
    ext α
    rw [mem_diagCommutant_iff]
    constructor
    · -- the entry of the rotation off the diagonal is a sine, which is not zero
      intro hα
      have h1 : ∀ c, α (c, 1) = α (c, 0) := fun c => by
        have h2 := hα (c, 1) (c, 0)
        have h3 : rotaryPow (standardAngle p) 1 (c, 1) (c, 0) = Real.sin (standardAngle p c) := by
          simp [rotaryPow]
        rw [h3, mul_comm] at h2
        exact mul_left_cancel₀ (sin_standardAngle_ne_zero p c) h2
      refine ⟨fun c => α (c, 0), funext ?_⟩
      rintro ⟨c, i⟩
      show α (c, 0) = α (c, i)
      fin_cases i
      · rfl
      · exact (h1 c).symm
    · rintro ⟨β, rfl⟩ ⟨c, i⟩ ⟨c', j⟩
      show β c * _ = _ * β c'
      by_cases hc : c = c'
      · rw [hc, mul_comm]
      · simp [rotaryPow, hc]
  rw [h, LinearMap.finrank_range_of_inj
    (LinearMap.funLeft_injective_of_surjective ℝ ℝ _ Prod.fst_surjective),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-! ### The maps are analytic -/

/-- The maps of the kinds without gains are analytic. -/
private theorem analyticOnNhd_f_plain (s : PosBlockSpec T) : AnalyticOnNhd ℝ s.f Set.univ := by
  -- the architectures with one layer of the kind, for `d = Unit`, which the map does not use
  cases s with
  | attention sees H dh K b R =>
    exact analyticOnNhd_f_attentionPos (d := Unit) sees id (fun _ : Fin 1 => H) (fun _ => dh)
      (fun _ => K) (fun _ => b) 0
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

/-- RMSNorm of a row that depends smoothly on a point is smooth, for a constant `ν > 0`. -/
private theorem contDiff_rmsRow {E h : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype h] {n : WithTop ℕ∞} {ν : ℝ} (hν : 0 < ν) {v : E → h → ℝ} (hv : ContDiff ℝ n v) :
    ContDiff ℝ n fun x => rmsRow ν (v x) := by
  -- the number under the root is positive
  have h0 : ∀ x, 0 < (v x ⬝ᵥ v x) / (Fintype.card h : ℝ) + ν := fun x =>
    add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (v x i))
      (Nat.cast_nonneg _)) hν
  have h1 : ContDiff ℝ n fun x => (v x ⬝ᵥ v x) / (Fintype.card h : ℝ) + ν :=
    ((ContDiff.sum fun i _ => (contDiff_pi.1 hv i).mul (contDiff_pi.1 hv i)).div_const _).add
      contDiff_const
  exact ((h1.sqrt fun x => (h0 x).ne').inv fun x => (Real.sqrt_pos.2 (h0 x)).ne').smul hv

/-- The score of a normalized query and key is smooth in the gains, the query and the key. -/
private theorem contDiff_normScore {E h : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype h] {n : WithTop ℕ∞} {ν : ℝ} (hν : 0 < ν) (R : Matrix h h ℝ) {γQ γK q k : E → h → ℝ}
    (hQ : ContDiff ℝ n γQ) (hK : ContDiff ℝ n γK) (hq : ContDiff ℝ n q) (hk : ContDiff ℝ n k) :
    ContDiff ℝ n fun x => normScore ν R (γQ x) (γK x) (q x) (k x) := by
  have h1 := (contDiff_rmsRow hν hq).mul hQ
  have h2 := (contDiff_rmsRow hν hk).mul hK
  exact ContDiff.sum fun j _ => (ContDiff.sum fun i _ =>
    (contDiff_pi.1 h1 i).mul contDiff_const).mul (contDiff_pi.1 h2 j)

set_option linter.unusedSectionVars false in
/-- The maps of all kinds of layers are analytic in the gains and the numbers that they read. -/
theorem GainKind.analyticOnNhd_f (κ : GainKind T) {t : T} {skips : Bool}
    (hκ : κ.Scope d t skips) : AnalyticOnNhd ℝ
      (fun q : (κ.Γ → ℝ) × Matrix T κ.r ℝ => κ.f q.1 q.2) Set.univ := by
  cases κ with
  | plain s =>
    exact (analyticOnNhd_f_plain s).comp (analyticOnNhd_snd (𝕜 := ℝ)) fun _ _ => Set.mem_univ _
  | normalized sees H dh K b R ν =>
    have hν : 0 < ν := hκ.2.2
    -- the entries of the matrix that the layer reads, and the gains
    have hN : ∀ t' j, ContDiff ℝ ⊤ fun q : ((dh ⊕ dh) → ℝ) × Matrix T (H × (dh ⊕ (dh ⊕ dh))) ℝ =>
        q.2 t' j := fun t' j => contDiff_pi.1 (contDiff_pi.1 contDiff_snd t') j
    have hγ : ∀ j, ContDiff ℝ ⊤ fun q : ((dh ⊕ dh) → ℝ) × Matrix T (H × (dh ⊕ (dh ⊕ dh))) ℝ =>
        q.1 j := fun j => contDiff_pi.1 contDiff_fst j
    -- the scores of head `i`
    have hS : ∀ i, AnalyticOnNhd ℝ
        (fun q : ((dh ⊕ dh) → ℝ) × Matrix T (H × (dh ⊕ (dh ⊕ dh))) ℝ =>
          (Matrix.of fun t' q' => (Real.sqrt (Fintype.card dh))⁻¹
            * normScore ν (K t' q') (fun k => q.1 (Sum.inl k)) (fun k => q.1 (Sum.inr k))
              (fun k => q.2 t' (i, Sum.inl k)) (fun k => q.2 q' (i, Sum.inr (Sum.inl k)))
            + b i t' q' : Matrix T T ℝ)) Set.univ := fun i => by
      refine ContDiff.analyticOnNhd (contDiff_pi.2 fun t' => contDiff_pi.2 fun q' => ?_)
      exact (contDiff_const.mul (contDiff_normScore hν (K t' q')
        (contDiff_pi.2 fun k => hγ _) (contDiff_pi.2 fun k => hγ _)
        (contDiff_pi.2 fun k => hN _ _) (contDiff_pi.2 fun k => hN _ _))).add contDiff_const
    refine AnalyticOnNhd.pi fun t' => AnalyticOnNhd.pi ?_
    rintro ⟨i, k⟩
    refine Finset.analyticOnNhd_fun_sum _ fun q' _ => ?_
    have hW := (analyticOnNhd_attnWeights sees).comp (hS i) fun _ _ => Set.mem_univ _
    exact (analyticOnNhd_pi_iff.1 (analyticOnNhd_pi_iff.1 hW t') q').mul
      (ContDiff.analyticOnNhd (hN q' (i, Sum.inr (Sum.inr k))))

/-! ### The symmetries of a layer -/

/-- The symmetries of values and outputs, one matrix `Z i` per head, as pairs of matrices: `W_{V,i}`
moves along `W_{V,i} Z_i` and `W_{O,i}` along `-Z_i W_{O,i}`; queries and keys do not move. -/
def valuePair (H n : Type*) [DecidableEq H] : (H → Matrix n n ℝ) →ₗ[ℝ]
    Matrix (H × (n ⊕ (n ⊕ n))) (H × (n ⊕ (n ⊕ n))) ℝ × Matrix (H × n) (H × n) ℝ where
  toFun Z := (headMat fun i => headBlock 0 (Z i), headMat fun i => Z i)
  map_add' Z Z' := by
    have h1 : (fun i => headBlock (0 : Matrix n n ℝ) ((Z + Z') i))
        = fun i => headBlock 0 (Z i) + headBlock 0 (Z' i) := funext fun i => by
      rw [← headBlock_add, add_zero, Pi.add_apply]
    have h2 : (fun i => (Z + Z') i) = fun i => Z i + Z' i := rfl
    rw [h1, h2, headMat_add, headMat_add, Prod.mk_add_mk]
  map_smul' r Z := by
    have h1 : (fun i => headBlock (0 : Matrix n n ℝ) ((r • Z) i))
        = fun i => r • headBlock 0 (Z i) := funext fun i => by
      rw [← headBlock_smul, smul_zero, Pi.smul_apply]
    have h2 : (fun i => (r • Z) i) = fun i => r • Z i := rfl
    rw [h1, h2, headMat_smul, headMat_smul, RingHom.id_apply, Prod.smul_mk]

/-- Different matrices of the heads give different pairs. -/
theorem valuePair_injective (H n : Type*) [DecidableEq H] :
    Function.Injective (valuePair H n) := by
  intro Z Z' h
  funext i
  ext a b
  have h1 := congrFun (congrFun (congrArg Prod.snd h) (i, a)) (i, b)
  simpa [valuePair, headMat] using h1

/-- The scaling of the gains by `-α` on the queries and by `α` on the keys. -/
def gainScal (n : Type*) : (n → ℝ) →ₗ[ℝ] (n ⊕ n → ℝ) where
  toFun α := Sum.elim (-α) α
  map_add' α β := by
    funext x
    rcases x with x | x
    · exact neg_add (α x) (β x)
    · rfl
  map_smul' r α := by
    funext x
    rcases x with x | x
    · exact (mul_neg r (α x)).symm
    · rfl

/-- Different rows give different scalings. -/
theorem gainScal_injective (n : Type*) : Function.Injective (gainScal n) :=
  fun _ _ h => funext fun x => congrFun h (Sum.inr x)

/-- **The symmetries of the matrices of a layer,** to first order, as pairs `(X, X')` that move
`W_read` along `W_read X` and `W_write` along `-X' W_write`: those of the heads for plain scores,
one matrix for the values and outputs of every head for normalized queries and keys, one rescaling
for every hidden unit of a SwiGLU or GeGLU layer, and none for `tanh` and GELU layers. -/
noncomputable def GainKind.alg : (κ : GainKind T) →
    Submodule ℝ (Matrix κ.r κ.r ℝ × Matrix κ.w κ.w ℝ)
  | .plain (@PosBlockSpec.attention _ _ _ H dh _ _ _ _ _ R) =>
      have : DecidableEq H := Classical.decEq H
      LinearMap.range (headPair (n := dh) H R)
  | .plain (@PosBlockSpec.tanh _ _ _) => ⊥
  | .plain (@PosBlockSpec.gelu _ _ _) => ⊥
  | .plain (@PosBlockSpec.swiglu _ hid _) =>
      have : DecidableEq hid := Classical.decEq hid
      LinearMap.range (unitPair hid)
  | .plain (@PosBlockSpec.geglu _ hid _) =>
      have : DecidableEq hid := Classical.decEq hid
      LinearMap.range (unitPair hid)
  | @normalized _ _ _ H dh _ _ _ _ _ _ _ =>
      have : DecidableEq H := Classical.decEq H
      LinearMap.range (valuePair H dh)

/-- **The symmetries of the gains of a layer,** as rows `y` that move `γ` along `y ⊙ γ`: `-α` on the
queries and `α` on the keys, for the rows `α` that commute with the kernel. -/
def GainKind.scal : (κ : GainKind T) → Submodule ℝ (κ.Γ → ℝ)
  | .plain _ => ⊥
  | @normalized _ _ _ _ dh _ _ _ _ _ R _ => (diagCommutant R).map (gainScal dh)

/-! ### Kinds without gains -/

/-- The layer symmetries of a kind without gains, their number, and a rigid read. -/
private theorem syms_plain (s : PosBlockSpec T) {t : T} {skips : Bool}
    (hd : 0 < Fintype.card d) (hs : (GainKind.plain s).Scope d t skips) :
    (∀ X ∈ (GainKind.plain s).alg, ∀ N : Matrix T (GainKind.plain s).r ℝ,
        fderiv ℝ s.f N (N * X.1) = (GainKind.plain s).f Empty.elim N * X.2)
      ∧ Module.finrank ℝ (GainKind.plain s).alg = s.sym
      ∧ ∃ W s₁ s₂, Rigid (d := d) (GainKind.plain s).alg W s₁ s₂ := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.1 hd
  -- the architectures with one layer of the kind, for `d = Unit`, which the map does not use
  cases s with
  | attention sees H dh K b R =>
    obtain ⟨⟨h1, h2⟩, -, -, s₁, s₂, hK⟩ := hs
    let Y := LayerSyms.attention (d := Unit) sees id (fun _ : Fin 1 => H) (fun _ => dh)
      (fun _ => K) (fun _ => b) (fun _ => R) fun _ => hK.comm 0
    exact ⟨Y.fderiv_f 0, finrank_headPair H R, exists_rigid_attention R h1 h2⟩
  | tanh hid =>
    let Y := LayerSyms.mlp (T := T) (d := Unit) Real.tanh id (fun _ : Fin 1 => hid)
    exact ⟨Y.fderiv_f 0, finrank_bot ℝ (Matrix hid hid ℝ × Matrix hid hid ℝ),
      exists_rigid_mlp hs⟩
  | gelu hid =>
    let Y := LayerSyms.mlp (T := T) (d := Unit) gelu id (fun _ : Fin 1 => hid)
    exact ⟨Y.fderiv_f 0, finrank_bot ℝ (Matrix hid hid ℝ × Matrix hid hid ℝ),
      exists_rigid_mlp hs⟩
  | swiglu hid =>
    have hσ : Differentiable ℝ silu := fun z =>
      (analyticOnNhd_silu z (Set.mem_univ z)).differentiableAt
    let Y := LayerSyms.gated (T := T) (d := Unit) id (fun _ : Fin 1 => hid) hσ
    exact ⟨Y.fderiv_f 0,
      finrank_gated_alg (T := T) (d := Unit) (χ := id) (hid := fun _ : Fin 1 => hid) hσ 0,
      exists_rigid_gated hs⟩
  | geglu hid =>
    have hσ : Differentiable ℝ gelu := fun z =>
      (analyticOnNhd_gelu z (Set.mem_univ z)).differentiableAt
    let Y := LayerSyms.gated (T := T) (d := Unit) id (fun _ : Fin 1 => hid) hσ
    exact ⟨Y.fderiv_f 0,
      finrank_gated_alg (T := T) (d := Unit) (χ := id) (hid := fun _ : Fin 1 => hid) hσ 0,
      exists_rigid_gated hs⟩

/-! ### Normalized queries and keys: values and outputs -/

section Columns

variable {l H n : Type*} [DecidableEq H] [Fintype H] [Fintype n]
  (M : Matrix l (H × (n ⊕ (n ⊕ n))) ℝ) (Z : H → Matrix n n ℝ) (t : l) (i : H) (k : n)

/-- The columns of the queries of a product with the first matrix of `valuePair` are zero. -/
theorem mul_valuePair_query : (M * (valuePair H n Z).1) t (i, Sum.inl k) = 0 := by
  refine (mul_headMat M (fun i => headBlock 0 (Z i)) t i _).trans ?_
  rw [Fintype.sum_sum_type]
  simp [headBlock]

/-- The columns of the keys of a product with the first matrix of `valuePair` are zero. -/
theorem mul_valuePair_key :
    (M * (valuePair H n Z).1) t (i, Sum.inr (Sum.inl k)) = 0 := by
  refine (mul_headMat M (fun i => headBlock 0 (Z i)) t i _).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [headBlock]

/-- The columns of the values of head `i` are multiplied by `Z i`. -/
theorem mul_valuePair_value : (M * (valuePair H n Z).1) t (i, Sum.inr (Sum.inr k))
    = ∑ k', M t (i, Sum.inr (Sum.inr k')) * Z i k' k := by
  refine (mul_headMat M (fun i => headBlock 0 (Z i)) t i _).trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [headBlock]

end Columns

/-- The dimension of the symmetries of values and outputs is `H d_h²`. -/
theorem finrank_valuePair (H n : Type*) [DecidableEq H] [Fintype H] [Fintype n] :
    Module.finrank ℝ (LinearMap.range (valuePair H n)) = Fintype.card H * Fintype.card n ^ 2 := by
  have h : Module.finrank ℝ (Matrix n n ℝ) = Fintype.card n ^ 2 := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  rw [LinearMap.finrank_range_of_inj (valuePair_injective H n), Module.finrank_pi_fintype,
    Finset.sum_congr rfl fun i _ => h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **A rigid read for normalized queries and keys.** The query columns are those of a rigid read of
an MLP layer with `H d_h` hidden units, the key columns are zero, and the value columns of every
head are different columns of the identity. -/
private theorem exists_rigid_normalized {H n : Type*} [Fintype H] [DecidableEq H] [Fintype n]
    (h1 : Fintype.card n ≤ Fintype.card d)
    (h2 : Fintype.card d ≤ Fintype.card H * Fintype.card n) :
    ∃ (W : Matrix d (H × (n ⊕ (n ⊕ n))) ℝ) (s₁ s₂ : d → ℝ),
      Rigid (LinearMap.range (valuePair H n)) W s₁ s₂ := by
  obtain ⟨W₀, s₁, s₂, h₀⟩ := exists_rigid_mlp (d := d) (m := H × n) (w := n)
    (by rwa [Fintype.card_prod])
  obtain ⟨ψ⟩ := Function.Embedding.nonempty_of_card_le h1
  -- the scales are not zero: else a rescaling of one row solves the equation of `h₀`
  have hs : ∀ a, s₁ a * s₂ a ≠ 0 := by
    intro a ha
    have h3 := (h₀ 0 (by simp) (Pi.single a 1) 0 (Submodule.zero_mem _) fun b k => by
      by_cases hb : b = a
      · rw [hb, ha]
        simp
      · simp [hb]).2.1
    have h4 := congrFun h3 a
    rw [Pi.single_eq_same] at h4
    exact one_ne_zero h4
  let W : Matrix d (H × (n ⊕ (n ⊕ n))) ℝ := Matrix.of fun a p =>
    Sum.elim (fun k => W₀ a (p.1, k)) (Sum.elim (fun _ => 0) fun k => if a = ψ k then 1 else 0) p.2
  refine ⟨W, s₁, s₂, fun Ξ hΞ μ X hX he => ?_⟩
  obtain ⟨Z, rfl⟩ := hX
  -- the query columns do not move, so the equation there is that of an MLP layer
  obtain ⟨hΞ0, hμ0, -⟩ := h₀ Ξ hΞ μ 0 (Submodule.zero_mem _) fun a p => by
    have h3 := he a (p.1, Sum.inl p.2)
    rw [mul_valuePair_query] at h3
    rw [Prod.fst_zero, Matrix.mul_zero, Matrix.zero_apply]
    exact h3
  refine ⟨hΞ0, hμ0, ?_⟩
  -- and the equation at the value columns of head `i` in the row `ψ j` gives `Z i j k = 0`
  have hZ : Z = 0 := by
    funext i
    ext j k
    have h3 := he (ψ j) (i, Sum.inr (Sum.inr k))
    have h4 : ∑ k', W (ψ j) (i, Sum.inr (Sum.inr k')) * Z i k' k = Z i j k := by
      rw [Finset.sum_eq_single j]
      · simp [W]
      · intro k' _ hk'
        simp [W, hk'.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [mul_valuePair_value, h4, hΞ0, hμ0] at h3
    simp only [Matrix.zero_mul, Matrix.zero_apply, Pi.zero_apply, mul_zero, zero_mul, zero_add,
      zero_sub, sub_zero, mul_neg, neg_eq_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left (hs _)
  rw [hZ, map_zero]

/-! ### Normalized queries and keys: the gains -/

/-- The derivative along a direction is the derivative along the line. -/
private theorem fderiv_eq_of_line {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {N v : V} {w : W}
    (hf : DifferentiableAt ℝ f N) (h : HasDerivAt (fun τ : ℝ => f (N + τ • v)) w 0) :
    fderiv ℝ f N v = w := by
  have h1 : HasDerivAt (fun τ : ℝ => N + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add N
  have h2 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by rw [zero_smul, add_zero])
  exact h2.unique h

/-- The attention weights only read the scores of the pairs that the mask allows. -/
private theorem attnWeights_congr {sees : T → T → Prop} [DecidableRel sees] {S S' : Matrix T T ℝ}
    (h : ∀ t s, sees t s → S t s = S' t s) : attnWeights sees S = attnWeights sees S' := by
  have hsum : ∀ t, (∑ s', if sees t s' then Real.exp (S t s') else 0)
      = ∑ s', if sees t s' then Real.exp (S' t s') else 0 := fun t =>
    Finset.sum_congr rfl fun s' _ => by
      by_cases h' : sees t s'
      · rw [ite_eq_left h', ite_eq_left h', h t s' h']
      · rw [ite_eq_right h', ite_eq_right h']
  ext t s
  simp only [attnWeights, Matrix.of_apply, hsum]
  by_cases h' : sees t s
  · rw [ite_eq_left h', ite_eq_left h', h t s h']
  · rw [ite_eq_right h', ite_eq_right h']

/-- **The score along a scaling of the gains** by `-α` and `α`: if `diag(α)` commutes with the
kernel `R`, the score at `τ` differs from the score at `0` by a multiple of `τ²`. -/
private theorem normScore_line {n : Type*} [Fintype n] [DecidableEq n] {R : Matrix n n ℝ}
    {α : n → ℝ} (hα : α ∈ diagCommutant R) (ν : ℝ) (γQ γK q k : n → ℝ) (τ : ℝ) :
    normScore ν R (fun x => γQ x + τ * (-α x * γQ x)) (fun x => γK x + τ * (α x * γK x)) q k
      = normScore ν R γQ γK q k
        - τ ^ 2 * normScore ν R (fun x => α x * γQ x) (fun x => α x * γK x) q k := by
  simp only [normScore, dotProduct, Matrix.vecMul, Pi.mul_apply, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  linear_combination (-τ * rmsRow ν q i * γQ i * rmsRow ν k j * γK j)
    * mem_diagCommutant_iff.1 hα i j

/-- The map of an attention layer with normalized queries and keys, with the widths written out. -/
private noncomputable def normMap (sees : T → T → Prop) [DecidableRel sees] (H dh : Type)
    [Fintype H] [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (R : Matrix dh dh ℝ) (ν : ℝ) : (dh ⊕ dh → ℝ) → Matrix T (H × (dh ⊕ (dh ⊕ dh))) ℝ →
      Matrix T (H × dh) ℝ :=
  (GainKind.normalized sees H dh K b R ν).f

/-- The scores of head `i` in an attention layer with normalized queries and keys. -/
private noncomputable def headScores {H dh : Type} [Fintype dh] (K : T → T → Matrix dh dh ℝ)
    (b : H → T → T → ℝ) (ν : ℝ) (γ : dh ⊕ dh → ℝ) (N : Matrix T (H × (dh ⊕ (dh ⊕ dh))) ℝ)
    (i : H) : Matrix T T ℝ :=
  Matrix.of fun t' q' => (Real.sqrt (Fintype.card dh))⁻¹
    * normScore ν (K t' q') (fun k => γ (Sum.inl k)) (fun k => γ (Sum.inr k))
      (fun k => N t' (i, Sum.inl k)) (fun k => N q' (i, Sum.inr (Sum.inl k))) + b i t' q'

/-- Head `i` writes the average of the values with the attention weights of its scores. -/
private theorem normMap_apply (sees : T → T → Prop) [DecidableRel sees] {H dh : Type}
    [Fintype H] [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (R : Matrix dh dh ℝ) (ν : ℝ) (γ : dh ⊕ dh → ℝ) (N : Matrix T (H × (dh ⊕ (dh ⊕ dh))) ℝ) (t : T)
    (i : H) (k : dh) : normMap sees H dh K b R ν γ N t (i, k)
      = ∑ q, attnWeights sees (headScores K b ν γ N i) t q * N q (i, Sum.inr (Sum.inr k)) := rfl

/-- **The layer symmetries of attention layers with normalized queries and keys:** one matrix per
head on values and outputs, and the scalings of the gains by the rows of `diagCommutant R`; their
number, and a rigid read. -/
private theorem syms_normalized (sees : T → T → Prop) [DecidableRel sees] (H dh : Type)
    [Fintype H] [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (R : Matrix dh dh ℝ) (ν : ℝ) {t : T} {skips : Bool}
    (hs : (GainKind.normalized sees H dh K b R ν).Scope d t skips) :
    let κ := GainKind.normalized sees H dh K b R ν
    (∀ X ∈ κ.alg, ∀ (γ : κ.Γ → ℝ) (N : Matrix T κ.r ℝ),
        fderiv ℝ (κ.f γ) N (N * X.1) = κ.f γ N * X.2)
      ∧ (∀ y ∈ κ.scal, ∀ (γ : κ.Γ → ℝ) (N : Matrix T κ.r ℝ),
        fderiv ℝ (fun γ => κ.f γ N) γ (y * γ) = 0)
      ∧ Module.finrank ℝ κ.alg + Module.finrank ℝ κ.scal = κ.sym
      ∧ ∃ W s₁ s₂, Rigid (d := d) κ.alg W s₁ s₂ := by
  classical
  -- the map is differentiable in the gains and in the matrix that it reads
  have hf : ∀ (γ : dh ⊕ dh → ℝ) (N : Matrix T (H × (dh ⊕ (dh ⊕ dh))) ℝ), DifferentiableAt ℝ
      (fun q : (dh ⊕ dh → ℝ) × Matrix T (H × (dh ⊕ (dh ⊕ dh))) ℝ =>
        normMap sees H dh K b R ν q.1 q.2) (γ, N) := fun γ N =>
    ((GainKind.normalized sees H dh K b R ν).analyticOnNhd_f hs (γ, N)
      (Set.mem_univ _)).differentiableAt
  obtain ⟨⟨h1, h2⟩, ⟨-, -, s₁, s₂, hK⟩, -⟩ := hs
  refine ⟨?_, ?_, ?_, exists_rigid_normalized h1 h2⟩
  · -- values: the attention weights stay, and the output is affine along the line
    rintro _ ⟨Z, rfl⟩ (γ : dh ⊕ dh → ℝ) (N : Matrix T (H × (dh ⊕ (dh ⊕ dh))) ℝ)
    show fderiv ℝ (normMap sees H dh K b R ν γ) N (N * (valuePair H dh Z).1)
      = normMap sees H dh K b R ν γ N * (valuePair H dh Z).2
    have hd : DifferentiableAt ℝ (fun N => normMap sees H dh K b R ν γ N) N :=
      (hf γ N).comp N ((differentiableAt_const γ).prodMk differentiableAt_id)
    refine fderiv_eq_of_line hd ?_
    have hline : ∀ τ : ℝ, normMap sees H dh K b R ν γ
          (N + τ • (N * (valuePair H dh Z).1))
        = normMap sees H dh K b R ν γ N
          + τ • (normMap sees H dh K b R ν γ N * (valuePair H dh Z).2) := by
      intro τ
      refine Matrix.ext fun t' => ?_
      rintro ⟨i, k⟩
      -- the queries and keys of head `i` stay along the line, and so do its scores
      have hq : ∀ t' k, (N + τ • (N * (valuePair H dh Z).1)) t' (i, Sum.inl k)
          = N t' (i, Sum.inl k) := fun t' k => by
        rw [Matrix.add_apply, Matrix.smul_apply, mul_valuePair_query, smul_zero, add_zero]
      have hk : ∀ t' k, (N + τ • (N * (valuePair H dh Z).1)) t' (i, Sum.inr (Sum.inl k))
          = N t' (i, Sum.inr (Sum.inl k)) := fun t' k => by
        rw [Matrix.add_apply, Matrix.smul_apply, mul_valuePair_key, smul_zero, add_zero]
      have hS : headScores K b ν γ (N + τ • (N * (valuePair H dh Z).1)) i
          = headScores K b ν γ N i := by
        ext t₁ q₁
        simp only [headScores, Matrix.of_apply, hq, hk]
      -- the values move along `Z i`
      have hv : ∀ t', (N + τ • (N * (valuePair H dh Z).1)) t' (i, Sum.inr (Sum.inr k))
          = N t' (i, Sum.inr (Sum.inr k))
            + τ * ∑ k', N t' (i, Sum.inr (Sum.inr k')) * Z i k' k := fun t' => by
        rw [Matrix.add_apply, Matrix.smul_apply, mul_valuePair_value, smul_eq_mul]
      have hm : (normMap sees H dh K b R ν γ N * (valuePair H dh Z).2) t' (i, k)
          = ∑ k', normMap sees H dh K b R ν γ N t' (i, k') * Z i k' k :=
        mul_headMat _ (fun i => Z i) t' i k
      rw [Matrix.add_apply, Matrix.smul_apply, hm, normMap_apply, hS]
      simp only [normMap_apply, hv, mul_add, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [hline]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (normMap sees H dh K b R ν γ N * (valuePair H dh Z).2)).const_add
      (normMap sees H dh K b R ν γ N)
  · -- gains: the scores that the mask allows move to second order only
    rintro _ ⟨α, hα, rfl⟩ (γ : dh ⊕ dh → ℝ) (N : Matrix T (H × (dh ⊕ (dh ⊕ dh))) ℝ)
    show fderiv ℝ (fun γ => normMap sees H dh K b R ν γ N) γ (gainScal dh α * γ) = 0
    have hαK : ∀ t' q', sees t' q' → α ∈ diagCommutant (K t' q') := fun t' q' h =>
      hK.comm 0 (diagonal α) hα t' q' h
    have hd : DifferentiableAt ℝ (fun γ => normMap sees H dh K b R ν γ N) γ :=
      (hf γ N).comp γ (f := fun γ => (γ, N)) (differentiableAt_id.prodMk (differentiableAt_const N))
    refine fderiv_eq_of_line hd ?_
    refine hasDerivAt_pi.2 fun t' => hasDerivAt_pi.2 ?_
    rintro ⟨i, k⟩
    set c : ℝ := (Real.sqrt (Fintype.card dh))⁻¹ with hc
    let S₀ : Matrix T T ℝ := headScores K b ν γ N i
    let S₂ : Matrix T T ℝ := Matrix.of fun t' q' => c * normScore ν (K t' q')
      (fun k => α k * γ (Sum.inl k)) (fun k => α k * γ (Sum.inr k)) (fun k => N t' (i, Sum.inl k))
      (fun k => N q' (i, Sum.inr (Sum.inl k)))
    have hline : (fun τ : ℝ => normMap sees H dh K b R ν (γ + τ • (gainScal dh α * γ)) N t' (i, k))
        = fun τ : ℝ => ∑ q, attnWeights sees (S₀ - τ ^ 2 • S₂) t' q
          * N q (i, Sum.inr (Sum.inr k)) := by
      funext τ
      have hS : attnWeights sees (headScores K b ν (γ + τ • (gainScal dh α * γ)) N i)
          = attnWeights sees (S₀ - τ ^ 2 • S₂) := by
        refine attnWeights_congr fun t₁ q₁ h => ?_
        have h3 := normScore_line (hαK t₁ q₁ h) ν (fun k => γ (Sum.inl k)) (fun k => γ (Sum.inr k))
          (fun k => N t₁ (i, Sum.inl k)) (fun k => N q₁ (i, Sum.inr (Sum.inl k))) τ
        have h4 : (S₀ - τ ^ 2 • S₂) t₁ q₁ = S₀ t₁ q₁ - τ ^ 2 * S₂ t₁ q₁ := rfl
        rw [h4]
        simp only [S₀, S₂, headScores, Matrix.of_apply, ← hc]
        refine (congrArg (fun z => c * z + b i t₁ q₁) h3).trans ?_
        ring
      rw [normMap_apply, hS]
    -- so the attention weights do not move to first order
    have hS : HasDerivAt (fun τ : ℝ => S₀ - τ ^ 2 • S₂) 0 0 := by
      have h3 : HasDerivAt (fun τ : ℝ => τ ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      refine hasDerivAt_pi.2 fun t₁ => hasDerivAt_pi.2 fun q₁ => ?_
      show HasDerivAt (fun τ : ℝ => S₀ t₁ q₁ - τ ^ 2 * S₂ t₁ q₁) 0 0
      simpa using (h3.mul_const (S₂ t₁ q₁)).const_sub (S₀ t₁ q₁)
    have hW : HasDerivAt (fun τ : ℝ => attnWeights sees (S₀ - τ ^ 2 • S₂)) 0 0 := by
      have h3 : DifferentiableAt ℝ (attnWeights sees) (S₀ - (0 : ℝ) ^ 2 • S₂) :=
        ((analyticOnNhd_attnWeights sees) _ (Set.mem_univ _)).differentiableAt
      exact (h3.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hS).congr_deriv (map_zero _)
    rw [hline]
    refine (HasDerivAt.fun_sum (u := (Finset.univ : Finset T)) fun q _ =>
      (hasDerivAt_pi.1 (hasDerivAt_pi.1 hW t') q).mul_const
        (N q (i, Sum.inr (Sum.inr k)))).congr_deriv ?_
    simp
  · -- the dimensions
    show Module.finrank ℝ (LinearMap.range (valuePair H dh))
      + Module.finrank ℝ ((diagCommutant R).map (gainScal dh)) = _
    rw [finrank_valuePair, ← (Submodule.equivMapOfInjective (gainScal dh) (gainScal_injective dh)
      (diagCommutant R)).finrank_eq]
    rfl

/-! ### All kinds -/

/-- The three properties of the layer symmetries, and a rigid read. -/
private theorem syms (κ : GainKind T) {t : T} {skips : Bool} (hd : 0 < Fintype.card d)
    (hκ : κ.Scope d t skips) :
    (∀ X ∈ κ.alg, ∀ (γ : κ.Γ → ℝ) (N : Matrix T κ.r ℝ),
        fderiv ℝ (κ.f γ) N (N * X.1) = κ.f γ N * X.2)
      ∧ (∀ y ∈ κ.scal, ∀ (γ : κ.Γ → ℝ) (N : Matrix T κ.r ℝ),
        fderiv ℝ (fun γ => κ.f γ N) γ (y * γ) = 0)
      ∧ Module.finrank ℝ κ.alg + Module.finrank ℝ κ.scal = κ.sym
      ∧ ∃ W s₁ s₂, Rigid (d := d) κ.alg W s₁ s₂ := by
  cases κ with
  | plain s =>
    obtain ⟨h1, h2, h3⟩ := syms_plain s hd hκ
    refine ⟨fun X hX _ N => h1 X hX N, fun y hy γ N => ?_, ?_, h3⟩
    · rw [(Submodule.mem_bot ℝ).1 hy, zero_mul, map_zero]
    · show _ + Module.finrank ℝ (⊥ : Submodule ℝ (Empty → ℝ)) = _
      rw [finrank_bot, add_zero]
      exact h2
  | normalized sees H dh K b R ν => exact syms_normalized sees H dh K b R ν hκ

/-- **The layer symmetries of a network of any kinds of layers** in the scope. -/
noncomputable def gainSyms (χ : Matrix T d ℝ → Matrix T d ℝ) (κ : Fin L → GainKind T) {t : T}
    {skips : Bool} (hd : 0 < Fintype.card d) (hκ : ∀ ℓ, (κ ℓ).Scope d t skips) :
    GainSyms (GainArch.ofKinds χ κ) where
  alg ℓ := (κ ℓ).alg
  scal ℓ := (κ ℓ).scal
  fderiv_f ℓ := (syms (κ ℓ) hd (hκ ℓ)).1
  fderiv_γ ℓ := (syms (κ ℓ) hd (hκ ℓ)).2.1

/-- They are as many as `GainKind.sym` says. -/
theorem GainKind.finrank_alg_add_finrank_scal (κ : GainKind T) {t : T} {skips : Bool}
    (hd : 0 < Fintype.card d) (hκ : κ.Scope d t skips) :
    Module.finrank ℝ κ.alg + Module.finrank ℝ κ.scal = κ.sym :=
  (syms κ hd hκ).2.2.1

/-- **Every kind has a rigid read:** a matrix and two scales at which equation (8) has only the
trivial solution. -/
theorem GainKind.exists_rigid (κ : GainKind T) {t : T} {skips : Bool} (hd : 0 < Fintype.card d)
    (hκ : κ.Scope d t skips) : ∃ W s₁ s₂, Rigid (d := d) κ.alg W s₁ s₂ :=
  (syms κ hd hκ).2.2.2

end Diffusion
