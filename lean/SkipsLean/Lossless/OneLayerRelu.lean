import SkipsLean.Lossless.Theorem
import SkipsLean.OneBlock.ResidualRescale
import SkipsLean.OneBlock.ReGLU
import SkipsLean.OneBlock.ResidualRMSRescale
import SkipsLean.OneBlock.ResidualRMSReGLU

/-!
# No lossless reduction goes further: one ReLU, ReLU² or ReGLU layer

Paper (extended abstract): the end of the proof of the proposition "No lossless reduction goes
further", "ReLU, ReLU² and ReGLU layers": "The proof uses that near almost all weights the outputs
on some batch with a Jacobian of rank `fd` are continuously differentiable in the weights, and in
parts (i) and (iii) that all outputs are locally Lipschitz in the weights. The networks with one
such layer whose functional dimension [the theorem on one layer] gives have both properties, so the
proposition holds for them as well."

`NoFurtherReductionAt A S μ r` is the proposition with the number `r`.
`noFurtherReductionAt_of_batch` derives it from the two properties. Then the networks: the residual
and the skipless network without normalization, and the residual network under pre-RMSNorm with
`ε > 0`, for a ReLU, a ReLU² and a ReGLU layer, with `r` the value of the theorem on one layer,
written `r + s = P`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

/-- **The proposition "No lossless reduction goes further" with the number `r`:** (i) a lossless
parameter reduction fixes at most `P - r` entries; (ii) functions `G β` that depend on `q < r`
numbers `β ∈ V` in a locally Lipschitz way miss `F_θ` for almost all `θ`; (iii) for almost all `θ`,
all weights that compute `F_θ` have at least `r` nonzero entries. -/
def NoFurtherReductionAt {L : ℕ} (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params A dIn dOut)) (r : ℕ) : Prop :=
  (∀ (I : Finset (Params.Entry A dIn dOut)) (c : Params.Entry A dIn dOut → ℝ),
      IsLosslessReduction A S μ I c → I.card + r ≤ Module.finrank ℝ (Params A dIn dOut)) ∧
    (∀ q < r, ∀ (V : Set (Fin q → ℝ)) (G : (Fin q → ℝ) → Matrix T dIn ℝ → Matrix T dOut ℝ),
      (∀ x, LocallyLipschitzOn V fun β => G β x) → ∀ᵐ θ ∂μ, ∀ β ∈ V, G β ≠ eval A S θ) ∧
    ∀ᵐ θ ∂μ, ∀ θ' : Params A dIn dOut, eval A S θ' = eval A S θ →
      r ≤ Fintype.card {e : Params.Entry A dIn dOut // θ'.entry e ≠ 0}

/-- Helper (as in `Lossless/Theorem.lean`): the output at an input depends on the entries that are
not fixed in a locally Lipschitz way. -/
private theorem locallyLipschitz_eval_free_olr {L : ℕ} (A : Arch T d L)
    (S : Fin L → Matrix d d ℝ) (x : Matrix T dIn ℝ)
    (hLip : LocallyLipschitz fun θ : Params A dIn dOut => eval A S θ x)
    [DecidableEq (Params.Entry A dIn dOut)] (I : Finset (Params.Entry A dIn dOut))
    (c : Params.Entry A dIn dOut → ℝ) :
    LocallyLipschitz fun β : {e // e ∉ I} → ℝ => eval A S (Params.entryEquiv.symm
      (fun e => if h : e ∉ I then β ⟨e, h⟩ else c e) : Params A dIn dOut) x := by
  -- the weights are affine in the free entries
  have h2 : ContDiff ℝ 1 (fun β : {e // e ∉ I} → ℝ => (Params.entryEquiv.symm
      (fun e => if h : e ∉ I then β ⟨e, h⟩ else c e) : Params A dIn dOut)) := by
    refine (LinearMap.toContinuousLinearMap
      (Params.entryEquiv (A := A) (dIn := dIn) (dOut := dOut)).symm.toLinearMap).contDiff.comp ?_
    refine contDiff_pi.2 fun e => ?_
    by_cases h : e ∉ I
    · simp only [h, not_false_eq_true, dite_true]
      exact contDiff_apply ℝ (fun _ => ℝ) _
    · simp only [h, dite_false]
      exact contDiff_const
  exact hLip.comp h2.locallyLipschitz

/-- Helper: part (ii) of the proposition from its two properties, for numbers in any space of
dimension less than `r`. -/
private theorem ae_forall_ne_eval_olr {L : ℕ} (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] {r : ℕ}
    (hr : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      ContDiffAt ℝ 1 (evalBatch A S X) θ ∧ r ≤ jacobianRank A S X θ)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (hB : Module.finrank ℝ B < r) (V : Set B) (G : B → Matrix T dIn ℝ → Matrix T dOut ℝ)
    (hG : ∀ x, LocallyLipschitzOn V fun β => G β x) :
    ∀ᵐ θ ∂μ, ∀ β ∈ V, G β ≠ eval A S θ := by
  refine ae_forall_ne_of_locallyLipschitzOn μ (eval A S) G V hG ?_
  filter_upwards [hr] with θ ⟨n, X, h1, h2⟩
  exact ⟨n, X, h1, hB.trans_le h2⟩

/-- Helper: fixing so many entries that fewer than `r` are left misses the function of almost all
weights. -/
private theorem ae_forall_ne_of_fixed_olr {L : ℕ} (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] {r : ℕ}
    (hLip : ∀ x : Matrix T dIn ℝ, LocallyLipschitz fun θ : Params A dIn dOut => eval A S θ x)
    (hr : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      ContDiffAt ℝ 1 (evalBatch A S X) θ ∧ r ≤ jacobianRank A S X θ)
    (I : Finset (Params.Entry A dIn dOut)) (c : Params.Entry A dIn dOut → ℝ)
    (hI : Module.finrank ℝ (Params A dIn dOut) < I.card + r) :
    ∀ᵐ θ ∂μ, ∀ θ' : Params A dIn dOut, (∀ e ∈ I, θ'.entry e = c e) → eval A S θ' ≠ eval A S θ := by
  classical
  have hB : Module.finrank ℝ ({e // e ∉ I} → ℝ) < r := by
    have h1 := Finset.card_le_univ I
    rw [Params.card_entry] at h1
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_coe,
      Params.card_entry]
    omega
  have h := ae_forall_ne_eval_olr A S μ hr hB Set.univ _
    fun x => (locallyLipschitz_eval_free_olr A S x (hLip x) I c).locallyLipschitzOn
  filter_upwards [h] with θ hθ θ' hθ' heq
  -- `θ'` is the point of the family at its own free entries
  refine hθ (fun e => θ'.entry e) (Set.mem_univ _) ?_
  have h1 : (fun e => if h : e ∉ I then θ'.entry e else c e) = θ'.entry := by
    funext e
    by_cases h : e ∈ I
    · simp only [h, not_true_eq_false, dite_false, hθ' e h]
    · simp only [h, not_false_eq_true, dite_true]
  have h2 : (Params.entryEquiv.symm θ'.entry : Params A dIn dOut) = θ' :=
    Params.entryEquiv.symm_apply_apply θ'
  show eval A S (Params.entryEquiv.symm (fun e => if h : e ∉ I then θ'.entry e else c e)) = _
  rw [h1, h2, heq]

/-- **The proposition from its two properties:** the outputs are locally Lipschitz in the weights,
and at almost all weights some batch has outputs that are continuously differentiable in the weights
near these weights, with a Jacobian of rank at least `r`. -/
theorem noFurtherReductionAt_of_batch {L : ℕ} (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] {r : ℕ}
    (hLip : ∀ x : Matrix T dIn ℝ, LocallyLipschitz fun θ : Params A dIn dOut => eval A S θ x)
    (hr : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      ContDiffAt ℝ 1 (evalBatch A S X) θ ∧ r ≤ jacobianRank A S X θ) :
    NoFurtherReductionAt A S μ r := by
  classical
  refine ⟨fun I c h => ?_, fun q hq V G hG => ?_, ?_⟩
  · -- (i): otherwise almost no weights have the function of weights with the fixed entries
    by_contra hlt
    have h1 := ae_forall_ne_of_fixed_olr A S μ hLip hr I c (not_le.1 hlt)
    have h2 : ∀ᵐ _θ ∂μ, False := by
      filter_upwards [h, h1] with θ ⟨θ', hθ', heq⟩ hθ
      exact hθ θ' hθ' heq
    rw [ae_iff] at h2
    simp only [not_false_eq_true, Set.ofPred_true] at h2
    exact NeZero.ne (μ Set.univ) h2
  · -- (ii): `ℝ^q` has dimension `q < r`
    exact ae_forall_ne_eval_olr A S μ hr (by rwa [Module.finrank_fin_fun]) V G hG
  · -- (iii): one null set for each of the finitely many sets `I` of zeros that leaves fewer than
    -- `r` entries
    have h : ∀ᵐ θ ∂μ, ∀ I : Finset (Params.Entry A dIn dOut),
        Module.finrank ℝ (Params A dIn dOut) < I.card + r →
        ∀ θ' : Params A dIn dOut, (∀ e ∈ I, θ'.entry e = 0) → eval A S θ' ≠ eval A S θ := by
      refine ae_all_iff.2 fun I => ?_
      by_cases hI : Module.finrank ℝ (Params A dIn dOut) < I.card + r
      · filter_upwards [ae_forall_ne_of_fixed_olr A S μ hLip hr I (fun _ => 0) hI] with θ hθ _
        exact hθ
      · exact Filter.Eventually.of_forall fun θ h => absurd h hI
    filter_upwards [h] with θ hθ θ' heq
    by_contra hlt
    -- the zeros of `θ'` form such a set
    refine hθ (Finset.univ.filter fun e => θ'.entry e = 0) ?_ θ'
      (fun e he => (Finset.mem_filter.1 he).2) heq
    have h1 := Fintype.card_subtype_compl fun e : Params.Entry A dIn dOut => θ'.entry e = 0
    have h2 := Fintype.card_subtype_le fun e : Params.Entry A dIn dOut => θ'.entry e = 0
    have h3 : (Finset.univ.filter fun e : Params.Entry A dIn dOut => θ'.entry e = 0).card
        = Fintype.card {e : Params.Entry A dIn dOut // θ'.entry e = 0} :=
      (Fintype.card_subtype _).symm
    have h4 : Fintype.card {e : Params.Entry A dIn dOut // θ'.entry e ≠ 0}
        = Fintype.card (Params.Entry A dIn dOut)
          - Fintype.card {e : Params.Entry A dIn dOut // θ'.entry e = 0} := by
      convert h1
    rw [h3, ← Params.card_entry]
    omega

/-! ### The outputs of networks of ReLU, ReLU² and ReGLU layers -/

/-- Helper: the product of two matrix-valued maps that are `C¹` at a point is `C¹` there. -/
private theorem contDiffAt_mul_olr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {f : E → Matrix p q ℝ} {g : E → Matrix q r ℝ} {y : E}
    (hf : ContDiffAt ℝ 1 f y) (hg : ContDiffAt ℝ 1 g y) :
    ContDiffAt ℝ 1 (fun z => f z * g z) y := by
  -- entrywise: `(f g)_{ik} = ∑_j f_{ij} g_{jk}`
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun k => ?_
  have hfe : ∀ j, ContDiffAt ℝ 1 (fun z => f z i j) y := fun j =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hf i) j
  have hge : ∀ j, ContDiffAt ℝ 1 (fun z => g z j k) y := fun j =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hg j) k
  have hs : ContDiffAt ℝ 1 (fun z => ∑ j, f z i j * g z j k) y :=
    ContDiffAt.sum fun j _ => (hfe j).mul (hge j)
  exact hs

/-- Helper: the product of two locally Lipschitz matrix-valued maps is locally Lipschitz: matrix
multiplication is `C¹`. -/
private theorem locallyLipschitz_mul_olr {E : Type*} [PseudoEMetricSpace E]
    {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {f : E → Matrix p q ℝ} {g : E → Matrix q r ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz fun z => f z * g z := by
  have hm : ContDiff ℝ 1 fun y : Matrix p q ℝ × Matrix q r ℝ => y.1 * y.2 :=
    contDiff_iff_contDiffAt.2 fun y => contDiffAt_mul_olr contDiffAt_fst contDiffAt_snd
  have hl : LocallyLipschitz fun y : Matrix p q ℝ × Matrix q r ℝ => y.1 * y.2 := hm.locallyLipschitz
  have hp : LocallyLipschitz fun z => (f z, g z) := hf.prodMk hg
  have h := hl.comp hp
  exact h

/-- Helper: a map into a finite product is locally Lipschitz if its components are. -/
private theorem locallyLipschitz_pi_olr {E ι : Type*} [PseudoEMetricSpace E] [Fintype ι]
    {F : ι → Type*} [∀ i, PseudoEMetricSpace (F i)] {f : E → ∀ i, F i}
    (hf : ∀ i, LocallyLipschitz fun z => f z i) : LocallyLipschitz f := by
  intro z
  -- on the intersection of the neighbourhoods, the largest of the constants serves
  choose K t ht hK using fun i => hf i z
  refine ⟨Finset.univ.sup K, ⋂ i, t i, Filter.iInter_mem.2 ht, fun x hx y hy => ?_⟩
  refine edist_pi_le_iff.2 fun i => ?_
  refine (hK i (Set.mem_iInter.1 hx i) (Set.mem_iInter.1 hy i)).trans ?_
  gcongr
  · exact Finset.le_sup (f := K) (Finset.mem_univ i)

/-- Helper: an entry of a matrix is a `C¹` (linear) function of the matrix. -/
private theorem contDiff_entry_olr {m n : Type*} [Fintype m] [Fintype n] (t : m) (i : n) :
    ContDiff ℝ 1 (fun M : Matrix m n ℝ => M t i) :=
  contDiff_pi.1 (contDiff_pi.1 contDiff_id t) i

omit [Fintype T] in
/-- Helper: a linear function of the weights is `C¹`. -/
private theorem contDiff_linear_olr {L : ℕ} {A : Arch T d L} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (l : Params A dIn dOut →ₗ[ℝ] F) : ContDiff ℝ 1 l := by
  rw [← LinearMap.coe_toContinuousLinearMap' l]
  exact (LinearMap.toContinuousLinearMap l).contDiff

omit [Fintype T] in
/-- Helper: the embedding is a `C¹` function of the weights. -/
private theorem contDiff_E_olr {L : ℕ} (A : Arch T d L) :
    ContDiff ℝ 1 (fun θ : Params A dIn dOut => θ.E) :=
  contDiff_linear_olr (F := Matrix dIn d ℝ)
    { toFun := fun θ => θ.E, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

omit [Fintype T] in
/-- Helper: the read of block `ℓ` is a `C¹` function of the weights. -/
private theorem contDiff_read_olr {L : ℕ} (A : Arch T d L) (ℓ : Fin L) :
    ContDiff ℝ 1 (fun θ : Params A dIn dOut => θ.read ℓ) :=
  contDiff_linear_olr (F := Matrix d (A.r ℓ) ℝ)
    { toFun := fun θ => θ.read ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

omit [Fintype T] in
/-- Helper: the write of block `ℓ` is a `C¹` function of the weights. -/
private theorem contDiff_write_olr {L : ℕ} (A : Arch T d L) (ℓ : Fin L) :
    ContDiff ℝ 1 (fun θ : Params A dIn dOut => θ.write ℓ) :=
  contDiff_linear_olr (F := Matrix (A.w ℓ) d ℝ)
    { toFun := fun θ => θ.write ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

omit [Fintype T] in
/-- Helper: the readout is a `C¹` function of the weights. -/
private theorem contDiff_D_olr {L : ℕ} (A : Arch T d L) :
    ContDiff ℝ 1 (fun θ : Params A dIn dOut => θ.D) :=
  contDiff_linear_olr (F := Matrix d dOut ℝ)
    { toFun := fun θ => θ.D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Helper: if the maps of the blocks and `χ` are locally Lipschitz, the output at an input is
locally Lipschitz in the weights. -/
private theorem locallyLipschitz_eval_olr {L : ℕ} (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, LocallyLipschitz (A.f ℓ)) (hχ : LocallyLipschitz A.χ) (x : Matrix T dIn ℝ) :
    LocallyLipschitz fun θ : Params A dIn dOut => eval A S θ x := by
  -- every hidden state is locally Lipschitz in the weights, by induction on `ℓ`
  have hh : ∀ ℓ : Fin (L + 1),
      LocallyLipschitz (fun θ : Params A dIn dOut => hidden A S θ x ℓ) := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      -- `h_0 = x E`
      simp only [hidden_zero]
      exact locallyLipschitz_mul_olr (LocallyLipschitz.const x) (contDiff_E_olr A).locallyLipschitz
    | succ ℓ ih =>
      -- `h_{ℓ+1} = h_ℓ S_ℓ + f_ℓ (χ(h_ℓ) W_read) W_write`: products, compositions and a sum
      simp only [hidden_succ]
      have h1 := locallyLipschitz_mul_olr ih (LocallyLipschitz.const (S ℓ))
      have h2 := locallyLipschitz_mul_olr (hχ.comp ih) (contDiff_read_olr A ℓ).locallyLipschitz
      have h3 := locallyLipschitz_mul_olr ((hf ℓ).comp h2) (contDiff_write_olr A ℓ).locallyLipschitz
      exact h1.add h3
  -- the output `χ(h_L) D`
  exact locallyLipschitz_mul_olr (hχ.comp (hh (Fin.last L))) (contDiff_D_olr A).locallyLipschitz

/-- Helper: if `χ` is `C¹` and the maps of the blocks are `C¹` at the pre-activations that the
weights `θ` give at the input `x`, the output at `x` is `C¹` in the weights at `θ`. -/
private theorem contDiffAt_eval_olr {L : ℕ} (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hχ : ContDiff ℝ 1 A.χ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (hf : ∀ ℓ, ContDiffAt ℝ 1 (A.f ℓ) (A.χ (hidden A S θ x ℓ.castSucc) * θ.read ℓ)) :
    ContDiffAt ℝ 1 (fun θ' : Params A dIn dOut => eval A S θ' x) θ := by
  -- every hidden state is `C¹` in the weights at `θ`, by induction on `ℓ`
  have hh : ∀ ℓ : Fin (L + 1),
      ContDiffAt ℝ 1 (fun θ' : Params A dIn dOut => hidden A S θ' x ℓ) θ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      simp only [hidden_zero]
      exact contDiffAt_mul_olr contDiffAt_const (contDiff_E_olr A).contDiffAt
    | succ ℓ ih =>
      simp only [hidden_succ]
      have h1 := contDiffAt_mul_olr ih (contDiffAt_const (c := S ℓ))
      have h2 := contDiffAt_mul_olr (hχ.contDiffAt.comp θ ih) (contDiff_read_olr A ℓ).contDiffAt
      have h3 := contDiffAt_mul_olr ((hf ℓ).comp θ h2) (contDiff_write_olr A ℓ).contDiffAt
      exact h1.add h3
  exact contDiffAt_mul_olr (hχ.contDiffAt.comp θ (hh (Fin.last L))) (contDiff_D_olr A).contDiffAt

/-- Helper: ReLU is locally Lipschitz. -/
private theorem locallyLipschitz_relu_olr : LocallyLipschitz relu :=
  LocallyLipschitz.id.max_const 0

/-- Helper: ReLU and ReLU² are locally Lipschitz. -/
private theorem locallyLipschitz_act_olr {σ : ℝ → ℝ} (hσ : σ = relu ∨ σ = reluSq) :
    LocallyLipschitz σ := by
  rcases hσ with rfl | rfl
  · exact locallyLipschitz_relu_olr
  · have hsq : ContDiff ℝ 1 fun x : ℝ => x ^ 2 := contDiff_id.pow 2
    exact hsq.locallyLipschitz.comp locallyLipschitz_relu_olr

/-- Helper: ReLU is `0` or the identity near a point `z ≠ 0`, hence `C¹` there. -/
private theorem contDiffAt_relu_olr {z : ℝ} (hz : z ≠ 0) : ContDiffAt ℝ 1 relu z := by
  rcases hz.lt_or_gt with hneg | hpos
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hneg] with y hy
    exact max_eq_right hy.le
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hpos] with y hy
    exact max_eq_left hy.le

/-- Helper: ReLU and ReLU² are `C¹` away from `0`. -/
private theorem contDiffAt_act_olr {σ : ℝ → ℝ} (hσ : σ = relu ∨ σ = reluSq) {z : ℝ}
    (hz : z ≠ 0) : ContDiffAt ℝ 1 σ z := by
  rcases hσ with rfl | rfl
  · exact contDiffAt_relu_olr hz
  · exact (contDiffAt_relu_olr hz).pow 2

/-- Helper: the identity and RMSNorm with `ε > 0` are `C¹`. -/
private theorem contDiff_norm_olr {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε) : ContDiff ℝ 1 χ := by
  classical
  rcases hχ with rfl | ⟨ε, hε, rfl⟩
  · exact contDiff_id
  · exact contDiff_iff_contDiffAt.2 fun h =>
      (analyticOnNhd_rmsNorm hε h (Set.mem_univ h)).contDiffAt

omit [Fintype T] in
/-- Helper: the identity and RMSNorm with `ε > 0` multiply every row by a positive number, so they
keep the nonzero entries of `h R` nonzero. -/
private theorem norm_mul_ne_zero_olr {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε) {m : Type*} (h : Matrix T d ℝ)
    (R : Matrix d m ℝ) {t : T} {i : m} (hne : (h * R) t i ≠ 0) : (χ h * R) t i ≠ 0 := by
  rcases hχ with rfl | ⟨ε, hε, rfl⟩
  · exact hne
  · have h1 : (rmsNorm ε h * R) t i
        = (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ) + ε))⁻¹ * (h * R) t i := by
      simp only [Matrix.mul_apply, Finset.mul_sum, rmsNorm, rmsRow, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, mul_assoc]
    have h2 : 0 ≤ (h t ⬝ᵥ h t) / (Fintype.card d : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (h t j)) (Nat.cast_nonneg _)
    rw [h1]
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (by linarith)).ne') hne

variable {L : ℕ} {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)] {χ : Matrix T d ℝ → Matrix T d ℝ}

/-- The outputs of a network of ReLU or ReLU² layers, of any depth and with any matrices on the
stream, are locally Lipschitz in the weights, without normalization and for `ε > 0`. -/
theorem locallyLipschitz_eval_params_reluMlp {σ : ℝ → ℝ} (hσ : σ = relu ∨ σ = reluSq)
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε) (S : Fin L → Matrix d d ℝ)
    (x : Matrix T dIn ℝ) :
    LocallyLipschitz fun θ : Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut =>
      eval (Arch.mlp σ χ hid) S θ x := by
  have hl : LocallyLipschitz χ := (contDiff_norm_olr hχ).locallyLipschitz
  refine locallyLipschitz_eval_olr (Arch.mlp (T := T) (d := d) σ χ hid) S (fun ℓ => ?_) hl x
  -- entry by entry, the map of the block is `σ`
  refine locallyLipschitz_pi_olr fun t => locallyLipschitz_pi_olr fun i => ?_
  have he : LocallyLipschitz fun M : Matrix T (hid ℓ) ℝ => M t i :=
    (contDiff_entry_olr t i).locallyLipschitz
  have h := (locallyLipschitz_act_olr hσ).comp he
  exact h

/-- The outputs of a network of ReGLU layers, of any depth and with any matrices on the stream, are
locally Lipschitz in the weights, without normalization and for `ε > 0`. -/
theorem locallyLipschitz_eval_params_reglu
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε) (S : Fin L → Matrix d d ℝ)
    (x : Matrix T dIn ℝ) :
    LocallyLipschitz fun θ : Params (Arch.gated (T := T) (d := d) relu χ hid) dIn dOut =>
      eval (Arch.gated relu χ hid) S θ x := by
  have hl : LocallyLipschitz χ := (contDiff_norm_olr hχ).locallyLipschitz
  refine locallyLipschitz_eval_olr (Arch.gated (T := T) (d := d) relu χ hid) S (fun ℓ => ?_) hl x
  -- entry by entry, the map of the block is `relu(g) v`
  refine locallyLipschitz_pi_olr fun t => locallyLipschitz_pi_olr fun i => ?_
  have hc : LocallyLipschitz fun M : Matrix T (hid ℓ ⊕ hid ℓ) ℝ => M t (Sum.inl i) :=
    (contDiff_entry_olr t (Sum.inl i)).locallyLipschitz
  have hg : LocallyLipschitz fun M : Matrix T (hid ℓ ⊕ hid ℓ) ℝ => relu (M t (Sum.inl i)) :=
    locallyLipschitz_relu_olr.comp hc
  have hv : LocallyLipschitz fun M : Matrix T (hid ℓ ⊕ hid ℓ) ℝ => M t (Sum.inr i) :=
    (contDiff_entry_olr t (Sum.inr i)).locallyLipschitz
  have hm : ContDiff ℝ 1 fun y : ℝ × ℝ => y.1 * y.2 := contDiff_fst.mul contDiff_snd
  have h := hm.locallyLipschitz.comp (hg.prodMk hv)
  exact h

/-! ### One layer -/

variable [Nonempty T] [DecidableEq d] {hid : Fin 1 → Type} [∀ ℓ, Fintype (hid ℓ)] {r : ℕ}

omit [Nonempty T] [DecidableEq d] in
/-- Helper: the proposition for one ReLU or ReLU² layer, from a batch of inputs with no hidden unit
at its kink on which the Jacobian has the rank `r`. -/
private theorem noFurtherReductionAt_mlp_olr {σ : ℝ → ℝ} (hσ : σ = relu ∨ σ = reluSq)
    {χ : Matrix T d ℝ → Matrix T d ℝ} (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε)
    (S : Fin 1 → Matrix d d ℝ)
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut)) [μ.IsAddHaarMeasure]
    {K : ℕ} (hr : r + K = Module.finrank ℝ
      (Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut))
    (h : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      (∀ k (t : T) (i : hid 0), (X k * θ.E * θ.read 0) t i ≠ 0) ∧
      jacobianRank (Arch.mlp σ χ hid) S X θ + K
        = Module.finrank ℝ (Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut)) :
    NoFurtherReductionAt (Arch.mlp σ χ hid) S μ r := by
  refine noFurtherReductionAt_of_batch _ S μ (locallyLipschitz_eval_params_reluMlp hσ hχ S) ?_
  filter_upwards [h] with θ ⟨n, X, hX, hrank⟩
  refine ⟨n, X, contDiffAt_pi.2 fun k => ?_, by omega⟩
  refine contDiffAt_eval_olr _ S (contDiff_norm_olr hχ) θ (X k) (Fin.forall_fin_one.2 ?_)
  -- no pre-activation is `0`, so entry by entry `σ` is `C¹` there
  refine contDiffAt_pi.2 fun t => contDiffAt_pi.2 fun i => ?_
  have hne : (χ (X k * θ.E) * θ.read 0) t i ≠ 0 := norm_mul_ne_zero_olr hχ _ _ (hX k t i)
  have h1 := (contDiffAt_act_olr hσ hne).comp (χ (X k * θ.E) * θ.read 0)
    (contDiff_entry_olr t i).contDiffAt
  exact h1

omit [Nonempty T] [DecidableEq d] in
/-- Helper: the proposition for one ReGLU layer, from a batch of inputs with no gate at its kink on
which the Jacobian has the rank `r`. -/
private theorem noFurtherReductionAt_reglu_olr
    {χ : Matrix T d ℝ → Matrix T d ℝ} (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε)
    (S : Fin 1 → Matrix d d ℝ)
    (μ : Measure (Params (Arch.gated (T := T) (d := d) relu χ hid) dIn dOut)) [μ.IsAddHaarMeasure]
    {K : ℕ} (hr : r + K = Module.finrank ℝ
      (Params (Arch.gated (T := T) (d := d) relu χ hid) dIn dOut))
    (h : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      (∀ k (t : T) (i : hid 0), (X k * θ.E * θ.read 0) t (Sum.inl i) ≠ 0) ∧
      jacobianRank (Arch.gated relu χ hid) S X θ + K
        = Module.finrank ℝ (Params (Arch.gated (T := T) (d := d) relu χ hid) dIn dOut)) :
    NoFurtherReductionAt (Arch.gated relu χ hid) S μ r := by
  refine noFurtherReductionAt_of_batch _ S μ (locallyLipschitz_eval_params_reglu hχ S) ?_
  filter_upwards [h] with θ ⟨n, X, hX, hrank⟩
  refine ⟨n, X, contDiffAt_pi.2 fun k => ?_, by omega⟩
  refine contDiffAt_eval_olr _ S (contDiff_norm_olr hχ) θ (X k) (Fin.forall_fin_one.2 ?_)
  -- no gate is at its kink, so entry by entry `relu(g) v` is `C¹` there
  refine contDiffAt_pi.2 fun t => contDiffAt_pi.2 fun i => ?_
  have hne : (χ (X k * θ.E) * θ.read 0) t (Sum.inl i) ≠ 0 :=
    norm_mul_ne_zero_olr hχ _ _ (hX k t i)
  have h1 := (contDiffAt_relu_olr hne).comp (χ (X k * θ.E) * θ.read 0)
    (contDiff_entry_olr t (Sum.inl i)).contDiffAt
  exact h1.mul (contDiff_entry_olr t (Sum.inr i)).contDiffAt

/-- **The proposition for one ReLU layer,** the residual network without normalization. -/
theorem noFurtherReductionAt_relu_oneBlock_residual
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) relu id hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hhid : Fintype.card d ≤ Fintype.card (hid 0))
    (hr : r + (Fintype.card d ^ 2 + Fintype.card (hid 0)) = Module.finrank ℝ
      (Params (Arch.mlp (T := T) (d := d) relu id hid) dIn dOut)) :
    NoFurtherReductionAt (Arch.mlp relu id hid) 1 μ r := by
  exact noFurtherReductionAt_mlp_olr (Or.inl rfl) (Or.inl rfl) 1 μ hr
    (ae_exists_jacobianRank_relu_oneBlock_residual μ hd hdIn hdOut hhid)

/-- **The proposition for one ReLU layer,** the skipless network without normalization. -/
theorem noFurtherReductionAt_relu_oneBlock_skipless
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) relu id hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hhid : Fintype.card d ≤ Fintype.card (hid 0))
    (hr : r + (2 * Fintype.card d ^ 2 + Fintype.card (hid 0)) = Module.finrank ℝ
      (Params (Arch.mlp (T := T) (d := d) relu id hid) dIn dOut)) :
    NoFurtherReductionAt (Arch.mlp relu id hid) 0 μ r := by
  exact noFurtherReductionAt_mlp_olr (Or.inl rfl) (Or.inl rfl) 0 μ hr
    (ae_exists_jacobianRank_relu_oneBlock μ hd hdIn hdOut hhid)

/-- **The proposition for one ReLU layer,** the residual network under pre-RMSNorm with `ε > 0`. -/
theorem noFurtherReductionAt_relu_oneBlock_residual_rmsNorm {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) relu (rmsNorm ε) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hr : r + (Fintype.card d * (Fintype.card d - 1) / 2 + Fintype.card (hid 0))
      = Module.finrank ℝ
      (Params (Arch.mlp (T := T) (d := d) relu (rmsNorm ε) hid) dIn dOut)) :
    NoFurtherReductionAt (Arch.mlp relu (rmsNorm ε) hid) 1 μ r := by
  exact noFurtherReductionAt_mlp_olr (Or.inl rfl) (Or.inr ⟨ε, hε, rfl⟩) 1 μ hr
    (ae_exists_jacobianRank_relu_oneBlock_residual_rmsNorm hε μ hd hdIn hdOut)

/-- **The proposition for one ReLU² layer,** the residual network without normalization. -/
theorem noFurtherReductionAt_reluSq_oneBlock_residual
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) reluSq id hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hhid : Fintype.card d ≤ Fintype.card (hid 0))
    (hr : r + (Fintype.card d ^ 2 + Fintype.card (hid 0)) = Module.finrank ℝ
      (Params (Arch.mlp (T := T) (d := d) reluSq id hid) dIn dOut)) :
    NoFurtherReductionAt (Arch.mlp reluSq id hid) 1 μ r := by
  exact noFurtherReductionAt_mlp_olr (Or.inr rfl) (Or.inl rfl) 1 μ hr
    (ae_exists_jacobianRank_reluSq_oneBlock_residual μ hd hdIn hdOut hhid)

/-- **The proposition for one ReLU² layer,** the skipless network without normalization. -/
theorem noFurtherReductionAt_reluSq_oneBlock_skipless
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) reluSq id hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hhid : Fintype.card d ≤ Fintype.card (hid 0))
    (hr : r + (2 * Fintype.card d ^ 2 + Fintype.card (hid 0)) = Module.finrank ℝ
      (Params (Arch.mlp (T := T) (d := d) reluSq id hid) dIn dOut)) :
    NoFurtherReductionAt (Arch.mlp reluSq id hid) 0 μ r := by
  exact noFurtherReductionAt_mlp_olr (Or.inr rfl) (Or.inl rfl) 0 μ hr
    (ae_exists_jacobianRank_reluSq_oneBlock μ hd hdIn hdOut hhid)

/-- **The proposition for one ReLU² layer,** the residual network under pre-RMSNorm with `ε > 0`. -/
theorem noFurtherReductionAt_reluSq_oneBlock_residual_rmsNorm {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (Params (Arch.mlp (T := T) (d := d) reluSq (rmsNorm ε) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hr : r + (Fintype.card d * (Fintype.card d - 1) / 2 + Fintype.card (hid 0))
      = Module.finrank ℝ
      (Params (Arch.mlp (T := T) (d := d) reluSq (rmsNorm ε) hid) dIn dOut)) :
    NoFurtherReductionAt (Arch.mlp reluSq (rmsNorm ε) hid) 1 μ r := by
  exact noFurtherReductionAt_mlp_olr (Or.inr rfl) (Or.inr ⟨ε, hε, rfl⟩) 1 μ hr
    (ae_exists_jacobianRank_reluSq_oneBlock_residual_rmsNorm hε μ hd hdIn hdOut)

/-- **The proposition for one ReGLU layer,** the residual network without normalization. -/
theorem noFurtherReductionAt_reglu_oneBlock_residual
    (μ : Measure (Params (Arch.gated (T := T) (d := d) relu id hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hhid : Fintype.card d ≤ Fintype.card (hid 0))
    (hr : r + (Fintype.card d ^ 2 + 2 * Fintype.card (hid 0)) = Module.finrank ℝ
      (Params (Arch.gated (T := T) (d := d) relu id hid) dIn dOut)) :
    NoFurtherReductionAt (Arch.gated relu id hid) 1 μ r := by
  exact noFurtherReductionAt_reglu_olr (Or.inl rfl) 1 μ hr
    (ae_exists_jacobianRank_reglu_oneBlock_residual μ hd hdIn hdOut hhid)

/-- **The proposition for one ReGLU layer,** the skipless network without normalization. -/
theorem noFurtherReductionAt_reglu_oneBlock_skipless
    (μ : Measure (Params (Arch.gated (T := T) (d := d) relu id hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hhid : Fintype.card d ≤ Fintype.card (hid 0))
    (hr : r + (2 * Fintype.card d ^ 2 + 2 * Fintype.card (hid 0)) = Module.finrank ℝ
      (Params (Arch.gated (T := T) (d := d) relu id hid) dIn dOut)) :
    NoFurtherReductionAt (Arch.gated relu id hid) 0 μ r := by
  exact noFurtherReductionAt_reglu_olr (Or.inl rfl) 0 μ hr
    (ae_exists_jacobianRank_reglu_oneBlock μ hd hdIn hdOut hhid)

/-- **The proposition for one ReGLU layer,** the residual network under pre-RMSNorm with `ε > 0`. -/
theorem noFurtherReductionAt_reglu_oneBlock_residual_rmsNorm {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (Params (Arch.gated (T := T) (d := d) relu (rmsNorm ε) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hr : r + (Fintype.card d * (Fintype.card d - 1) / 2 + 2 * Fintype.card (hid 0))
      = Module.finrank ℝ
      (Params (Arch.gated (T := T) (d := d) relu (rmsNorm ε) hid) dIn dOut)) :
    NoFurtherReductionAt (Arch.gated relu (rmsNorm ε) hid) 1 μ r := by
  exact noFurtherReductionAt_reglu_olr (Or.inr ⟨ε, hε, rfl⟩) 1 μ hr
    (ae_exists_jacobianRank_reglu_oneBlock_residual_rmsNorm hε μ hd hdIn hdOut)

end Skips
