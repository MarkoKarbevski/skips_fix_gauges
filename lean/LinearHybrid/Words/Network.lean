import LinearHybrid.General.GenericKernel
import LinearHybrid.General.Tangent
import LinearHybrid.Words.Readout

/-!
# Residual networks that read words, for abstract layers

Paper, proof of Theorem 10, "The weights after the table": the network after the first layer is a
map of the hidden state `h_1`. For almost all weights the pairs `(Z, η)` of equation (13) at `h_0`
have dimension at most `dim 𝔤` plus the layer symmetries, by Theorem 3. "If the writes of all layers
but the first vanish, then `𝓑_1(h) = χ(h) D`, and `D𝓑_1(h)` is injective for all `h`."

* `exists_ae_funDimWords_residualFam`: **Theorem 10 for abstract layers.**
-/

namespace LinearHybrid

open Matrix MeasureTheory HyperLatent
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] {L : ℕ}

/-! ### Helpers: the network after the first hidden state

As in `LinearHybrid/Networks/Skipless.lean`, where the lemmas for networks without skips are
private. -/

section Tail

variable {dIn dOut : Type} [Fintype dIn] [Fintype dOut]
omit [DecidableEq T] [DecidableEq d]

/-- The hidden states are analytic in a parameter `p`, if the weights and the input are. -/
private theorem analyticOnNhd_hidden_nwk {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : Fin (L + 1) → Normalization} (hχ : ∀ ℓ, (χ ℓ).Pos) {w : P → LayerWts κ}
    (hw : ∀ ℓ, AnalyticOnNhd ℝ (fun p => w p ℓ) Set.univ) {u : P → Matrix T d ℝ}
    (hu : AnalyticOnNhd ℝ u Set.univ) (ℓ : Fin (L + 1)) :
    AnalyticOnNhd ℝ
      (fun p => residualHidden (lyr κ (w p)) (fun ℓ => (χ ℓ).map) (u p) ℓ) Set.univ := by
  induction ℓ using Fin.induction with
  | zero => exact hu
  | succ ℓ ih =>
    have hin := (Normalization.analyticOnNhd_map (hχ ℓ.castSucc)).comp ih (Set.mapsTo_univ _ _)
    have hc := (hκ ℓ).comp ((hw ℓ).prod hin) (Set.mapsTo_univ _ _)
    exact ih.add hc

/-- The output of the network as a function of the first hidden state `h`, with the weights of the
layers and the readout as parameters. -/
private noncomputable def tailEval_nwk (κ : Fin L → LayerSpec T d) (χ : Fin (L + 1) → Normalization)
    (p : LayerWts κ × Matrix d dOut ℝ) (h : Matrix T d ℝ) : Matrix T dOut ℝ :=
  (χ (Fin.last L)).map (residualHidden (lyr κ p.1) (fun ℓ => (χ ℓ).map) h (Fin.last L)) * p.2

/-- The output is analytic in the weights and the first hidden state together. -/
private theorem analyticOnNhd_tailEval_nwk {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : Fin (L + 1) → Normalization} (hχ : ∀ ℓ, (χ ℓ).Pos) :
    AnalyticOnNhd ℝ (fun z : (LayerWts κ × Matrix d dOut ℝ) × Matrix T d ℝ =>
      tailEval_nwk κ χ z.1 z.2) Set.univ := by
  have hw : ∀ ℓ, AnalyticOnNhd ℝ
      (fun z : (LayerWts κ × Matrix d dOut ℝ) × Matrix T d ℝ => z.1.1 ℓ) Set.univ := fun ℓ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (κ ℓ).Wt) ℓ).analyticOnNhd _).comp
      (analyticOnNhd_fst.comp analyticOnNhd_fst (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
  exact Skips.analyticOnNhd_matrix_mul ((Normalization.analyticOnNhd_map (hχ (Fin.last L))).comp
    (analyticOnNhd_hidden_nwk hκ hχ hw analyticOnNhd_snd (Fin.last L)) (Set.mapsTo_univ _ _))
    (analyticOnNhd_snd.comp analyticOnNhd_fst (Set.mapsTo_univ _ _))

/-- The chain rule for a map of two arguments along a curve: the sum of the two partial
derivatives. -/
private theorem hasDerivAt_comp_prod_nwk {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {F : A × B → C} {a : ℝ → A} {b : ℝ → B} {a' : A} {b' : B} {r : ℝ}
    (hF : DifferentiableAt ℝ F (a r, b r)) (ha : HasDerivAt a a' r) (hb : HasDerivAt b b' r) :
    HasDerivAt (fun s => F (a s, b s))
      (fderiv ℝ (fun q => F (q, b r)) (a r) a' + fderiv ℝ (fun v => F (a r, v)) (b r) b') r := by
  have h1 : HasFDerivAt (fun q => F (q, b r))
      ((fderiv ℝ F (a r, b r)).comp (ContinuousLinearMap.inl ℝ A B)) (a r) :=
    HasFDerivAt.comp (g := F) (a r) hF.hasFDerivAt (hasFDerivAt_prodMk_left (a r) (b r))
  have h2 : HasFDerivAt (fun v => F (a r, v))
      ((fderiv ℝ F (a r, b r)).comp (ContinuousLinearMap.inr ℝ A B)) (b r) :=
    HasFDerivAt.comp (g := F) (b r) hF.hasFDerivAt (hasFDerivAt_prodMk_right (a r) (b r))
  have h := hF.hasFDerivAt.comp_hasDerivAt r (ha.prodMk hb)
  refine h.congr_deriv ?_
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]

/-- The line through `p` along `v` has the derivative `v`. -/
private theorem hasDerivAt_line_nwk {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p v : P) : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  rw [one_smul] at h
  exact h

/-- The derivative of a differentiable map along the line through `p` along `v`. -/
private theorem hasDerivAt_comp_line_nwk {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {F : P → Q} {p : P} (hF : DifferentiableAt ℝ F p)
    (v : P) : HasDerivAt (fun s : ℝ => F (p + s • v)) (fderiv ℝ F p v) 0 :=
  hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line_nwk p v)
    (by rw [zero_smul, add_zero])

/-- The product rule for matrices along a curve. -/
private theorem hasDerivAt_matrix_mul_nwk {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : ℝ → Matrix m n ℝ} {g : ℝ → Matrix n p ℝ} {f' : Matrix m n ℝ} {g' : Matrix n p ℝ} {r : ℝ}
    (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r) :
    HasDerivAt (fun s => f s * g s) (f' * g r + f r * g') r := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hf i) k).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hg k) j)

/-- The derivative of an analytic map along a fixed vector is analytic. -/
private theorem analyticOnNhd_fderiv_apply_nwk {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}
    (hf : AnalyticOnNhd ℝ f Set.univ) (p : E) :
    AnalyticOnNhd ℝ (fun u => fderiv ℝ f u p) Set.univ := fun u _ =>
  ((ContinuousLinearMap.apply ℝ F p).analyticAt _).comp_of_eq (hf.fderiv u (Set.mem_univ u)) rfl

/-- **The part of the network after the first hidden state,** with the weights of the layers and the
readout as its weights. -/
private noncomputable def tailRest_nwk (κ : Fin L → LayerSpec T d) (χ : Fin (L + 1) → Normalization)
    (p : LayerWts κ × Matrix d dOut ℝ) : Rest T d where
  Y := Matrix T dOut ℝ
  U := LayerWts κ × Matrix d dOut ℝ
  B := tailEval_nwk κ χ p
  R h := (fderiv ℝ (fun p' => tailEval_nwk κ χ p' h) p).toLinearMap

/-- The derivative of an analytic map of two arguments in the first one, along a fixed direction, is
analytic in the second one. -/
private theorem analyticOnNhd_fderiv_left_nwk {A B C : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [CompleteSpace C] {F : A × B → C} (hF : AnalyticOnNhd ℝ F Set.univ) (a u : A) :
    AnalyticOnNhd ℝ (fun b => fderiv ℝ (fun a' => F (a', b)) a u) Set.univ := by
  -- it is the derivative in both arguments, along `(u, 0)`
  have h1 : ∀ b, fderiv ℝ (fun a' => F (a', b)) a u = fderiv ℝ F (a, b) (u, 0) := by
    intro b
    have h2 : HasFDerivAt (fun a' => F (a', b))
        ((fderiv ℝ F (a, b)).comp (ContinuousLinearMap.inl ℝ A B)) a :=
      HasFDerivAt.comp (g := F) a (hF (a, b) (Set.mem_univ _)).differentiableAt.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) a b)
    rw [h2.fderiv]
    rfl
  simp only [h1]
  exact (analyticOnNhd_fderiv_apply_nwk hF (u, 0)).comp
    (analyticOnNhd_const.prod analyticOnNhd_id) (Set.mapsTo_univ _ _)

/-- The part of the network after the first hidden state is analytic. -/
private theorem analytic_tailRest_nwk {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : Fin (L + 1) → Normalization} (hχ : ∀ ℓ, (χ ℓ).Pos) (p : LayerWts κ × Matrix d dOut ℝ) :
    (tailRest_nwk κ χ p).Analytic := by
  have hF := analyticOnNhd_tailEval_nwk (dOut := dOut) hκ hχ
  have hp : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => (p, h)) Set.univ :=
    analyticOnNhd_const.prod analyticOnNhd_id
  have h1 : AnalyticOnNhd ℝ (fun h => tailEval_nwk κ χ p h) Set.univ := by
    have h := hF.comp hp (Set.mapsTo_univ _ _)
    exact h
  have h2 : ∀ u : LayerWts κ × Matrix d dOut ℝ,
      AnalyticOnNhd ℝ (fun h => fderiv ℝ (fun p' => tailEval_nwk κ χ p' h) p u) Set.univ :=
    fun u => analyticOnNhd_fderiv_left_nwk hF p u
  exact ⟨h1, h2⟩

omit [Fintype T] [Fintype d] in
/-- With `L + 1` layers, the hidden states after the first layer are those of the network without
the first layer, started at the hidden state after the first layer. -/
private theorem residualHidden_succ_nwk (Lyr : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1 + 1) → Matrix T d ℝ → Matrix T d ℝ) (u : Matrix T d ℝ) (k : Fin (L + 1)) :
    residualHidden Lyr χ u k.succ
      = residualHidden (fun ℓ => Lyr ℓ.succ) (fun ℓ => χ ℓ.succ) (u + Lyr 0 (χ 0 u)) k := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k ih => exact congrArg (fun h => h + Lyr k.succ (χ k.castSucc.succ h)) ih

omit [Fintype T] [Fintype dOut] in
/-- The output with `L + 1` layers is that of the network without the first layer, at the hidden
state after the first layer. -/
private theorem tailEval_succ_nwk (κ : Fin (L + 1) → LayerSpec T d)
    (χ : Fin (L + 1 + 1) → Normalization) (p : LayerWts κ × Matrix d dOut ℝ) (h : Matrix T d ℝ) :
    tailEval_nwk κ χ p h = tailEval_nwk (fun ℓ => κ ℓ.succ) (fun ℓ => χ ℓ.succ)
      (fun ℓ => p.1 ℓ.succ, p.2) (h + (κ 0).out (p.1 0) ((χ 0).map h)) :=
  congrArg (fun h => (χ (Fin.last (L + 1))).map h * p.2)
    (residualHidden_succ_nwk (lyr κ p.1) (fun ℓ => (χ ℓ).map) h (Fin.last L))

/-- The motion of the output with `L + 1` layers: that of the first layer, passed on by the other
layers, and that of the other layers. -/
private theorem tailRest_succ_R_nwk {κ : Fin (L + 1) → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : Fin (L + 1 + 1) → Normalization} (hχ : ∀ ℓ, (χ ℓ).Pos)
    (p η : LayerWts κ × Matrix d dOut ℝ) (h : Matrix T d ℝ) :
    fderiv ℝ (fun p' => tailEval_nwk κ χ p' h) p η
      = fderiv ℝ (tailEval_nwk (fun ℓ => κ ℓ.succ) (fun ℓ => χ ℓ.succ) (fun ℓ => p.1 ℓ.succ, p.2))
          (h + (κ 0).out (p.1 0) ((χ 0).map h)) (motion (κ 0) (χ 0) (p.1 0) h (η.1 0))
        + fderiv ℝ (fun p' => tailEval_nwk (fun ℓ => κ ℓ.succ) (fun ℓ => χ ℓ.succ) p'
            (h + (κ 0).out (p.1 0) ((χ 0).map h))) (fun ℓ => p.1 ℓ.succ, p.2)
              (fun ℓ => η.1 ℓ.succ, η.2) := by
  -- the output of the network along the line through `p` along `η`
  have h1 : HasDerivAt (fun s : ℝ => tailEval_nwk κ χ (p + s • η) h) _ 0 :=
    hasDerivAt_comp_line_nwk (F := fun p' => tailEval_nwk κ χ p' h)
      (((analyticOnNhd_tailEval_nwk hκ hχ) (p, h) (Set.mem_univ _)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl).differentiableAt η
  -- the same with the first layer apart
  let p₁ : LayerWts (fun ℓ : Fin L => κ ℓ.succ) × Matrix d dOut ℝ := (fun ℓ => p.1 ℓ.succ, p.2)
  let η₁ : LayerWts (fun ℓ : Fin L => κ ℓ.succ) × Matrix d dOut ℝ := (fun ℓ => η.1 ℓ.succ, η.2)
  have ha : HasDerivAt (fun s : ℝ => p₁ + s • η₁) η₁ 0 := hasDerivAt_line_nwk p₁ η₁
  have hb : HasDerivAt (fun s : ℝ => h + (κ 0).out (p.1 0 + s • η.1 0) ((χ 0).map h))
      (motion (κ 0) (χ 0) (p.1 0) h (η.1 0)) 0 :=
    (hasDerivAt_comp_line_nwk (F := fun q => (κ 0).out q ((χ 0).map h))
      (((hκ 0) (p.1 0, (χ 0).map h) (Set.mem_univ _)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl).differentiableAt (η.1 0)).const_add h
  have h2 := hasDerivAt_comp_prod_nwk
    (F := fun z : (LayerWts (fun ℓ : Fin L => κ ℓ.succ) × Matrix d dOut ℝ) × Matrix T d ℝ =>
      tailEval_nwk (fun ℓ => κ ℓ.succ) (fun ℓ => χ ℓ.succ) z.1 z.2)
    ((analyticOnNhd_tailEval_nwk (fun ℓ => hκ ℓ.succ) (fun ℓ => hχ ℓ.succ)) _
      (Set.mem_univ _)).differentiableAt ha hb
  simp only [zero_smul, add_zero] at h2
  have h3 := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
    tailEval_succ_nwk κ χ (p + s • η) h))
  exact h3.trans (add_comm _ _)

omit [Fintype T] in
/-- An injective linear map of the later weights that carries the pairs of equation (13) to such
pairs gives a bound for the dimension. -/
private theorem finrank_pairs_le_nwk {r r' : Rest T d} (g : r.U →ₗ[ℝ] r'.U)
    (hg : Function.Injective g)
    (h : ∀ x ∈ r.pairs, (x.1, g x.2) ∈ r'.pairs) :
    Module.finrank ℝ r.pairs ≤ Module.finrank ℝ r'.pairs := by
  let l : r.pairs →ₗ[ℝ] r'.pairs :=
    LinearMap.restrict ((LinearMap.id : Matrix d d ℝ →ₗ[ℝ] Matrix d d ℝ).prodMap g) h
  refine LinearMap.finrank_le_finrank_of_injective (f := l) fun x y hxy => ?_
  have h1 : (x : Matrix d d ℝ × r.U).1 = (y : Matrix d d ℝ × r.U).1 := congrArg (fun z => z.1.1) hxy
  have h2 : g (x : Matrix d d ℝ × r.U).2 = g (y : Matrix d d ℝ × r.U).2 :=
    congrArg (fun z => z.1.2) hxy
  exact Subtype.ext (Prod.ext h1 (hg h2))

/-- The weights of all layers and the readout, from those of the first layer and the others. -/
private noncomputable def join_nwk (κ : Fin (L + 1) → LayerSpec T d) :
    ((κ 0).Wt × (LayerWts (fun ℓ : Fin L => κ ℓ.succ) × Matrix d dOut ℝ)) →L[ℝ]
      (LayerWts κ × Matrix d dOut ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (Fin.cons x.1 x.2.1, x.2.2)
      map_add' := fun _ _ => Prod.ext (funext fun ℓ => Fin.cases rfl (fun _ => rfl) ℓ) rfl
      map_smul' := fun _ _ => Prod.ext (funext fun ℓ => Fin.cases rfl (fun _ => rfl) ℓ) rfl }

/-- The weights of the first layer and the others, from the weights of all layers. -/
private def split_nwk (κ : Fin (L + 1) → LayerSpec T d) :
    (LayerWts κ × Matrix d dOut ℝ) →ₗ[ℝ]
      ((κ 0).Wt × (LayerWts (fun ℓ : Fin L => κ ℓ.succ) × Matrix d dOut ℝ)) where
  toFun x := (x.1 0, (fun ℓ => x.1 ℓ.succ, x.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype T] in
/-- The weights are joined again after they have been split. -/
private theorem join_split_nwk (κ : Fin (L + 1) → LayerSpec T d)
    (x : LayerWts κ × Matrix d dOut ℝ) : join_nwk κ (split_nwk κ x) = x :=
  Prod.ext (funext fun ℓ => Fin.cases rfl (fun _ => rfl) ℓ) rfl

/-- **The network from `h_0` on** is the network after the first layer, with the first layer in
front of it: the outputs. -/
private theorem skip_B_nwk (κ : Fin (L + 1) → LayerSpec T d)
    (χ : Fin (L + 1 + 1) → Normalization) (q : (κ 0).Wt)
    (p : LayerWts (fun ℓ : Fin L => κ ℓ.succ) × Matrix d dOut ℝ) :
    ((tailRest_nwk (fun ℓ => κ ℓ.succ) (fun ℓ => χ ℓ.succ) p).skip (κ 0) (χ 0) q).B
      = tailEval_nwk κ χ (join_nwk κ (q, p)) :=
  funext fun h => (tailEval_succ_nwk κ χ (join_nwk κ (q, p)) h).symm

/-- The same for the motions of the outputs along directions of the weights. -/
private theorem skip_R_nwk {κ : Fin (L + 1) → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : Fin (L + 1 + 1) → Normalization} (hχ : ∀ ℓ, (χ ℓ).Pos) (q : (κ 0).Wt)
    (p : LayerWts (fun ℓ : Fin L => κ ℓ.succ) × Matrix d dOut ℝ) (h : Matrix T d ℝ)
    (u : (κ 0).Wt × (LayerWts (fun ℓ : Fin L => κ ℓ.succ) × Matrix d dOut ℝ)) :
    ((tailRest_nwk (fun ℓ => κ ℓ.succ) (fun ℓ => χ ℓ.succ) p).skip (κ 0) (χ 0) q).R h u
      = fderiv ℝ (fun p' => tailEval_nwk κ χ p' h) (join_nwk κ (q, p)) (join_nwk κ u) :=
  (tailRest_succ_R_nwk hκ hχ (join_nwk κ (q, p)) (join_nwk κ u) h).symm

/-- **The chain rule for the network,** as a function of the first hidden state `x E` and the later
weights. -/
private theorem fderiv_residualFam_nwk {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (θ η : NetParams d dIn dOut (LayerWts κ))
    (x : Matrix T dIn ℝ) :
    fderiv ℝ (fun θ => residualFam κ χ θ x) θ η
      = fderiv ℝ (tailEval_nwk κ χ.get θ.2) (x * θ.1) (x * η.1)
        + fderiv ℝ (fun p' => tailEval_nwk κ χ.get p' (x * θ.1)) θ.2 η.2 := by
  have h1 : HasDerivAt (fun s : ℝ => residualFam κ χ (θ + s • η) x) _ 0 :=
    hasDerivAt_comp_line_nwk (F := fun θ => residualFam κ χ θ x)
      ((analyticOnNhd_residualFam hκ hχ x) _ (Set.mem_univ _)).differentiableAt η
  have hb := hasDerivAt_matrix_mul_nwk (hasDerivAt_const (0 : ℝ) x)
    (hasDerivAt_line_nwk θ.1 η.1)
  rw [Matrix.zero_mul, zero_add] at hb
  have h2 := hasDerivAt_comp_prod_nwk
    (F := fun z : (LayerWts κ × Matrix d dOut ℝ) × Matrix T d ℝ => tailEval_nwk κ χ.get z.1 z.2)
    ((analyticOnNhd_tailEval_nwk hκ hχ) _ (Set.mem_univ _)).differentiableAt
    (hasDerivAt_line_nwk θ.2 η.2) hb
  simp only [zero_smul, add_zero] at h2
  rw [add_comm]
  exact h1.unique h2

/-- The derivative of the output in the first hidden state is analytic in the weights. -/
private theorem analyticOnNhd_fderiv_state_nwk {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : Fin (L + 1) → Normalization} (hχ : ∀ ℓ, (χ ℓ).Pos) (h k : Matrix T d ℝ) :
    AnalyticOnNhd ℝ (fun p : LayerWts κ × Matrix d dOut ℝ => fderiv ℝ (tailEval_nwk κ χ p) h k)
      Set.univ := by
  -- the lemma for the other argument, with the two arguments exchanged
  have hs : AnalyticOnNhd ℝ (fun z : Matrix T d ℝ × (LayerWts κ × Matrix d dOut ℝ) =>
      (z.2, z.1)) Set.univ := analyticOnNhd_snd.prod analyticOnNhd_fst
  have h1 := (analyticOnNhd_tailEval_nwk (dOut := dOut) hκ hχ).comp hs (Set.mapsTo_univ _ _)
  have h2 := analyticOnNhd_fderiv_left_nwk
    (F := fun z : Matrix T d ℝ × (LayerWts κ × Matrix d dOut ℝ) => tailEval_nwk κ χ z.2 z.1)
    h1 h k
  exact h2

/-- **The pairs of equation (13) from `h_0` on, at generic weights:** by Theorem 3 they have at most
the dimension of `𝔤` plus the layer symmetries. -/
private theorem generically_finrank_pairs_le_nwk [Nonempty T] [DecidableEq T] [DecidableEq d]
    (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ))
    (hiso : ∀ ℓ, Isolated (κ ℓ) (sym ℓ)) :
    Generically fun p : LayerWts κ × Matrix d dOut ℝ =>
      Module.finrank ℝ (tailRest_nwk κ χ.get p).pairs
        ≤ χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  -- weights with `d` inputs for which Theorem 3 holds, with an embedding of rank `d`
  let lE : NetParams d d dOut (LayerWts κ) →L[ℝ] Matrix d d ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hE := (generically_rank_eq_card (d := d) (m := d) le_rfl).comp_linearMap lE
    fun M => ⟨(M, 0, 0), rfl⟩
  have : ProperSpace (NetParams d d dOut (LayerWts κ)) := FiniteDimensional.proper ℝ _
  obtain ⟨θ, h3, hθ⟩ := ((ae_funDimOf_residualFam_of_isolated (dIn := d) (dOut := dOut) κ sym χ hχ
    le_rfl hOut hsym hiso Measure.addHaar).and (hE.ae Measure.addHaar)).exists
  have hθE : θ.1.rank = Fintype.card d := hθ
  obtain ⟨Ep, hEp⟩ : ∃ Ep : Matrix d d ℝ, Ep * θ.1 = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.1
      (Matrix.vecMul_surjective_iff_rank_eq_card.2 hθE)
  -- `(Z, η) ↦ (E Z, η)` maps the pairs to flat directions
  have h4 : Module.finrank ℝ (tailRest_nwk κ χ.get θ.2).pairs
      ≤ Module.finrank ℝ (flatOf (residualFam κ χ) θ) := by
    let l : (tailRest_nwk κ χ.get θ.2).pairs →ₗ[ℝ] flatOf (residualFam κ χ) θ :=
      { toFun := fun x => ⟨(θ.1 * x.1.1, x.1.2), mem_flatOf.2 fun y => by
          have h5 := x.2 (y * θ.1)
          rw [Matrix.mul_assoc] at h5
          exact (fderiv_residualFam_nwk hκ hχ θ (θ.1 * x.1.1, x.1.2) y).trans h5⟩
        map_add' := fun x y => Subtype.ext (Prod.ext (Matrix.mul_add _ _ _) rfl)
        map_smul' := fun c x => Subtype.ext (Prod.ext (Matrix.mul_smul _ _ _) rfl) }
    refine LinearMap.finrank_le_finrank_of_injective (f := l) fun x y hxy => ?_
    have h1 : θ.1 * x.1.1 = θ.1 * y.1.1 := congrArg (fun z => z.1.1) hxy
    have h2 : x.1.2 = y.1.2 := congrArg (fun z => z.1.2) hxy
    refine Subtype.ext (Prod.ext ?_ h2)
    have h6 := congrArg (Ep * ·) h1
    simpa only [← Matrix.mul_assoc, hEp, Matrix.one_mul] using h6
  have h5 := funDimOf_add_finrank_flatOf (residualFam κ χ) θ fun x =>
    (analyticOnNhd_residualFam hκ hχ x _ (Set.mem_univ _)).differentiableAt
  -- the pairs are a common kernel, which is analytic in the weights
  let mulL : Matrix T d ℝ → Matrix d d ℝ →ₗ[ℝ] Matrix T d ℝ := fun h =>
    { toFun := fun Z => h * Z
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  let J : (LayerWts κ × Matrix d dOut ℝ) → Matrix T d ℝ →
      (Matrix d d ℝ × (LayerWts κ × Matrix d dOut ℝ)) →ₗ[ℝ] Matrix T dOut ℝ := fun p h =>
    ((fderiv ℝ (tailEval_nwk κ χ.get p) h).toLinearMap ∘ₗ mulL h).coprod
      (fderiv ℝ (fun p' => tailEval_nwk κ χ.get p' h) p).toLinearMap
  have hJ : ∀ h u, AnalyticOnNhd ℝ (fun p => J p h u) Set.univ := by
    intro h u
    have hs : AnalyticOnNhd ℝ (fun p : LayerWts κ × Matrix d dOut ℝ => (p, h)) Set.univ :=
      analyticOnNhd_id.prod analyticOnNhd_const
    have hF := (analyticOnNhd_tailEval_nwk (dOut := dOut) hκ hχ).comp hs (Set.mapsTo_univ _ _)
    have h6 := analyticOnNhd_fderiv_state_nwk (dOut := dOut) hκ hχ h (h * u.1)
    have h7 := analyticOnNhd_fderiv_apply_nwk hF u.2
    exact h6.add h7
  have hker : ∀ p, Module.finrank ℝ (commonKer (J p))
      = Module.finrank ℝ (tailRest_nwk κ χ.get p).pairs := by
    intro p
    have e : commonKer (J p) = (tailRest_nwk κ χ.get p).pairs := by
      ext x
      exact mem_commonKer
    exact congrArg (fun S : Submodule ℝ (Matrix d d ℝ × (LayerWts κ × Matrix d dOut ℝ)) =>
      Module.finrank ℝ S) e
  refine (generically_finrank_commonKer_le J hJ θ.2).mono fun p hp => ?_
  rw [hker, hker] at hp
  omega

omit [Fintype T] [Fintype d] in
/-- With layers that write nothing the hidden state does not change. -/
private theorem residualHidden_zero_nwk (κ : Fin L → LayerSpec T d)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ) (h : Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    residualHidden (lyr κ 0) χ h ℓ = h := by
  induction ℓ using Fin.induction with
  | zero => rfl
  | succ ℓ ih =>
    have h1 : ∀ v, lyr κ 0 ℓ v = 0 := fun v => Matrix.mul_zero _
    rw [residualHidden_succ, h1, ih, add_zero]

/-- **The derivative of the output in the hidden state** is injective at any given state, for
generic weights. -/
private theorem generically_injective_nwk [DecidableEq d] {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : Fin (L + 1) → Normalization} (hχ : ∀ ℓ, (χ ℓ).Pos)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (h : Matrix T d ℝ) :
    Generically fun p : LayerWts κ × Matrix d dOut ℝ =>
      Function.Injective (fderiv ℝ (tailEval_nwk κ χ p) h) := by
  -- a readout with a right inverse, and layers that write nothing
  obtain ⟨D', hD'⟩ := (generically_rank_eq_card hOut).exists_mem
  obtain ⟨Dp, hDp⟩ : ∃ Dp : Matrix dOut d ℝ, D'ᵀ * Dp = 1 :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.1
      (Matrix.mulVec_surjective_iff_rank_eq_card.2 (by rw [Matrix.rank_transpose, hD']))
  have hχa : AnalyticOnNhd ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) Set.univ :=
    Normalization.analyticOnNhd_map (hχ (Fin.last L))
  have hB : tailEval_nwk κ χ (0, D'ᵀ) = fun h => (χ (Fin.last L)).map h * D'ᵀ :=
    funext fun h => congrArg (fun h => (χ (Fin.last L)).map h * D'ᵀ)
      (residualHidden_zero_nwk κ _ h (Fin.last L))
  have hd : ∀ k, fderiv ℝ (tailEval_nwk κ χ (0, D'ᵀ)) h k
      = fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) h k * D'ᵀ := by
    intro k
    have h1 : HasDerivAt (fun s : ℝ => tailEval_nwk κ χ (0, D'ᵀ) (h + s • k)) _ 0 :=
      hasDerivAt_comp_line_nwk (F := tailEval_nwk κ χ (0, D'ᵀ))
        (((analyticOnNhd_tailEval_nwk hκ hχ) ((0, D'ᵀ), h) (Set.mem_univ _)).comp_of_eq
          (analyticAt_const.prod analyticAt_id) rfl).differentiableAt k
    have h2 := hasDerivAt_matrix_mul_nwk (hasDerivAt_comp_line_nwk
      (hχa h (Set.mem_univ _)).differentiableAt k) (hasDerivAt_const (0 : ℝ) D'ᵀ)
    rw [Matrix.mul_zero, add_zero] at h2
    rw [hB] at h1 ⊢
    exact h1.unique h2
  refine generically_injective
    (fun p : LayerWts κ × Matrix d dOut ℝ => (fderiv ℝ (tailEval_nwk κ χ p) h).toLinearMap)
    (fun k => analyticOnNhd_fderiv_state_nwk hκ hχ h k) (p₀ := (0, D'ᵀ)) fun k k' hk => ?_
  have h1 : fderiv ℝ (tailEval_nwk κ χ (0, D'ᵀ)) h k
      = fderiv ℝ (tailEval_nwk κ χ (0, D'ᵀ)) h k' := hk
  rw [hd, hd] at h1
  refine injective_fderiv_map (hχ (Fin.last L)) h ?_
  have h2 := congrArg (· * Dp) h1
  simpa only [Matrix.mul_assoc, hDp, Matrix.mul_one] using h2

omit [Fintype T] in
/-- The first hidden state of a sequence of words has the word vectors as its rows. -/
private theorem oneHot_mul_nwk {V m : Type} [Fintype V] [DecidableEq V] (c : T → V)
    (E : Matrix V m ℝ) : Skips.oneHot c * E = E.submatrix c id := by
  ext t j
  simp [Skips.oneHot, Matrix.mul_apply]

/-- **The flat directions on all sequences of words** have at most the dimension of the pairs
`Rest.wordPairs` of the network from `h_0` on. -/
private theorem finrank_params_le_nwk [DecidableEq T] {κ : Fin (L + 1) → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm (L + 1)} (hχ : χ.Pos) {V : Type} [Fintype V] [DecidableEq V]
    (E : Matrix V d ℝ) (q : (κ 0).Wt)
    (p : LayerWts (fun ℓ : Fin L => κ ℓ.succ) × Matrix d dOut ℝ) :
    Module.finrank ℝ (NetParams d V dOut (LayerWts κ))
      ≤ funDimWords (residualFam (dOut := dOut) κ χ) ((E, join_nwk κ (q, p)) :
          NetParams d V dOut (LayerWts κ))
        + Module.finrank ℝ (((tailRest_nwk (fun ℓ => κ ℓ.succ) (fun ℓ => χ.get ℓ.succ) p).skip
            (κ 0) (χ.get 0) q).wordPairs E) := by
  let θ : NetParams d V dOut (LayerWts κ) := (E, join_nwk κ (q, p))
  rw [← funDimWords_add_finrank_ker (residualFam (dOut := dOut) κ χ) θ]
  refine Nat.add_le_add_left ?_ _
  -- the equation of a flat direction on the sequence `c`
  have hflat : ∀ η ∈ LinearMap.ker (fderiv ℝ (onWords (residualFam κ χ)) θ).toLinearMap,
      ∀ c : T → V, fderiv ℝ (tailEval_nwk κ χ.get θ.2) (E.submatrix c id) (η.1.submatrix c id)
        + fderiv ℝ (fun p' => tailEval_nwk κ χ.get p' (E.submatrix c id)) θ.2 η.2 = 0 := by
    intro η hη c
    have h1 : fderiv ℝ (onWords (residualFam κ χ)) θ
        = ContinuousLinearMap.pi fun c =>
          fderiv ℝ (fun θ => residualFam κ χ θ (Skips.oneHot c)) θ :=
      fderiv_pi fun c =>
        (analyticOnNhd_residualFam hκ hχ (Skips.oneHot c) _ (Set.mem_univ _)).differentiableAt
    have h2 : fderiv ℝ (onWords (residualFam κ χ)) θ η = 0 := hη
    rw [h1] at h2
    have h3 : fderiv ℝ (fun θ => residualFam κ χ θ (Skips.oneHot c)) θ η = 0 := congrFun h2 c
    rw [fderiv_residualFam_nwk hκ hχ, oneHot_mul_nwk, oneHot_mul_nwk] at h3
    exact h3
  let l : LinearMap.ker (fderiv ℝ (onWords (residualFam κ χ)) θ).toLinearMap →ₗ[ℝ]
      ((tailRest_nwk (fun ℓ => κ ℓ.succ) (fun ℓ => χ.get ℓ.succ) p).skip
        (κ 0) (χ.get 0) q).wordPairs E :=
    { toFun := fun η => ⟨((η : NetParams d V dOut (LayerWts κ)).1,
          split_nwk κ (η : NetParams d V dOut (LayerWts κ)).2), fun c => by
        have h1 := hflat η η.2 c
        rw [skip_B_nwk, skip_R_nwk hκ hχ, join_split_nwk]
        exact h1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := l) fun η η' h => ?_
  have h1 : (η : NetParams d V dOut (LayerWts κ)).1
      = (η' : NetParams d V dOut (LayerWts κ)).1 := congrArg (fun z => z.1.1) h
  have h2 : split_nwk κ (η : NetParams d V dOut (LayerWts κ)).2
      = split_nwk κ (η' : NetParams d V dOut (LayerWts κ)).2 := congrArg (fun z => z.1.2) h
  have h3 := congrArg (join_nwk κ) h2
  rw [join_split_nwk, join_split_nwk] at h3
  exact Subtype.ext (Prod.ext h1 h3)

/-- **Weights that attain the bound, for one readout:** for a large vocabulary there are weights at
which the functional dimension on one-hot inputs is at least the claimed number. -/
private theorem exists_words_ge_nwk [Nonempty T] [DecidableEq T] [DecidableEq d]
    (κ : Fin (L + 1) → LayerSpec T d) (sym : Fin (L + 1) → ℕ) (χ : HiddenNorm (L + 1))
    (hχ : χ.Pos) (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (hiso : ∀ ℓ, Isolated (κ ℓ) (sym ℓ))
    (h0 : ReadsWords (κ 0)) (dOut : Type) [Fintype dOut]
    (hOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∃ θ : NetParams d V dOut (LayerWts κ), Module.finrank ℝ (NetParams d V dOut (LayerWts κ))
        ≤ funDimWords (residualFam κ χ) θ + (χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ) := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  -- the bound of Theorem 3 holds where `G ≠ 0`
  obtain ⟨G, hG, ⟨x, hx⟩, hP⟩ :=
    generically_finrank_pairs_le_nwk (dOut := dOut) κ sym χ hχ hOut hsym hiso
  have hj : AnalyticOnNhd ℝ (join_nwk (dOut := dOut) κ) Set.univ :=
    ContinuousLinearMap.analyticOnNhd _ _
  have hGj : AnalyticOnNhd ℝ (fun z => G (join_nwk κ z)) Set.univ :=
    hG.comp hj (Set.mapsTo_univ _ _)
  -- weights `q` of the first layer such that `G (q, p) ≠ 0` for some `p`
  have hQ : Generically fun q : (κ 0).Wt => ∃ p, G (join_nwk κ (q, p)) ≠ 0 :=
    ⟨fun q => G (join_nwk κ (q, (split_nwk κ x).2)),
      hGj.comp (analyticOnNhd_id.prod analyticOnNhd_const) (Set.mapsTo_univ _ _),
      ⟨(split_nwk κ x).1, by
        have h1 : join_nwk κ ((split_nwk κ x).1, (split_nwk κ x).2) = x := join_split_nwk κ x
        show G (join_nwk κ ((split_nwk κ x).1, (split_nwk κ x).2)) ≠ 0
        rw [h1]
        exact hx⟩, fun q hq => ⟨_, hq⟩⟩
  obtain ⟨q, ⟨p₁, hp₁⟩, y, hy⟩ := h0 (χ.get 0) (hχ 0) _ hQ
  -- weights `p` of the later layers and the readout
  have hgen : Generically fun p => G (join_nwk κ (q, p)) ≠ 0 :=
    ⟨fun p => G (join_nwk κ (q, p)),
      hGj.comp (analyticOnNhd_const.prod analyticOnNhd_id) (Set.mapsTo_univ _ _),
      ⟨p₁, hp₁⟩, fun _ hp => hp⟩
  obtain ⟨p, hp, hinj⟩ := (hgen.and (generically_injective_nwk (dOut := dOut)
    (κ := fun ℓ : Fin L => κ ℓ.succ) (fun ℓ => hκ ℓ.succ) (χ := fun ℓ => χ.get ℓ.succ)
    (fun ℓ => hχ ℓ.succ) hOut (Matrix.of fun _ => y))).exists_mem
  obtain ⟨n₀, hn₀⟩ := hy (tailRest_nwk (fun ℓ => κ ℓ.succ) (fun ℓ => χ.get ℓ.succ) p)
    (analytic_tailRest_nwk (fun ℓ => hκ ℓ.succ) (fun ℓ => hχ ℓ.succ) p) hinj
  refine ⟨n₀, fun V _ _ hV => ?_⟩
  obtain ⟨E, q', hE⟩ := hn₀ V hV
  refine ⟨(E, join_nwk κ (q', p)), (finrank_params_le_nwk hκ hχ E q' p).trans
    (Nat.add_le_add_left (hE.trans (le_trans ?_ (hP _ hp))) _)⟩
  -- the pairs at `(q, p)`, with the weights of all layers joined
  refine finrank_pairs_le_nwk
    (r := (tailRest_nwk (fun ℓ => κ ℓ.succ) (fun ℓ => χ.get ℓ.succ) p).skip (κ 0) (χ.get 0) q)
    (r' := tailRest_nwk κ χ.get (join_nwk κ (q, p))) (join_nwk κ).toLinearMap ?_ fun x hx h => ?_
  · intro u v huv
    exact congrArg (split_nwk κ) huv
  · have h1 := hx h
    rw [skip_B_nwk] at h1
    have h2 := skip_R_nwk (χ := χ.get) hκ hχ q p h x.2
    exact (congrArg (fun z : Matrix T dOut ℝ => fderiv ℝ (tailEval_nwk κ χ.get
      (join_nwk κ (q, p))) h (h * x.1) + z) h2).symm.trans h1

/-- What the readout of the residual network reads, as a function of `E` and the layers `w`. -/
private noncomputable def residualRead_nwk (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (p : Matrix dIn d ℝ × LayerWts κ) (x : Matrix T dIn ℝ) : Matrix T d ℝ :=
  χ.map (Fin.last L) (residualHidden (lyr κ p.2) χ.map (x * p.1) (Fin.last L))

/-- It is analytic in the weights. -/
private theorem analyticOnNhd_residualRead_nwk {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (x : Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ (fun p => residualRead_nwk κ χ p x) Set.univ := by
  have hw : ∀ ℓ, AnalyticOnNhd ℝ (fun p : Matrix dIn d ℝ × LayerWts κ => p.2 ℓ) Set.univ :=
    fun ℓ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (κ ℓ).Wt) ℓ).analyticOnNhd _).comp
      analyticOnNhd_snd (Set.mapsTo_univ _ _)
  exact (Normalization.analyticOnNhd_map (hχ (Fin.last L))).comp
    (analyticOnNhd_hidden_nwk hκ (χ := χ.get) hχ hw
      (Skips.analyticOnNhd_matrix_mul analyticOnNhd_const analyticOnNhd_fst) (Fin.last L))
    (Set.mapsTo_univ _ _)

/-- **The count for one readout,** from weights that attain it. -/
private theorem ae_words_eq_nwk [Nonempty T] [DecidableEq T] [DecidableEq d]
    (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (hiso : ∀ ℓ, Isolated (κ ℓ) (sym ℓ))
    {V : Type} [Fintype V] [DecidableEq V] (hV : Fintype.card d ≤ Fintype.card V)
    (hOut : Fintype.card d ≤ Fintype.card dOut)
    (h : ∃ θ : NetParams d V dOut (LayerWts κ), Module.finrank ℝ (NetParams d V dOut (LayerWts κ))
      ≤ funDimWords (residualFam κ χ) θ + (χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ))
    (μ : Measure (NetParams d V dOut (LayerWts κ))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimWords (residualFam κ χ) θ + (χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      = Module.finrank ℝ (NetParams d V dOut (LayerWts κ)) := by
  obtain ⟨θ₀, h₀⟩ := h
  filter_upwards [ae_funDimWords_ge μ (residualFam κ χ)
      (analyticOnNhd_residualFam (fun ℓ => (hsym ℓ).analytic) hχ) θ₀,
    ae_funDimOf_residualFam_of_isolated κ sym χ hχ hV hOut hsym hiso μ] with θ h1 h2
  have h3 := funDimWords_le_funDimOf (residualFam κ χ) θ
  omega

end Tail

/-- **Theorem 10 for abstract layers.** Let every layer have at least `sym ℓ` symmetries and be
isolated up to `sym ℓ` symmetries, as in `ae_funDimOf_residualFam_of_isolated`, and let the first
layer have the property `ReadsWords`. If the vocabulary is large enough, with one bound for all
readouts, then at almost all weights the functional dimension on one-hot inputs is the number of
parameters minus `dim 𝔤` minus the layer symmetries. -/
theorem exists_ae_funDimWords_residualFam [Nonempty T] (κ : Fin (L + 1) → LayerSpec T d)
    (sym : Fin (L + 1) → ℕ) (χ : HiddenNorm (L + 1)) (hχ : χ.Pos)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (hiso : ∀ ℓ, Isolated (κ ℓ) (sym ℓ))
    (h0 : ReadsWords (κ 0)) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
        ∀ (μ : Measure (NetParams d V dOut (LayerWts κ))) [μ.IsAddHaarMeasure],
          ∀ᵐ θ ∂μ, funDimWords (residualFam κ χ) θ + (χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
            = Module.finrank ℝ (NetParams d V dOut (LayerWts κ)) := by
  -- the bounds on the vocabulary for `d` and for `d + 1` outputs
  have hd : Fintype.card d ≤ Fintype.card (Option d) := by
    rw [Fintype.card_option]
    exact Nat.le_succ _
  obtain ⟨n₁, hn₁⟩ := exists_words_ge_nwk κ sym χ hχ hsym hiso h0 d le_rfl
  obtain ⟨n₂, hn₂⟩ := exists_words_ge_nwk κ sym χ hχ hsym hiso h0 (Option d) hd
  refine ⟨max (Fintype.card d) (max n₁ n₂), fun V _ _ hV dOut _ hOut μ _ => ?_⟩
  have hV0 : Fintype.card d ≤ Fintype.card V := (le_max_left _ _).trans hV
  have hV1 : n₁ ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_right _ _)).trans hV
  have hV2 : n₂ ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_right _ _)).trans hV
  -- one bound for all readouts
  exact ae_funDimWords_readout (residualRead_nwk κ χ)
    (analyticOnNhd_residualRead_nwk (fun ℓ => (hsym ℓ).analytic) hχ)
    (fun μ _ => ae_words_eq_nwk κ sym χ hχ hsym hiso hV0 le_rfl (hn₁ V hV1) μ)
    (fun μ _ => ae_words_eq_nwk κ sym χ hχ hsym hiso hV0 hd (hn₂ V hV2) μ) hOut μ

end LinearHybrid
