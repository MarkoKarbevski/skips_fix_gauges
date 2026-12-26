import HyperLatent.Layers.Spec
import HyperLatent.Static.Dense
import HyperLatent.Static.ConnectionDim
import HyperLatent.Basic.Normalization
import HyperLatent.General.Families
import SkipsLean.Depth.SuffixRMS

/-!
# The networks as families of functions of their parameters

Paper, Section 2 (equation (1)), Section 4.1 (equation (5)) and Appendix C.4. The parameters of all
the networks have the same form `(E, m, D)`: the embedding, a middle part `m`, and the readout
(`NetParams`). The middle part is
* the weights of the layers for the residual network (`residualFam`);
* the weights of the layers and the connections `(a_ℓ, A_ℓ, b_ℓ)_ℓ` for static hyper-connections
  (`staticFam`), "the `n² + 2n` numbers in `a_ℓ`, `A_ℓ` and `b_ℓ` are parameters", the same for
  every token;
* the weights of the layers and the family `C = (C_kj)` for the dense network (`denseFam`).

`χ : HiddenNorm L` are the normalizations of the hidden states: the identity, or in a pre-RMSNorm
network an RMSNorm for every layer and for the readout, each with its own constant.

All of them are analytic in the parameters, for every input (`analyticOnNhd_residualFam`,
`analyticOnNhd_staticFam`, `analyticOnNhd_denseFam`), if the layers are analytic in their weights
and their input together.

The space `NetParams` has the norm of a product, and its measurable sets are the Borel sets, so
"almost all weights" is `∀ᵐ θ ∂μ` for an additive Haar measure `μ`, as in the authors' library.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]
variable {n L : ℕ}

/-- **The parameters of a network:** the embedding `E`, the middle part, and the readout `D`. -/
def NetParams (d dIn dOut Mid : Type) : Type := Matrix dIn d ℝ × Mid × Matrix d dOut ℝ

section Instances

variable {Mid : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]

noncomputable instance : NormedAddCommGroup (NetParams d dIn dOut Mid) :=
  inferInstanceAs (NormedAddCommGroup (Matrix dIn d ℝ × Mid × Matrix d dOut ℝ))

noncomputable instance : NormedSpace ℝ (NetParams d dIn dOut Mid) :=
  inferInstanceAs (NormedSpace ℝ (Matrix dIn d ℝ × Mid × Matrix d dOut ℝ))

instance [FiniteDimensional ℝ Mid] : FiniteDimensional ℝ (NetParams d dIn dOut Mid) :=
  inferInstanceAs (FiniteDimensional ℝ (Matrix dIn d ℝ × Mid × Matrix d dOut ℝ))

noncomputable instance : MeasurableSpace (NetParams d dIn dOut Mid) := borel _

instance : BorelSpace (NetParams d dIn dOut Mid) := ⟨rfl⟩

end Instances

/-- The weights of all layers of a network. -/
abbrev LayerWts (κ : Fin L → LayerSpec T d) : Type := ∀ ℓ, (κ ℓ).Wt

/-- The maps of the layers at the weights `w`. -/
def lyr (κ : Fin L → LayerSpec T d) (w : LayerWts κ) : Fin L → Matrix T d ℝ → Matrix T d ℝ :=
  fun ℓ => (κ ℓ).out (w ℓ)

/-- **The residual network (1)** as a family of functions of its parameters. -/
noncomputable def residualFam (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (θ : NetParams d dIn dOut (LayerWts κ)) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  residualEval (lyr κ θ.2.1) χ.map θ.1 θ.2.2 x

/-- The connections of static hyper-connections with `n` streams in all `L` layers: the read
weights, the mixing matrices and the write weights. -/
abbrev StaticConn (n L : ℕ) : Type :=
  (Fin L → Fin n → ℝ) × (Fin L → Matrix (Fin n) (Fin n) ℝ) × (Fin L → Fin n → ℝ)

/-- **The network (5) with static hyper-connections** as a family of functions of its parameters. -/
noncomputable def staticFam (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (n : ℕ)
    (θ : NetParams d dIn dOut (LayerWts κ × StaticConn n L)) (x : Matrix T dIn ℝ) :
    Matrix T dOut ℝ :=
  staticEval (lyr κ θ.2.1.1) χ.map θ.2.1.2.1 θ.2.1.2.2.1 θ.2.1.2.2.2 θ.1 θ.2.2 x

/-- The matrix with the entries `C_kj` of a family in the places `j ≤ k`, and `0` elsewhere. -/
def connExtend (C : ConnIdx L → ℝ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  Matrix.of fun k j => if h : j ≤ k then C ⟨(k, j), h⟩ else 0

/-- **The dense network** of Appendix C.4 as a family of functions of its parameters. -/
noncomputable def denseFam (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (θ : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ))) (x : Matrix T dIn ℝ) :
    Matrix T dOut ℝ :=
  denseEval (lyr κ θ.2.1.1) χ.map (connExtend θ.2.1.2) θ.1 θ.2.2 x

/-- The family `C_kj = a_k A_{k-1} ⋯ A_{j+1} b_j` of static hyper-connections, equation (13). -/
def staticConnFamily (c : StaticConn n L) : ConnIdx L → ℝ :=
  fun q => connMatrix c.1 c.2.1 c.2.2 q.1.1 q.1.2

/-- The entries of a family in the places `j ≤ k`. -/
private theorem connExtend_apply_fam (C : ConnIdx L → ℝ) {k j : Fin (L + 1)} (h : j ≤ k) :
    connExtend C k j = C ⟨(k, j), h⟩ := by
  rw [connExtend, Matrix.of_apply, dite_eq_left h]

omit [Fintype T] [Fintype dOut] in
/-- **Equation (13) for the families:** "the function depends on the connections only through the
family `C`". -/
theorem staticFam_eq_denseFam (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (θ : NetParams d dIn dOut (LayerWts κ × StaticConn n L)) (x : Matrix T dIn ℝ) :
    staticFam κ χ n θ x
      = denseFam κ χ ((θ.1, (θ.2.1.1, staticConnFamily θ.2.1.2), θ.2.2) :
          NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ))) x := by
  unfold staticFam denseFam
  rw [staticEval_eq_denseEval]
  -- the family has the entries of the connection matrix in the places `j ≤ k`
  exact denseEval_congr _ _ (fun k j h =>
    (connExtend_apply_fam (staticConnFamily θ.2.1.2) h).symm) _ _ _

omit [Fintype T] [Fintype dOut] in
/-- With all `C_kj = 1` the dense network is the residual network. -/
theorem denseFam_one (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (θ : NetParams d dIn dOut (LayerWts κ)) (x : Matrix T dIn ℝ) :
    denseFam κ χ ((θ.1, (θ.2.1, 1), θ.2.2) :
        NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ))) x = residualFam κ χ θ x := by
  unfold residualFam denseFam
  rw [← denseEval_one]
  exact denseEval_congr _ _ (fun k j h => connExtend_apply_fam _ h) _ _ _

section Analytic

/-! ### The families are analytic in their parameters -/

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Both normalizations are analytic. -/
theorem Normalization.analyticOnNhd_map {ν : Normalization} (hν : ν.Pos) :
    AnalyticOnNhd ℝ (ν.map : Matrix T d ℝ → Matrix T d ℝ) Set.univ := by
  cases ν with
  | none => exact analyticOnNhd_id
  | rms ε => exact Skips.analyticOnNhd_rmsNorm hν

/-- **`Dν(h)[h Y] = ν(h) Y` for `Y ∈ 𝔤`:** the changes of basis that pass the normalization, to
first order. For RMSNorm every row of `h Y` is orthogonal to that of `h`, as `Y` is
antisymmetric. -/
theorem Normalization.fderiv_map_mul_of_mem_lie {ν : Normalization} (hν : ν.Pos)
    (h : Matrix T d ℝ) {Y : Matrix d d ℝ} (hY : Y ∈ ν.lie d) :
    fderiv ℝ (ν.map : Matrix T d ℝ → Matrix T d ℝ) h (h * Y) = ν.map h * Y := by
  classical
  cases ν with
  | none =>
    have e : fderiv ℝ (fun h : Matrix T d ℝ => h) h = ContinuousLinearMap.id ℝ _ := fderiv_fun_id
    exact DFunLike.congr_fun e (h * Y)
  | rms ε =>
    have hYt : Yᵀ = -Y := hY
    refine (Skips.fderiv_rmsNorm_apply hν h (h * Y)).trans ?_
    funext t
    -- `⟨h_t, h_t Y⟩ = 0`
    have h0 : h t ⬝ᵥ (h * Y) t = 0 := by
      have e1 : (h * Y) t = h t ᵥ* Y := Matrix.mul_apply_eq_vecMul h Y t
      have e2 : h t ⬝ᵥ (h t ᵥ* Y) = -(h t ⬝ᵥ (h t ᵥ* Y)) := by
        conv_lhs => rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hYt,
          Matrix.vecMul_neg, dotProduct_neg]
      rw [e1]
      linarith
    show _ • (h * Y) t - ((h t ⬝ᵥ (h * Y) t) / _ * _) • h t = Skips.rmsRow ε (h t) ᵥ* Y
    rw [h0, zero_div, zero_mul, zero_smul, sub_zero, Skips.rmsRow, smul_vecMul,
      Matrix.mul_apply_eq_vecMul]

section Coordinates

variable {Mid : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]

/-- The embedding is an analytic function of the parameters. -/
theorem analyticOnNhd_netE :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut Mid => θ.1) Set.univ :=
  (analyticOnNhd_fst :
    AnalyticOnNhd ℝ (fun p : Matrix dIn d ℝ × (Mid × Matrix d dOut ℝ) => p.1) Set.univ)

/-- The middle part is an analytic function of the parameters. -/
theorem analyticOnNhd_netMid :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut Mid => θ.2.1) Set.univ :=
  (analyticOnNhd_fst.comp analyticOnNhd_snd (Set.mapsTo_univ _ _) :
    AnalyticOnNhd ℝ (fun p : Matrix dIn d ℝ × (Mid × Matrix d dOut ℝ) => p.2.1) Set.univ)

/-- The readout is an analytic function of the parameters. -/
theorem analyticOnNhd_netD :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut Mid => θ.2.2) Set.univ :=
  (analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _) :
    AnalyticOnNhd ℝ (fun p : Matrix dIn d ℝ × (Mid × Matrix d dOut ℝ) => p.2.2) Set.univ)

end Coordinates

/-- **The outputs of the layers of the dense network** are analytic in the parameters, if the
weights `w`, the connections `C` and the input `u` depend analytically on them. -/
theorem analyticOnNhd_denseOut {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {w : P → LayerWts κ}
    (hw : ∀ ℓ, AnalyticOnNhd ℝ (fun θ => w θ ℓ) Set.univ)
    {C : P → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (hC : ∀ k j, AnalyticOnNhd ℝ (fun θ => C θ k j) Set.univ)
    {u : P → Matrix T d ℝ} (hu : AnalyticOnNhd ℝ u Set.univ) (ℓ j : Fin (L + 1)) :
    AnalyticOnNhd ℝ (fun θ => denseOut (lyr κ (w θ)) χ.map (C θ) (u θ) ℓ j) Set.univ := by
  induction ℓ using Fin.induction generalizing j with
  | zero =>
    -- only `o_0 = u` is known
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [denseOut_zero_dns, Function.update_self]
      exact hu
    · simp only [denseOut_zero_dns, Function.update_of_ne hj]
      exact analyticOnNhd_const
  | succ ℓ ih =>
    rcases eq_or_ne j ℓ.succ with rfl | hj
    · -- the new output: the layer reads an analytic combination of the older outputs
      simp only [denseOut_succ_dns, Function.update_self]
      have hread : AnalyticOnNhd ℝ (fun θ => connRead (C θ)
          (denseOut (lyr κ (w θ)) χ.map (C θ) (u θ) ℓ.castSucc) ℓ.castSucc) Set.univ :=
        Finset.analyticOnNhd_fun_sum _ fun i _ => (hC _ i).smul (ih i)
      have hin := (Normalization.analyticOnNhd_map (hχ ℓ.castSucc)).comp hread
        (Set.mapsTo_univ _ _)
      have hc := (hκ ℓ).comp ((hw ℓ).prod hin) (Set.mapsTo_univ _ _)
      exact hc
    · simp only [denseOut_succ_dns, Function.update_of_ne hj]
      exact ih j

/-- A weighted sum of the outputs of the layers is analytic, where the weights are. -/
private theorem analyticOnNhd_connRead_fam {C : P → Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    (hC : ∀ k j, AnalyticOnNhd ℝ (fun θ => C θ k j) Set.univ)
    {o : P → Fin (L + 1) → Matrix T d ℝ} (ho : ∀ j, AnalyticOnNhd ℝ (fun θ => o θ j) Set.univ)
    (k : Fin (L + 1)) : AnalyticOnNhd ℝ (fun θ => connRead (C θ) (o θ) k) Set.univ :=
  Finset.analyticOnNhd_fun_sum _ fun i _ => (hC k i).smul (ho i)

/-- **The dense network is analytic in its parameters,** for every input. -/
theorem analyticOnNhd_denseFam {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (x : Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) =>
      denseFam κ χ θ x) Set.univ := by
  -- the coordinates of the parameters
  have hw : ∀ ℓ, AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) =>
      θ.2.1.1 ℓ) Set.univ := fun ℓ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (κ ℓ).Wt) ℓ).analyticOnNhd _).comp
      (analyticOnNhd_fst.comp analyticOnNhd_netMid (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
  have hC : ∀ k j, AnalyticOnNhd ℝ
      (fun θ : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) =>
        connExtend θ.2.1.2 k j) Set.univ := by
    intro k j
    by_cases h : j ≤ k
    · simp only [connExtend_apply_fam _ h]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ConnIdx L => ℝ)
        ⟨(k, j), h⟩).analyticOnNhd _).comp
          (analyticOnNhd_snd.comp analyticOnNhd_netMid (Set.mapsTo_univ _ _))
          (Set.mapsTo_univ _ _)
    · simp only [connExtend, Matrix.of_apply, dite_eq_right h]
      exact analyticOnNhd_const
  have hu : AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) =>
      x * θ.1) Set.univ := Skips.analyticOnNhd_matrix_mul analyticOnNhd_const analyticOnNhd_netE
  -- the readout reads an analytic combination of the outputs
  have hread := analyticOnNhd_connRead_fam hC
    (fun j => analyticOnNhd_denseOut hκ hχ hw hC hu (Fin.last L) j) (Fin.last L)
  exact Skips.analyticOnNhd_matrix_mul
    ((Normalization.analyticOnNhd_map (hχ (Fin.last L))).comp hread (Set.mapsTo_univ _ _))
    analyticOnNhd_netD

/-- **The hidden states of the residual network** are analytic in its parameters. -/
theorem analyticOnNhd_residualHidden {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (x : Matrix T dIn ℝ) (ℓ : Fin (L + 1)) :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ) =>
      residualHidden (lyr κ θ.2.1) χ.map (x * θ.1) ℓ) Set.univ := by
  have hw : ∀ ℓ, AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ) => θ.2.1 ℓ)
      Set.univ := fun ℓ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (κ ℓ).Wt) ℓ).analyticOnNhd _).comp
      analyticOnNhd_netMid (Set.mapsTo_univ _ _)
  induction ℓ using Fin.induction with
  | zero => exact Skips.analyticOnNhd_matrix_mul analyticOnNhd_const analyticOnNhd_netE
  | succ ℓ ih =>
    simp only [residualHidden_succ]
    have hin := (Normalization.analyticOnNhd_map (hχ ℓ.castSucc)).comp ih (Set.mapsTo_univ _ _)
    have hc := (hκ ℓ).comp ((hw ℓ).prod hin) (Set.mapsTo_univ _ _)
    exact ih.add hc

/-- **The residual network is analytic in its parameters,** for every input. -/
theorem analyticOnNhd_residualFam {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (x : Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ) => residualFam κ χ θ x)
      Set.univ :=
  Skips.analyticOnNhd_matrix_mul ((Normalization.analyticOnNhd_map (hχ (Fin.last L))).comp
    (analyticOnNhd_residualHidden hκ hχ x (Fin.last L)) (Set.mapsTo_univ _ _))
    analyticOnNhd_netD

/-- **The family `C` of static hyper-connections** is analytic in the connections; its entries are
polynomials. -/
private theorem analyticOnNhd_staticConnFamily_fam :
    AnalyticOnNhd ℝ (staticConnFamily : StaticConn n L → ConnIdx L → ℝ) Set.univ := by
  -- the entries of the connections
  have ha : ∀ ℓ i, AnalyticOnNhd ℝ (fun c : StaticConn n L => c.1 ℓ i) Set.univ := fun ℓ i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => Fin n → ℝ) ℓ)).analyticOnNhd _
      |>.comp analyticOnNhd_fst (Set.mapsTo_univ _ _)
  have hb : ∀ ℓ i, AnalyticOnNhd ℝ (fun c : StaticConn n L => c.2.2 ℓ i) Set.univ := fun ℓ i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => Fin n → ℝ) ℓ)).analyticOnNhd _
      |>.comp (analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _))
        (Set.mapsTo_univ _ _)
  have hA : ∀ ℓ i j, AnalyticOnNhd ℝ (fun c : StaticConn n L => c.2.1 ℓ i j) Set.univ := by
    intro ℓ i j
    have h1 : AnalyticOnNhd ℝ (fun c : StaticConn n L => c.2.1) Set.univ :=
      analyticOnNhd_fst.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
    have h2 : AnalyticOnNhd ℝ (fun A : Fin L → Matrix (Fin n) (Fin n) ℝ => A ℓ i j) Set.univ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => Fin n → Fin n → ℝ)
            ℓ))).analyticOnNhd _
    exact h2.comp h1 (Set.mapsTo_univ _ _)
  -- the products of the mixing matrices, one factor at a time
  have hmix : ∀ j k i i', AnalyticOnNhd ℝ (fun c : StaticConn n L => mixing c.2.1 j k i i')
      Set.univ := by
    intro j k
    induction k using Fin.induction with
    | zero => exact fun i i' => analyticOnNhd_const
    | succ ℓ ih =>
      intro i i'
      by_cases h : j ≤ ℓ.castSucc
      · have e : ∀ c : StaticConn n L, mixing c.2.1 j ℓ.succ i i'
            = ∑ l, c.2.1 ℓ i l * mixing c.2.1 j ℓ.castSucc l i' := fun c => by
          simp only [mixing, Fin.induction_succ, ite_eq_left h, Matrix.mul_apply]
        simp only [e]
        exact Finset.analyticOnNhd_fun_sum _ fun l _ => (hA ℓ i l).mul (ih l i')
      · have e : ∀ c : StaticConn n L, mixing c.2.1 j ℓ.succ i i'
            = (1 : Matrix (Fin n) (Fin n) ℝ) i i' := fun c => by
          simp only [mixing, Fin.induction_succ, ite_eq_right h]
        simp only [e]
        exact analyticOnNhd_const
  -- the read weights with the row of the readout, the write weights with the column of `E`
  have hr : ∀ k i, AnalyticOnNhd ℝ (fun c : StaticConn n L => readRows c.1 k i) Set.univ := by
    intro k i
    induction k using Fin.lastCases with
    | last =>
      simp only [readRows, Fin.snoc_last]
      exact analyticOnNhd_const
    | cast ℓ =>
      simp only [readRows, Fin.snoc_castSucc]
      exact ha ℓ i
  have hw : ∀ j i, AnalyticOnNhd ℝ (fun c : StaticConn n L => writeCols c.2.2 j i) Set.univ := by
    intro j i
    induction j using Fin.cases with
    | zero =>
      simp only [writeCols, Fin.cons_zero]
      exact analyticOnNhd_const
    | succ ℓ =>
      simp only [writeCols, Fin.cons_succ]
      exact hb ℓ i
  refine AnalyticOnNhd.pi fun q => ?_
  simp only [staticConnFamily, connMatrix, Matrix.of_apply, dotProduct, Matrix.mulVec]
  exact Finset.analyticOnNhd_fun_sum _ fun i _ => (hr _ i).mul
    (Finset.analyticOnNhd_fun_sum _ fun i' _ => (hmix _ _ i i').mul (hw _ i'))

/-- **The network with static hyper-connections is analytic in its parameters,** for every input. -/
theorem analyticOnNhd_staticFam {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (x : Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ × StaticConn n L) =>
      staticFam κ χ n θ x) Set.univ := by
  -- the network is the dense network at the family of its connections
  have hmid : AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ × StaticConn n L) =>
      (θ.2.1.1, staticConnFamily θ.2.1.2)) Set.univ :=
    (analyticOnNhd_fst.comp analyticOnNhd_netMid (Set.mapsTo_univ _ _)).prod
      (analyticOnNhd_staticConnFamily_fam.comp
        (analyticOnNhd_snd.comp analyticOnNhd_netMid (Set.mapsTo_univ _ _))
        (Set.mapsTo_univ _ _))
  have hθ : AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ × StaticConn n L) =>
      ((θ.1, (θ.2.1.1, staticConnFamily θ.2.1.2), θ.2.2) :
        NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)))) Set.univ :=
    analyticOnNhd_netE.prod (hmid.prod analyticOnNhd_netD)
  have hc := (analyticOnNhd_denseFam hκ hχ x).comp hθ (Set.mapsTo_univ _ _)
  simp only [staticFam_eq_denseFam]
  exact hc

end Analytic

end HyperLatent
