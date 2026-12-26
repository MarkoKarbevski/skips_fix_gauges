import HyperLatent.Layers.Kinds
import HyperLatent.Manifold.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The change of basis of a network (equation (2))

Paper, Section 2, (F2): "A residual network keeps one of them […],

  `E ↦ E G`,  `W_read^ℓ ↦ G⁻¹ W_read^ℓ`,  `W_write^ℓ ↦ W_write^ℓ G`,  `D ↦ G⁻¹ D`,   (2)

with the same `G` for all layers, and `G` orthogonal under pre-RMSNorm." In an MLA layer the reads
are `[W_DKV | W_DQ | W_KR]`, and without query compression "the matrices `W_UQ,i` and `W_QR,i` now
multiply `v`, so they belong to `W_read`" (Appendix A). Section 4.2, for mHC: "The change of basis
of the whole network is (2) with an orthogonal `G`, together with `φ ↦ (I_n ⊗ G^⊤) φ` for all `φ`."

* `HiddenNorm.Passes`: the matrices `G` of (2), invertible or orthogonal.
* `LayerKind.changeBasis`: the map (2) on the weights of one layer; `LayerKind.out_changeBasis`: the
  layer then maps `v G` to `𝓛(v) G`.
* `residualFam_changeBasis`, `staticFam_changeBasis`, `mhcFam_changeBasis`: the change of basis
  preserves the functions of the residual network, of static hyper-connections (whose connections
  stay) and of mHC.
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise Kronecker

/-- **The changes of basis of a network:** invertible matrices without normalization, orthogonal
ones under pre-RMSNorm. -/
def HiddenNorm.Passes {L : ℕ} {m : Type*} [Fintype m] [DecidableEq m] :
    HiddenNorm L → Matrix m m ℝ → Prop
  | .none, G => IsUnit G.det
  | .rms _, G => G ∈ Matrix.orthogonalGroup m ℝ

/-- They pass the normalization of every hidden state. -/
theorem HiddenNorm.Passes.get {L : ℕ} {m : Type*} [Fintype m] [DecidableEq m] {χ : HiddenNorm L}
    {G : Matrix m m ℝ} (hG : χ.Passes G) (ℓ : Fin (L + 1)) : (χ ℓ).Passes G := by
  cases χ <;> exact hG

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut]
  {n L : ℕ}

/-! ### One layer -/

/-- **The change of basis (2) on the weights of a layer:** `W_read ↦ G⁻¹ W_read` and
`W_write ↦ W_write G`. The reads are `W_Q,i`, `W_K,i`, `W_V,i` in an attention layer, the columns
`g_j` and `e_j` in an MLP layer, `W_DKV`, `W_DQ`, `W_KR` in an MLA layer, and `W_DKV`, `W_KR`,
`W_Q,i`, `W_QR,i` in an MLA layer without query compression. -/
noncomputable def LayerKind.changeBasis (G : Matrix d d ℝ) :
    (κ : LayerKind T) → (κ.spec d).Wt → (κ.spec d).Wt
  | attention _sees _H _dh _K _b _Rot => fun q =>
      ((fun i => G⁻¹ * q.1.1 i, fun i => G⁻¹ * q.1.2.1 i, fun i => G⁻¹ * q.1.2.2 i), q.2 * G)
  | tanh hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => (G⁻¹ * q.1, q.2 * G)
  | gelu hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => (G⁻¹ * q.1, q.2 * G)
  | swiglu _hid => fun q => ((G⁻¹ * q.1.1, G⁻¹ * q.1.2), q.2 * G)
  | geglu _hid => fun q => ((G⁻¹ * q.1.1, G⁻¹ * q.1.2), q.2 * G)
  | mla _sees _H _dh _dc _dq _dR _K _Rot _ν _ν' => fun q =>
      ((G⁻¹ * MlaIn.DKV q.1, G⁻¹ * MlaIn.DQ q.1, G⁻¹ * MlaIn.KR q.1, MlaIn.UQ q.1, MlaIn.UK q.1,
        MlaIn.UV q.1, MlaIn.QR q.1), q.2 * G)
  | mlaDirect _sees _H _dh _dc _dR _K _Rot _ν => fun q =>
      ((G⁻¹ * DirectIn.DKV q.1, G⁻¹ * DirectIn.KR q.1, fun i => G⁻¹ * DirectIn.Q q.1 i,
        DirectIn.UK q.1, DirectIn.UV q.1, fun i => G⁻¹ * DirectIn.QR q.1 i), q.2 * G)

omit [Fintype T] in
/-- Helper: `(v G) (G⁻¹ W) = v W` for an invertible `G`. -/
private theorem mul_mul_inv_mul_cob {G : Matrix d d ℝ} (hG : IsUnit G.det) {m : Type}
    (v : Matrix T d ℝ) (W : Matrix d m ℝ) : v * G * (G⁻¹ * W) = v * W := by
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left G W hG]

omit [Fintype T] [DecidableEq d] in
/-- Helper: if the map `f` of a layer has the same value at the new inner weights `R'` and the input
`v G`, then the write `W G` gives the factor `G`. -/
private theorem out_eq_mul_cob (s : LayerSpec T d) {G : Matrix d d ℝ} {R R' : s.In}
    (W : Matrix s.w d ℝ) {v : Matrix T d ℝ} (h : s.f R' (v * G) = s.f R v) :
    s.out (R', W * G) (v * G) = s.out (R, W) v * G := by
  show s.f R' (v * G) * (W * G) = s.f R v * W * G
  rw [h, Matrix.mul_assoc]

/-- **A layer in the new basis:** `𝓛(v G) = 𝓛(v) G`. -/
theorem LayerKind.out_changeBasis (κ : LayerKind T) {G : Matrix d d ℝ} (hG : IsUnit G.det)
    (q : (κ.spec d).Wt) (v : Matrix T d ℝ) :
    (κ.spec d).out (κ.changeBasis G q) (v * G) = (κ.spec d).out q v * G := by
  -- every read enters only through `v W_read`, which is `(v G) (G⁻¹ W_read)`
  have hc : ∀ {m : Type} (W : Matrix d m ℝ), v * G * (G⁻¹ * W) = v * W :=
    fun W => mul_mul_inv_mul_cob hG v W
  cases κ with
  | attention sees H dh K b Rot =>
    refine out_eq_mul_cob (attentionLayer d sees H dh K b) (R := q.1) q.2 ?_
    simp only [attentionLayer, attentionMap, hc]
  | tanh hid =>
    refine out_eq_mul_cob (mlpLayer T d Real.tanh hid) (R := q.1) q.2 ?_
    simp only [mlpLayer, hc]
  | gelu hid =>
    refine out_eq_mul_cob (mlpLayer T d Skips.gelu hid) (R := q.1) q.2 ?_
    simp only [mlpLayer, hc]
  | swiglu hid =>
    refine out_eq_mul_cob (gatedLayer T d Skips.silu hid) (R := q.1) q.2 ?_
    simp only [gatedLayer, hc]
  | geglu hid =>
    refine out_eq_mul_cob (gatedLayer T d Skips.gelu hid) (R := q.1) q.2 ?_
    simp only [gatedLayer, hc]
  | mla sees H dh dc dq dR K Rot ν ν' =>
    refine out_eq_mul_cob (mlaSpec d sees H dh dc dq dR K ν ν') (R := q.1) q.2 ?_
    simp only [mlaSpec, mlaMap, mlaScores, hc]
  | mlaDirect sees H dh dc dR K Rot ν =>
    refine out_eq_mul_cob (directSpec d sees H dh dc dR K ν) (R := q.1) q.2 ?_
    simp only [directSpec, directMap, directScores, hc]

/-! ### Residual networks and static hyper-connections -/

omit [Fintype T] in
/-- The normalizations of the hidden states in the new basis: `χ(h G) = χ(h) G`. -/
private theorem map_mul_cob {χ : HiddenNorm L} {G : Matrix d d ℝ} (hG : χ.Passes G)
    (ℓ : Fin (L + 1)) (h : Matrix T d ℝ) : χ.map ℓ (h * G) = χ.map ℓ h * G :=
  Normalization.map_mul (hG.get ℓ) h

/-- A change of basis of a network is invertible. -/
private theorem isUnit_det_cob {χ : HiddenNorm L} {G : Matrix d d ℝ} (hG : χ.Passes G) :
    IsUnit G.det :=
  (hG.get 0).isUnit_det

omit [Fintype T] [DecidableEq d] in
/-- **The hidden states of a residual network in the new basis** are `h_ℓ G`. -/
private theorem residualHidden_cob {Lyr Lyr' : Fin L → Matrix T d ℝ → Matrix T d ℝ}
    {χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ} {G : Matrix d d ℝ}
    (hL : ∀ ℓ v, Lyr' ℓ (v * G) = Lyr ℓ v * G) (hχ : ∀ ℓ h, χ ℓ (h * G) = χ ℓ h * G)
    (u : Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    residualHidden Lyr' χ (u * G) ℓ = residualHidden Lyr χ u ℓ * G := by
  induction ℓ using Fin.induction with
  | zero => rfl
  | succ ℓ ih => rw [residualHidden_succ, residualHidden_succ, ih, hχ, hL, Matrix.add_mul]

omit [Fintype T] [Fintype dOut] in
/-- **Equation (2) for a residual network** with any layers that satisfy `𝓛'(v G) = 𝓛(v) G`. -/
private theorem residualEval_cob {Lyr Lyr' : Fin L → Matrix T d ℝ → Matrix T d ℝ}
    {χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ} {G : Matrix d d ℝ} (hG : IsUnit G.det)
    (hL : ∀ ℓ v, Lyr' ℓ (v * G) = Lyr ℓ v * G) (hχ : ∀ ℓ h, χ ℓ (h * G) = χ ℓ h * G)
    (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) :
    residualEval Lyr' χ (E * G) (G⁻¹ * D) x = residualEval Lyr χ E D x := by
  unfold residualEval
  -- the last hidden state gets the factor `G`, which cancels in the readout
  rw [← Matrix.mul_assoc x, residualHidden_cob hL hχ, hχ, mul_mul_inv_mul_cob hG]

omit [Fintype T] [DecidableEq d] in
/-- The combination `a h` of the streams in the new basis: `a (h G) = (a h) G`. -/
private theorem read_mul_cob (c : Connections T n) (h : Fin n → Matrix T d ℝ)
    (G : Matrix d d ℝ) : c.read (fun i => h i * G) = c.read h * G := by
  ext t k
  simp only [Connections.read, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

omit [Fintype T] [DecidableEq d] in
/-- The step of the streams in the new basis: `A (h G) + b (o G) = (A h + b o) G`. -/
private theorem step_mul_cob (c : Connections T n) (h : Fin n → Matrix T d ℝ)
    (o : Matrix T d ℝ) (G : Matrix d d ℝ) :
    c.step (fun i => h i * G) (o * G) = fun i => c.step h o i * G := by
  funext i
  ext t k
  simp only [Connections.step, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    add_mul, Finset.sum_add_distrib, mul_assoc]
  rw [Finset.sum_comm]

omit [Fintype T] [DecidableEq d] in
/-- **The hidden states of a network with `n` streams in the new basis** are `h_ℓ G`, if the
connections at `h G` in the new network are those at `h` in the old one. -/
private theorem streamHidden_cob {Lyr Lyr' : Fin L → Matrix T d ℝ → Matrix T d ℝ}
    {χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ}
    {conn conn' : Fin L → (Fin n → Matrix T d ℝ) → Connections T n} {G : Matrix d d ℝ}
    (hL : ∀ ℓ v, Lyr' ℓ (v * G) = Lyr ℓ v * G) (hχ : ∀ ℓ h, χ ℓ (h * G) = χ ℓ h * G)
    (hC : ∀ ℓ h, conn' ℓ (fun i => h i * G) = conn ℓ h) (u : Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    streamHidden Lyr' χ conn' (u * G) ℓ = fun i => streamHidden Lyr χ conn u ℓ i * G := by
  induction ℓ using Fin.induction with
  | zero => rfl
  | succ ℓ ih =>
    rw [streamHidden_succ, streamHidden_succ, ih, hC, read_mul_cob, hχ, hL, step_mul_cob]

omit [Fintype T] [Fintype dOut] in
/-- **Equation (2) for a network with `n` streams** and any connections that are the same in the new
basis: the change of basis preserves the function. -/
private theorem streamEval_cob {Lyr Lyr' : Fin L → Matrix T d ℝ → Matrix T d ℝ}
    {χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ}
    {conn conn' : Fin L → (Fin n → Matrix T d ℝ) → Connections T n} {G : Matrix d d ℝ}
    (hG : IsUnit G.det) (hL : ∀ ℓ v, Lyr' ℓ (v * G) = Lyr ℓ v * G)
    (hχ : ∀ ℓ h, χ ℓ (h * G) = χ ℓ h * G) (hC : ∀ ℓ h, conn' ℓ (fun i => h i * G) = conn ℓ h)
    (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) :
    streamEval Lyr' χ conn' (E * G) (G⁻¹ * D) x = streamEval Lyr χ conn E D x := by
  unfold streamEval
  -- the sum of the last streams gets the factor `G`, which cancels in the readout
  rw [← Matrix.mul_assoc x, streamHidden_cob hL hχ hC, ← Matrix.sum_mul, hχ,
    mul_mul_inv_mul_cob hG]

set_option linter.unusedSectionVars false in
/-- **Equation (2):** the change of basis preserves the function of a residual network. -/
theorem residualFam_changeBasis (κ : Fin L → LayerKind T) (χ : HiddenNorm L) {G : Matrix d d ℝ}
    (hG : χ.Passes G) (θ : NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))
    (x : Matrix T dIn ℝ) :
    residualFam (fun ℓ => (κ ℓ).spec d) χ
        ((θ.1 * G, fun ℓ => (κ ℓ).changeBasis G (θ.2.1 ℓ), G⁻¹ * θ.2.2) :
          NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d)) x
      = residualFam (fun ℓ => (κ ℓ).spec d) χ θ x := by
  have hdet := isUnit_det_cob hG
  exact residualEval_cob hdet (fun ℓ v => (κ ℓ).out_changeBasis hdet (θ.2.1 ℓ) v) (map_mul_cob hG)
    θ.1 θ.2.2 x

set_option linter.unusedSectionVars false in
/-- **Equation (2) for static hyper-connections:** the change of basis preserves the function, and
the connections stay. -/
theorem staticFam_changeBasis (κ : Fin L → LayerKind T) (χ : HiddenNorm L) {G : Matrix d d ℝ}
    (hG : χ.Passes G)
    (θ : NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L))
    (x : Matrix T dIn ℝ) :
    staticFam (fun ℓ => (κ ℓ).spec d) χ n
        ((θ.1 * G, (fun ℓ => (κ ℓ).changeBasis G (θ.2.1.1 ℓ), θ.2.1.2), G⁻¹ * θ.2.2) :
          NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L)) x
      = staticFam (fun ℓ => (κ ℓ).spec d) χ n θ x := by
  have hdet := isUnit_det_cob hG
  exact streamEval_cob hdet (fun ℓ v => (κ ℓ).out_changeBasis hdet (θ.2.1.1 ℓ) v) (map_mul_cob hG)
    (fun _ _ => rfl) θ.1 θ.2.2 x

/-! ### mHC -/

/-- **The change of basis of the connection parameters of mHC:** `φ ↦ (I_n ⊗ G^⊤) φ` for all `φ`;
the biases and the scales stay. -/
noncomputable def GateIn.changeBasis (G : Matrix d d ℝ) (g : GateIn n d) : GateIn n d :=
  ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Gᵀ) * g.1.1, g.1.2),
    (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Gᵀ) * g.2.1.1, g.2.1.2),
    (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Gᵀ) * g.2.2.1, g.2.2.2))

omit [Fintype T] [DecidableEq d] in
/-- The `n` streams of a token, written one after the other, in the new basis: `h (I_n ⊗ G)`. -/
private theorem stackRows_mul_cob (h : Fin n → Matrix T d ℝ) (G : Matrix d d ℝ) :
    stackRows (fun i => h i * G) = stackRows h * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ G) := by
  ext t ⟨i, c⟩
  simp only [stackRows, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  -- only the block of the stream `i` stays
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `(I_n ⊗ G) (I_n ⊗ G^⊤) = I` for an orthogonal `G`. -/
private theorem kronecker_mul_transpose_cob {G : Matrix d d ℝ}
    (hG : G ∈ Matrix.orthogonalGroup d ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ G) * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Gᵀ) = 1 := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, (Matrix.mem_orthogonalGroup_iff d ℝ).1 hG,
    Matrix.one_kronecker_one]

/-- The matrix `I_n ⊗ G` is orthogonal if `G` is. -/
private theorem kronecker_mem_orthogonal_cob {G : Matrix d d ℝ}
    (hG : G ∈ Matrix.orthogonalGroup d ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ G) ∈ Matrix.orthogonalGroup (Fin n × d) ℝ := by
  have ht : ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ G)ᵀ = (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Gᵀ := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  exact (Matrix.mem_orthogonalGroup_iff _ ℝ).2 (ht ▸ kronecker_mul_transpose_cob hG)

omit [Fintype T] in
/-- The logits of the gates are the same in the new basis: `ĥ (I_n ⊗ G) (I_n ⊗ G^⊤) φ = ĥ φ`. -/
private theorem gateState_mul_cob (ε : ℝ) {G : Matrix d d ℝ}
    (hG : G ∈ Matrix.orthogonalGroup d ℝ) (h : Fin n → Matrix T d ℝ) {m : Type}
    (φ : Matrix (Fin n × d) m ℝ) :
    gateState ε (fun i => h i * G) * (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Gᵀ) * φ)
      = gateState ε h * φ := by
  unfold gateState
  rw [stackRows_mul_cob, Skips.rmsNorm_mul_orthogonal ε (kronecker_mem_orthogonal_cob hG),
    Matrix.mul_assoc, ← Matrix.mul_assoc _ _ φ, kronecker_mul_transpose_cob hG, Matrix.one_mul]

set_option linter.unusedSectionVars false in
/-- The connections (7) are the same in the new basis: an orthogonal `G` passes the RMSNorm of `ĥ`,
which it turns into `ĥ (I_n ⊗ G)`. -/
theorem mhcConn_changeBasis (ε : ℝ) {G : Matrix d d ℝ} (hG : G ∈ Matrix.orthogonalGroup d ℝ)
    (g : GateIn n d) (h : Fin n → Matrix T d ℝ) :
    mhcConn ε (GateIn.changeBasis G g) (fun i => h i * G) = mhcConn ε g h := by
  simp only [mhcConn, GateIn.changeBasis, gateState_mul_cob ε hG]

set_option linter.unusedSectionVars false in
/-- **Equation (2) for mHC:** the change of basis with an orthogonal `G`, "together with
`φ ↦ (I_n ⊗ G^⊤) φ` for all `φ`", preserves the function. -/
theorem mhcFam_changeBasis (κ : Fin L → LayerKind T) (χ : HiddenNorm L) (εg : Fin L → ℝ)
    {G : Matrix d d ℝ} (hG : G ∈ Matrix.orthogonalGroup d ℝ)
    (θ : NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))
    (x : Matrix T dIn ℝ) :
    mhcFam (fun ℓ => (κ ℓ).spec d) χ εg n
        ((θ.1 * G, (fun ℓ => (κ ℓ).changeBasis G (θ.2.1.1 ℓ),
            fun ℓ => GateIn.changeBasis G (θ.2.1.2 ℓ)), G⁻¹ * θ.2.2) :
          NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d))) x
      = mhcFam (fun ℓ => (κ ℓ).spec d) χ εg n θ x := by
  -- an orthogonal `G` passes every normalization of the hidden states
  have hχ : χ.Passes G := by
    cases χ with
    | none => exact Normalization.Passes.isUnit_det (ν := .rms 0) hG
    | rms ε => exact hG
  have hdet := isUnit_det_cob hχ
  exact streamEval_cob hdet (fun ℓ v => (κ ℓ).out_changeBasis hdet (θ.2.1.1 ℓ) v) (map_mul_cob hχ)
    (fun ℓ h => mhcConn_changeBasis (εg ℓ) hG (θ.2.1.2 ℓ) h) θ.1 θ.2.2 x

end HyperLatent
