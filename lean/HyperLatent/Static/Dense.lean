import HyperLatent.Static.Telescope

/-!
# The connection matrix and the dense network (equation (13))

Paper, Section 4.1 and Appendix C.2: "Write `a_{L+1} = 𝟏^⊤` and `b_0 = 𝟏`. By (5), layer `k`, and
for `k = L + 1` the readout, read `∑_{j<k} C_kj o_j`, `C_kj = a_k A_{k-1} ⋯ A_{j+1} b_j`
(`0 ≤ j < k ≤ L + 1`), where `o_j` is the output of layer `j` and `o_0 = xE`. So the function
depends on the connections only through the family `C = (C_kj)`." Appendix C.4: "Consider the
network in which layer `k`, and for `k = L + 1` the readout, reads `∑_{j<k} C_kj o_j` with arbitrary
numbers `C_kj`, as in (13). We call it the *dense* network."

The rows and the columns of `C` are numbered by `Fin (L + 1)` here: row `k` is row `k + 1` of the
paper, so layer `ℓ : Fin L` reads row `ℓ.castSucc` and the readout reads row `Fin.last L`, and
`C k j` occurs for `j ≤ k`. The output of layer `ℓ` is `o_{ℓ+1}`, and column `0` belongs to `xE`.

* `denseOut Lyr χ C u ℓ`: the outputs `o_0, …, o_ℓ` that are known at the hidden state `ℓ`, with `0`
  in the other places; `denseEval`: the function of the dense network.
* `connMatrix a A b`: the numbers `C_kj` of static hyper-connections.
* `staticEval_eq_denseEval`: equation (13).
* `denseEval_one`: with all `C_kj = 1` the dense network is the residual network.
-/

namespace HyperLatent

open Matrix

variable {T d dIn dOut : Type} {n L : ℕ} [Fintype d] [Fintype dIn]

/-- What row `k` of the connections reads: `∑_{j ≤ k} C_kj o_j`. -/
def connRead (C : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (o : Fin (L + 1) → Matrix T d ℝ)
    (k : Fin (L + 1)) : Matrix T d ℝ :=
  ∑ j ∈ Finset.univ.filter (· ≤ k), C k j • o j

/-- **The outputs of the dense network** that are known at the hidden state `ℓ`: `o_0 = u` and the
outputs of the layers before it; the other places are `0`. -/
def denseOut (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (C : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (u : Matrix T d ℝ) :
    Fin (L + 1) → Fin (L + 1) → Matrix T d ℝ :=
  Fin.induction (Function.update 0 0 u) fun ℓ o =>
    Function.update o ℓ.succ (Lyr ℓ (χ ℓ.castSucc (connRead C o ℓ.castSucc)))

/-- **The function of the dense network:** `y = χ(∑_j C_{L+1,j} o_j) D`. -/
def denseEval (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (C : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ)
    (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  χ (Fin.last L) (connRead C (denseOut Lyr χ C (x * E) (Fin.last L)) (Fin.last L)) * D

/-- The read weights with the row `a_{L+1} = 𝟏^⊤` of the readout. -/
def readRows (a : Fin L → Fin n → ℝ) : Fin (L + 1) → Fin n → ℝ := Fin.snoc a 1

/-- The write weights with the column `b_0 = 𝟏` of the embedding. -/
def writeCols (b : Fin L → Fin n → ℝ) : Fin (L + 1) → Fin n → ℝ := Fin.cons 1 b

/-- **The connection matrix of static hyper-connections:** `C_kj = a_k A_{k-1} ⋯ A_{j+1} b_j`. -/
def connMatrix (a : Fin L → Fin n → ℝ) (A : Fin L → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin L → Fin n → ℝ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  Matrix.of fun k j => readRows a k ⬝ᵥ (mixing A j k *ᵥ writeCols b j)

section Outputs

variable (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ) (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
  (C : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (u : Matrix T d ℝ)

omit [Fintype d] in
/-- The outputs at the start: only `o_0 = u`. -/
theorem denseOut_zero_dns : denseOut Lyr χ C u 0
    = Function.update (0 : Fin (L + 1) → Matrix T d ℝ) 0 u := rfl

omit [Fintype d] in
/-- Layer `ℓ` adds its output in the place `ℓ + 1`. -/
theorem denseOut_succ_dns (ℓ : Fin L) :
    denseOut Lyr χ C u ℓ.succ
      = Function.update (denseOut Lyr χ C u ℓ.castSucc) ℓ.succ
          (Lyr ℓ (χ ℓ.castSucc (connRead C (denseOut Lyr χ C u ℓ.castSucc) ℓ.castSucc))) := by
  simp only [denseOut, Fin.induction_succ]

omit [Fintype d] in
/-- The places after `ℓ` are still `0` at the hidden state `ℓ`. -/
theorem denseOut_of_lt_dns {ℓ j : Fin (L + 1)} (h : ℓ < j) : denseOut Lyr χ C u ℓ j = 0 := by
  induction ℓ using Fin.induction with
  | zero => rw [denseOut_zero_dns, Function.update_of_ne h.ne']; rfl
  | succ ℓ ih =>
    rw [denseOut_succ_dns, Function.update_of_ne h.ne', ih (ℓ.castSucc_lt_succ.trans h)]

omit [Fintype d] in
/-- At the hidden state `ℓ`, the condition `j ≤ ℓ` in what row `ℓ` reads can be dropped. -/
theorem connRead_denseOut_dns (C' : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (ℓ : Fin (L + 1)) :
    connRead C' (denseOut Lyr χ C u ℓ) ℓ = ∑ j, C' ℓ j • denseOut Lyr χ C u ℓ j := by
  unfold connRead
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have hlt : ℓ < j := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hj
  rw [denseOut_of_lt_dns Lyr χ C u hlt, smul_zero]

omit [Fintype d] in
/-- A weighted sum of the outputs after layer `ℓ`: the sum before it and the new output. -/
theorem sum_smul_denseOut_succ_dns (w : Fin (L + 1) → ℝ) (ℓ : Fin L) :
    ∑ j, w j • denseOut Lyr χ C u ℓ.succ j
      = ∑ j, w j • denseOut Lyr χ C u ℓ.castSucc j
        + w ℓ.succ
          • Lyr ℓ (χ ℓ.castSucc (connRead C (denseOut Lyr χ C u ℓ.castSucc) ℓ.castSucc)) := by
  rw [denseOut_succ_dns, ← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ.succ),
    ← Finset.add_sum_erase _ (fun j => w j • denseOut Lyr χ C u ℓ.castSucc j)
      (Finset.mem_univ ℓ.succ), Function.update_self,
    denseOut_of_lt_dns Lyr χ C u ℓ.castSucc_lt_succ, smul_zero, zero_add, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end Outputs

omit [Fintype d] in
/-- **The hidden states in terms of the outputs:** `h_ℓ = ∑_{j ≤ ℓ} A_ℓ ⋯ A_{j+1} b_j o_j`, where
the `o_j` are the outputs of the dense network with the connection matrix. -/
theorem streamHidden_eq_sum_dns (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ) (a : Fin L → Fin n → ℝ)
    (A : Fin L → Matrix (Fin n) (Fin n) ℝ) (b : Fin L → Fin n → ℝ) (u : Matrix T d ℝ)
    (ℓ : Fin (L + 1)) (i : Fin n) :
    streamHidden Lyr χ (fun ℓ _ => Connections.static (a ℓ) (A ℓ) (b ℓ)) u ℓ i
      = ∑ j, (mixing A j ℓ *ᵥ writeCols b j) i • denseOut Lyr χ (connMatrix a A b) u ℓ j := by
  induction ℓ using Fin.induction generalizing i with
  | zero =>
    -- only `o_0 = u` is known, with the weight `(b_0)_i = 1`
    rw [Finset.sum_eq_single 0]
    · rw [denseOut_zero_dns, Function.update_self]
      change u = ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (1 : Fin n → ℝ)) i • u
      rw [Matrix.one_mulVec, Pi.one_apply, one_smul]
    · intro j _ hj
      rw [denseOut_of_lt_dns _ _ _ _ (Fin.pos_of_ne_zero hj), smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  | succ ℓ ih =>
    rw [streamHidden_succ, sum_smul_denseOut_succ_dns, connRead_denseOut_dns]
    set h := streamHidden Lyr χ (fun ℓ _ => Connections.static (a ℓ) (A ℓ) (b ℓ)) u ℓ.castSucc
    set o := denseOut Lyr χ (connMatrix a A b) u ℓ.castSucc with ho
    -- the layer reads `a_ℓ h_ℓ = ∑ j, C_ℓj o_j`
    have hread : (Connections.static (T := T) (a ℓ) (A ℓ) (b ℓ)).read h
        = ∑ j, connMatrix a A b ℓ.castSucc j • o j := by
      ext t k
      simp only [Connections.read, Connections.static, connMatrix, readRows, Fin.snoc_castSucc,
        Matrix.of_apply, ih, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        dotProduct, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hread]
    set y := Lyr ℓ (χ ℓ.castSucc (∑ j, connMatrix a A b ℓ.castSucc j • o j))
    -- the new output has the weight `b_ℓ`
    have hnew : (mixing A ℓ.succ ℓ.succ *ᵥ writeCols b ℓ.succ) i = b ℓ i := by
      have hmix : mixing A ℓ.succ ℓ.succ = 1 := by
        simp only [mixing, Fin.induction_succ, ite_eq_right (not_le.2 ℓ.castSucc_lt_succ)]
      rw [hmix, Matrix.one_mulVec, writeCols, Fin.cons_succ]
    -- the weights of the older outputs are multiplied by `A_ℓ`
    have hold : ∀ j, (mixing A j ℓ.succ *ᵥ writeCols b j) i • o j
        = (A ℓ *ᵥ (mixing A j ℓ.castSucc *ᵥ writeCols b j)) i • o j := by
      intro j
      by_cases hj : j ≤ ℓ.castSucc
      · have hmix : mixing A j ℓ.succ = A ℓ * mixing A j ℓ.castSucc := by
          simp only [mixing, Fin.induction_succ, ite_eq_left hj]
        rw [hmix, Matrix.mulVec_mulVec]
      · rw [ho, denseOut_of_lt_dns _ _ _ _ (not_le.1 hj), smul_zero, smul_zero]
    rw [hnew, Finset.sum_congr rfl fun j _ => hold j]
    ext t k
    simp only [Connections.step, Connections.static, Matrix.of_apply, ih, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

/-- **Equation (13):** a network with static hyper-connections is the dense network with its
connection matrix. -/
theorem staticEval_eq_denseEval (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ) (a : Fin L → Fin n → ℝ)
    (A : Fin L → Matrix (Fin n) (Fin n) ℝ) (b : Fin L → Fin n → ℝ) (E : Matrix dIn d ℝ)
    (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) :
    staticEval Lyr χ a A b E D x = denseEval Lyr χ (connMatrix a A b) E D x := by
  -- the readout reads `𝟏^⊤ h_L = ∑ j, C_{L+1,j} o_j`
  have hread : ∑ i, streamHidden Lyr χ (fun ℓ _ => Connections.static (a ℓ) (A ℓ) (b ℓ))
        (x * E) (Fin.last L) i
      = connRead (connMatrix a A b) (denseOut Lyr χ (connMatrix a A b) (x * E) (Fin.last L))
          (Fin.last L) := by
    rw [connRead_denseOut_dns]
    simp only [streamHidden_eq_sum_dns]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← Finset.sum_smul, connMatrix, readRows, Fin.snoc_last, Matrix.of_apply,
      one_dotProduct]
  unfold staticEval streamEval denseEval
  rw [hread]

/-- **If all `C_kj = 1`, the dense network is the residual network** (1). -/
theorem denseEval_one (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) :
    denseEval Lyr χ (Matrix.of fun _ _ => 1) E D x = residualEval Lyr χ E D x := by
  -- the hidden states of the residual network are the sums of the outputs
  have hsum : ∀ ℓ, residualHidden Lyr χ (x * E) ℓ
      = ∑ j, (1 : ℝ) • denseOut Lyr χ (Matrix.of fun _ _ => 1) (x * E) ℓ j := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      rw [Finset.sum_eq_single 0]
      · rw [denseOut_zero_dns, Function.update_self, one_smul, residualHidden_zero]
      · intro j _ hj
        rw [denseOut_of_lt_dns _ _ _ _ (Fin.pos_of_ne_zero hj), smul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    | succ ℓ ih =>
      rw [residualHidden_succ, sum_smul_denseOut_succ_dns Lyr χ _ _ (fun _ => 1), ← ih,
        connRead_denseOut_dns, one_smul, ih]
      rfl
  unfold denseEval residualEval
  rw [connRead_denseOut_dns, hsum]
  rfl

/-- The function of the dense network depends only on the entries `C_kj` with `j ≤ k`. -/
theorem denseEval_congr (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    {C C' : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ} (hC : ∀ k j, j ≤ k → C k j = C' k j)
    (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) :
    denseEval Lyr χ C E D x = denseEval Lyr χ C' E D x := by
  -- what a row reads agrees, hence so do the outputs, layer by layer
  have hread : ∀ (o : Fin (L + 1) → Matrix T d ℝ) k, connRead C o k = connRead C' o k :=
    fun o k => Finset.sum_congr rfl fun j hj => by rw [hC k j (Finset.mem_filter.1 hj).2]
  have hout : ∀ ℓ, denseOut Lyr χ C (x * E) ℓ = denseOut Lyr χ C' (x * E) ℓ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rfl
    | succ ℓ ih => rw [denseOut_succ_dns, denseOut_succ_dns, ih, hread]
  unfold denseEval
  rw [hout, hread]

/-- **The rescalings of the dense network, the columns:** `C_kj ↦ λ_j C_kj`, `E ↦ E / λ_0` and the
output of layer `j` divided by `λ_j` preserve the function. -/
theorem denseEval_rescale_cols (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ) (C : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (lam : Fin (L + 1) → ℝ) (hlam : ∀ j, lam j ≠ 0) (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ)
    (x : Matrix T dIn ℝ) :
    denseEval (fun ℓ v => (lam ℓ.succ)⁻¹ • Lyr ℓ v) χ (Matrix.of fun k j => lam j * C k j)
        ((lam 0)⁻¹ • E) D x
      = denseEval Lyr χ C E D x := by
  -- a row reads the same from the divided outputs
  have hread : ∀ (o : Fin (L + 1) → Matrix T d ℝ) k,
      connRead (Matrix.of fun k j => lam j * C k j) (fun j => (lam j)⁻¹ • o j) k
        = connRead C o k := by
    intro o k
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.of_apply, smul_smul, mul_right_comm, mul_inv_cancel₀ (hlam j), one_mul]
  -- so output `j` is divided by `λ_j`, layer by layer
  have hout : ∀ ℓ, denseOut (fun ℓ v => (lam ℓ.succ)⁻¹ • Lyr ℓ v) χ
        (Matrix.of fun k j => lam j * C k j) ((lam 0)⁻¹ • (x * E)) ℓ
      = fun j => (lam j)⁻¹ • denseOut Lyr χ C (x * E) ℓ j := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      funext j
      rw [denseOut_zero_dns, denseOut_zero_dns]
      rcases eq_or_ne j 0 with rfl | hj
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (smul_zero _).symm
    | succ ℓ ih =>
      funext j
      rw [denseOut_succ_dns, denseOut_succ_dns, ih, hread]
      rcases eq_or_ne j ℓ.succ with rfl | hj
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  unfold denseEval
  rw [Matrix.mul_smul, hout, hread]

end HyperLatent
