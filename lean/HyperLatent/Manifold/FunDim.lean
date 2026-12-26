import HyperLatent.Manifold.Limit
import HyperLatent.Manifold.Scales

/-!
# The functional dimension of mHC (Theorem 5, for abstract layers)

Paper, **Theorem 5** (Functional dimension of mHC): "Let the layers be those of Theorem 2, under
pre-RMSNorm, with `L ≥ 2` and the connections (7). For almost all weights, the functional dimension
is `Params - d (d - 1)/2 - layer symmetries - R`, where `R` is the number of redundant connection
parameters", and Appendix D: "For `L = 1` the proof gives the count with the terms (R1) and (R3)
alone".

Here the theorem is proved for any layers with the two properties that the proof uses: the
symmetries of the upper bound (`LayerSpec.HasSymmetries`) and a free form at some weights
(`FreeForm`). For the layers of the paper see `HyperLatent/Main.lean`.

* `sum_streamHidden_succ`: "As `𝟏^⊤ A_ℓ = 𝟏^⊤`, the sum of the streams obeys
  `𝟏^⊤ h_ℓ = 𝟏^⊤ h_{ℓ-1} + (𝟏^⊤ b_ℓ) 𝓛_ℓ(·)`, the recursion of a residual network".
* `layerRedundant`: the redundant connection parameters of one layer, the directions (R1) to (R4);
  `sum_layerRedundant`: their sum is the number `R`; `finrank_layerGateDirs_add`: the space of the
  directions that are left has the codimension `R`.
* `ae_funDimOf_mhcFam_le`, `ae_funDimOf_mhcFam`: the upper bound and Theorem 5.

The helpers for the upper bound: `layerRed_fd`, the space of the directions (R1) to (R4) of a layer,
a complement of `layerGateDirs`; `hasDerivAt_step_fd`, one layer along a flat direction, where the
new streams move along `h_ℓ Y + Ȧ_ℓ h_{ℓ-1}`; `hasDerivAt_sum_hidden_fd`, the sum of the streams at
the end.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {n L : ℕ}

omit [Fintype T] in
omit [Fintype d] in
/-- **The sum of the streams is a residual network:** if the columns of the mixing matrix of layer
`ℓ` add up to one, `𝟏^⊤ h_ℓ = 𝟏^⊤ h_{ℓ-1} + (𝟏^⊤ b_ℓ) 𝓛_ℓ(·)` at every token. -/
theorem sum_streamHidden_succ (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (conn : Fin L → (Fin n → Matrix T d ℝ) → Connections T n)
    (u : Matrix T d ℝ) (ℓ : Fin L)
    (hA : ∀ t j, ∑ i, (conn ℓ (streamHidden Lyr χ conn u ℓ.castSucc)).A t i j = 1) (t : T) (k : d) :
    ∑ i, streamHidden Lyr χ conn u ℓ.succ i t k
      = ∑ i, streamHidden Lyr χ conn u ℓ.castSucc i t k
        + (∑ i, (conn ℓ (streamHidden Lyr χ conn u ℓ.castSucc)).b t i)
          * Lyr ℓ (χ ℓ.castSucc ((conn ℓ (streamHidden Lyr χ conn u ℓ.castSucc)).read
              (streamHidden Lyr χ conn u ℓ.castSucc))) t k := by
  rw [streamHidden_succ]
  simp only [Connections.step, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  -- exchange the two sums; the columns of `A` add up to one
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hA, one_mul]

/-- **The redundant connection parameters of the layer `ℓ`:** three scales (R1); in the first layer
the `2 n (n - 1) d` block differences of `φ^pre` and `φ^post` (R3); and of the `n²` columns of
`φ^res` and `β^res`, with `n d + 1` numbers each, all in the first and in the last layer (R3), (R4),
and `2n - 1` in the other layers (R2). -/
def layerRedundant (n d L : ℕ) (ℓ : Fin L) : ℕ :=
  3 + (if (ℓ : ℕ) = 0 then 2 * n * (n - 1) * d else 0)
    + (if (ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L then n ^ 2 else 2 * n - 1) * (n * d + 1)

/-- The redundant connection parameters of all layers are the number `R` of Theorem 5. -/
theorem sum_layerRedundant (n d : ℕ) (hL : 1 ≤ L) :
    ∑ ℓ : Fin L, layerRedundant n d L ℓ = mhcRedundant n d L := by
  unfold mhcRedundant
  rcases Nat.eq_or_lt_of_le hL with rfl | hL2
  · -- one layer, which is the first and the last one
    simp only [Fin.sum_univ_one, layerRedundant, Fin.val_zero, ite_true, true_or]
    ring
  · -- the first layer, the last layer and the `L - 2` layers between them
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ite_eq_right (by omega : ¬ m + 2 = 1)]
    have h0 : layerRedundant n d (m + 2) 0
        = n ^ 2 * (n * d + 1) + 2 * n * (n - 1) * d + 3 := by
      simp only [layerRedundant, Fin.val_zero, ite_true, true_or]
      ring
    have h1 : layerRedundant n d (m + 2) (Fin.last m).succ = n ^ 2 * (n * d + 1) + 3 := by
      simp only [layerRedundant, Fin.val_succ, Fin.val_last, Nat.succ_ne_zero, ite_false,
        or_true, ite_true]
      ring
    have h2 : ∀ i : Fin m, layerRedundant n d (m + 2) i.castSucc.succ
        = (2 * n - 1) * (n * d + 1) + 3 := by
      intro i
      have hi : ¬ ((i : ℕ) + 1 + 1 = m + 2) := by have := i.isLt; omega
      simp only [layerRedundant, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, ite_false,
        false_or, hi]
      ring
    simp only [h0, h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp only [Nat.add_sub_cancel]
    ring

/-! ### The redundant directions of the connection parameters -/

/-- A product of two spaces has the sum of their dimensions. -/
private theorem finrank_submodule_prod_fd {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (p : Submodule ℝ V) (q : Submodule ℝ W) :
    Module.finrank ℝ (p.prod q) = Module.finrank ℝ p + Module.finrank ℝ q := by
  rw [(Submodule.prodEquiv p q).finrank_eq, Module.finrank_prod]

/-- The dimension of a space that depends on a condition. -/
private theorem finrank_ite_fd {V : Type*} [AddCommGroup V] [Module ℝ V] (c : Prop) [Decidable c]
    (p q : Submodule ℝ V) : Module.finrank ℝ (if c then p else q : Submodule ℝ V)
      = if c then Module.finrank ℝ p else Module.finrank ℝ q :=
  apply_ite (fun S : Submodule ℝ V => Module.finrank ℝ S) _ _ _

/-- The matrices `φ` all of whose rows, arranged in a matrix, lie in the space `S`. -/
private def rowsIn_fd (p : Type) (S : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Submodule ℝ (Matrix p (Fin n × Fin n) ℝ) where
  carrier := {φ | ∀ j, logitRow φ j ∈ S}
  zero_mem' := fun _ => S.zero_mem
  add_mem' := fun h h' j => S.add_mem (h j) (h' j)
  smul_mem' := fun c _ h j => S.smul_mem c (h j)

/-- Such a matrix is one element of `S` for every row. -/
private theorem finrank_rowsIn_fd (p : Type) [Fintype p]
    (S : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Module.finrank ℝ (rowsIn_fd p S) = Fintype.card p * Module.finrank ℝ S := by
  let e : rowsIn_fd p S ≃ₗ[ℝ] (p → S) :=
    { toFun := fun φ j => ⟨logitRow φ.1 j, φ.2 j⟩
      invFun := fun X => ⟨Matrix.of fun j e => (X j).1 e.1 e.2, fun j => (X j).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- The sum of the blocks as a linear map. -/
private def blockSumLin_fd (n : ℕ) (d c : Type) :
    Matrix (Fin n × d) c ℝ →ₗ[ℝ] Matrix d c ℝ where
  toFun := blockSum
  map_add' φ φ' := by
    ext j e
    simp only [blockSum, Matrix.add_apply, Matrix.of_apply, Finset.sum_add_distrib]
  map_smul' a φ := by
    ext j e
    simp only [blockSum, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum,
      RingHom.id_apply]

omit [Fintype d] in
/-- `n` equal blocks `φ̄ / n` add up to `φ̄`. -/
private theorem blockSum_blockConst_fd {c : Type} (hn : 1 ≤ n) (φ : Matrix d c ℝ) :
    blockSum (blockConst n φ) = φ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  ext j e
  simp only [blockSum, blockConst, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hn0

/-- The matrices whose blocks add up to zero have the dimension `n (n - 1) d` for `n` columns. -/
private theorem finrank_ker_blockSum_fd (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (blockSumLin_fd n d (Fin n)))
      = n * (n - 1) * Fintype.card d := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (blockSumLin_fd n d (Fin n))
  have h2 : LinearMap.range (blockSumLin_fd n d (Fin n)) = ⊤ :=
    LinearMap.range_eq_top.2 fun φ => ⟨blockConst n φ, blockSum_blockConst_fd hn φ⟩
  rw [h2, finrank_top, Module.finrank_matrix, Module.finrank_matrix, Module.finrank_self,
    Fintype.card_prod, Fintype.card_fin] at h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  nlinarith

/-- The redundant directions at the parameters `(φ, β, α)` of a read or write gate: the scale
(R1), and in the first layer the matrices `φ̇` whose blocks add up to zero (R3). -/
private noncomputable def gateRed_fd (n : ℕ) (d : Type) (first : Prop) [Decidable first] :
    Submodule ℝ (Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ) :=
  (if first then LinearMap.ker (blockSumLin_fd n d (Fin n)) else ⊥).prod
    ((⊥ : Submodule ℝ (Fin n → ℝ)).prod ⊤)

/-- The redundant logits: all of them in the first and in the last layer (R3), (R4), and the trivial
ones in the other layers (R2). -/
private def logitRed_fd (n : ℕ) (ends : Prop) [Decidable ends] :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  if ends then ⊤ else trivialLogits n

/-- **The redundant directions of the connection parameters** of the layer `ℓ`, up to the change
of `φ` that goes with a scale. -/
private noncomputable def layerRed_fd (n : ℕ) (d : Type) (ℓ : Fin L) :
    Submodule ℝ (GateIn n d) :=
  (gateRed_fd n d ((ℓ : ℕ) = 0)).prod ((gateRed_fd n d ((ℓ : ℕ) = 0)).prod
    ((rowsIn_fd (Fin n × d) (logitRed_fd n ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L))).prod
      ((logitRed_fd n ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L)).prod ⊤)))

/-- The space of the redundant directions of a gate has the dimension `1`, and `n (n - 1) d` more in
the first layer. -/
private theorem finrank_gateRed_fd (hn : 1 ≤ n) (first : Prop) [Decidable first] :
    Module.finrank ℝ (gateRed_fd n d first)
      = (if first then n * (n - 1) * Fintype.card d else 0) + 1 := by
  rw [gateRed_fd, finrank_submodule_prod_fd, finrank_submodule_prod_fd, finrank_ite_fd,
    finrank_ker_blockSum_fd hn, finrank_bot, finrank_bot, finrank_top, Module.finrank_self,
    zero_add]

/-- The redundant logits form a space of dimension `n²` or `2n - 1`. -/
private theorem finrank_logitRed_fd (n : ℕ) (ends : Prop) [Decidable ends] :
    Module.finrank ℝ (logitRed_fd n ends) = if ends then n ^ 2 else 2 * n - 1 := by
  rw [logitRed_fd, finrank_ite_fd, finrank_trivialLogits, finrank_top, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, mul_one, pow_two]

/-- **The redundant directions of the layer `ℓ` form a space of dimension `layerRedundant`.** -/
private theorem finrank_layerRed_fd (hn : 1 ≤ n) (ℓ : Fin L) :
    Module.finrank ℝ (layerRed_fd n d ℓ) = layerRedundant n (Fintype.card d) L ℓ := by
  rw [layerRed_fd, finrank_submodule_prod_fd, finrank_submodule_prod_fd, finrank_submodule_prod_fd,
    finrank_submodule_prod_fd, finrank_rowsIn_fd, finrank_gateRed_fd hn, finrank_logitRed_fd,
    finrank_top, Module.finrank_self, Fintype.card_prod, Fintype.card_fin, layerRedundant]
  split_ifs <;> ring

omit [Fintype d] in
/-- A matrix whose blocks add up to zero and are equal is zero. -/
private theorem eq_zero_of_block_fd {c : Type} {φ : Matrix (Fin n × d) c ℝ} (h : blockSum φ = 0)
    (h' : blockDiff φ = 0) : φ = 0 := by
  have h1 : φ - blockConst n (blockSum φ) = 0 := h'
  rw [h, sub_eq_zero] at h1
  rw [h1]
  ext p e
  exact zero_div _

omit [Fintype d] in
/-- The redundant directions of a gate: no bias moves, and `φ̇` has blocks with the sum zero in the
first layer and is zero in the other layers. -/
private theorem mem_gateRed_fd {first : Prop} [Decidable first]
    {ζ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ} : ζ ∈ gateRed_fd n d first
      ↔ (first → blockSum ζ.1 = 0) ∧ (¬ first → ζ.1 = 0) ∧ ζ.2.1 = 0 := by
  rw [gateRed_fd, Submodule.mem_prod, Submodule.mem_prod, Submodule.mem_bot]
  by_cases h : first
  · rw [ite_eq_left h]
    exact ⟨fun h' => ⟨fun _ => h'.1, fun h'' => absurd h h'', h'.2.1⟩,
      fun h' => ⟨h'.1 h, h'.2.2, trivial⟩⟩
  · rw [ite_eq_right h]
    exact ⟨fun h' => ⟨fun h'' => absurd h'' h, fun _ => h'.1, h'.2.1⟩,
      fun h' => ⟨h'.2.1 h, h'.2.2, trivial⟩⟩

/-- The redundant logits: any matrix at the ends, the trivial ones in the other layers. -/
private theorem mem_logitRed_fd {ends : Prop} [Decidable ends] {X : Matrix (Fin n) (Fin n) ℝ} :
    X ∈ logitRed_fd n ends ↔ (¬ ends → X ∈ trivialLogits n) := by
  rw [logitRed_fd]
  by_cases h : ends
  · rw [ite_eq_left h]
    exact ⟨fun _ h' => absurd h h', fun _ => trivial⟩
  · rw [ite_eq_right h]
    exact ⟨fun h' _ => h', fun h' => h' h⟩

omit [Fintype d] in
/-- Every direction of a gate is one that is left plus a redundant one: the scale is redundant,
and in the first layer `φ = φ̄ / n + ψ` with the block differences `ψ`. -/
private theorem exists_split_gate_fd (hn : 1 ≤ n) (first : Prop) [Decidable first]
    (ζ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ) :
    ∃ y, ∃ z ∈ gateRed_fd n d first, y + z = ζ ∧ y.2.2 = 0 ∧ (first → blockDiff y.1 = 0) := by
  obtain ⟨φ, β, α⟩ := ζ
  by_cases h : first
  · refine ⟨(blockConst n (blockSum φ), β, 0), (blockDiff φ, 0, α), mem_gateRed_fd.2
      ⟨fun _ => ?_, fun h' => absurd h h', rfl⟩, ?_, rfl, fun _ => ?_⟩
    · show blockSumLin_fd n d (Fin n) (φ - blockConst n (blockSum φ)) = 0
      rw [map_sub]
      exact sub_eq_zero.2 (blockSum_blockConst_fd hn _).symm
    · exact Prod.ext (add_sub_cancel _ _) (Prod.ext (add_zero _) (zero_add _))
    · show blockConst n (blockSum φ) - blockConst n (blockSum (blockConst n (blockSum φ))) = 0
      rw [blockSum_blockConst_fd hn, sub_self]
  · exact ⟨(φ, β, 0), (0, 0, α), mem_gateRed_fd.2 ⟨fun h' => absurd h' h, fun _ => rfl, rfl⟩,
      Prod.ext (add_zero _) (Prod.ext (add_zero _) (zero_add _)), rfl, fun h' => absurd h' h⟩

/-- Every matrix of logits is `Π X Π` plus a trivial one. -/
private theorem exists_split_logit_fd (ends : Prop) [Decidable ends]
    (X : Matrix (Fin n) (Fin n) ℝ) : ∃ Y, ∃ Z ∈ logitRed_fd n ends, Y + Z = X
      ∧ (ends → Y = 0) ∧ centerLogits n Y = Y := by
  by_cases h : ends
  · exact ⟨0, X, mem_logitRed_fd.2 fun h' => absurd h h', zero_add _, fun _ => rfl, map_zero _⟩
  · refine ⟨centerLogits n X, X - centerLogits n X, mem_logitRed_fd.2 fun _ => ?_,
      add_sub_cancel _ _, fun h' => absurd h' h, centerLogits_centerLogits X⟩
    rw [← centerLogits_eq_zero_iff, map_sub, centerLogits_centerLogits, sub_self]

/-- A redundant matrix of logits among those that are left is zero. -/
private theorem logit_eq_zero_fd {ends : Prop} [Decidable ends] {X : Matrix (Fin n) (Fin n) ℝ}
    (h : X ∈ logitRed_fd n ends) (h0 : ends → X = 0) (hc : centerLogits n X = X) : X = 0 := by
  by_cases h' : ends
  · exact h0 h'
  · rw [← hc]
    exact centerLogits_eq_zero_iff.2 (mem_logitRed_fd.1 h h')

omit [Fintype d] in
/-- A redundant direction of a gate among those that are left is zero. -/
private theorem gate_eq_zero_fd {first : Prop} [Decidable first]
    {ζ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ} (h : ζ ∈ gateRed_fd n d first)
    (hα : ζ.2.2 = 0) (h0 : first → blockDiff ζ.1 = 0) : ζ = 0 := by
  obtain ⟨h1, h2, h3⟩ := mem_gateRed_fd.1 h
  refine Prod.ext ?_ (Prod.ext h3 hα)
  by_cases h' : first
  · exact eq_zero_of_block_fd (h1 h') (h0 h')
  · exact h2 h'

/-- **The redundant directions and those that are left are complements.** -/
private theorem isCompl_layerRed_fd (hn : 1 ≤ n) (ℓ : Fin L) :
    IsCompl (layerGateDirs n d ℓ) (layerRed_fd n d ℓ) := by
  constructor
  · -- a direction in both spaces is zero, one component after the other
    refine Submodule.disjoint_def.2 fun ζ h h' => ?_
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
    obtain ⟨k1, k2, k3, k4, -⟩ := h'
    refine Prod.ext (gate_eq_zero_fd k1 h1 fun h0 => (h4 h0).1)
      (Prod.ext (gate_eq_zero_fd k2 h2 fun h0 => (h4 h0).2) (Prod.ext ?_ (Prod.ext ?_ h3)))
    · ext p e
      have h0 := logit_eq_zero_fd (k3 p) (fun h0 => by rw [(h5 h0).1]; rfl) (h6 p)
      exact congrFun (congrFun h0 e.1) e.2
    · exact logit_eq_zero_fd k4 (fun h0 => (h5 h0).2) h7
  · -- every direction is a sum, one component after the other
    refine codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun ζ => Submodule.mem_sup.2 ?_)
    obtain ⟨y1, z1, hz1, e1, hα1, hd1⟩ := exists_split_gate_fd hn ((ℓ : ℕ) = 0) ζ.1
    obtain ⟨y2, z2, hz2, e2, hα2, hd2⟩ := exists_split_gate_fd hn ((ℓ : ℕ) = 0) ζ.2.1
    choose Y Z hZ e3 hY hYc using fun p => exists_split_logit_fd
      ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L) (logitRow ζ.2.2.1 p)
    obtain ⟨Y', Z', hZ', e4, hY', hYc'⟩ := exists_split_logit_fd
      ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L) ζ.2.2.2.1
    refine ⟨(y1, y2, (Matrix.of fun p e => Y p e.1 e.2), Y', 0),
      ⟨⟨hα1, hα2, rfl⟩, fun h => ⟨hd1 h, hd2 h⟩, fun h => ⟨?_, hY' h⟩, hYc, hYc'⟩,
      (z1, z2, (Matrix.of fun p e => Z p e.1 e.2), Z', ζ.2.2.2.2),
      ⟨hz1, hz2, hZ, hZ', trivial⟩, ?_⟩
    · ext p e
      exact congrFun (congrFun (hY p h) e.1) e.2
    · refine Prod.ext e1 (Prod.ext e2 (Prod.ext ?_ (Prod.ext e4 (zero_add _))))
      ext p e
      exact congrFun (congrFun (e3 p) e.1) e.2

/-- The space of the directions that are left "has codimension `R`". -/
theorem finrank_layerGateDirs_add (hn : 1 ≤ n) (ℓ : Fin L) :
    Module.finrank ℝ (layerGateDirs n d ℓ) + layerRedundant n (Fintype.card d) L ℓ
      = Module.finrank ℝ (GateIn n d) := by
  rw [← finrank_layerRed_fd hn ℓ]
  exact Submodule.finrank_add_eq_of_isCompl (isCompl_layerRed_fd hn ℓ)

/-! ### Chain rules -/

/-- The chain rule for a map of two arguments along a curve: the sum of the two partial
derivatives. -/
private theorem hasDerivAt_comp_prod_fd {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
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
private theorem hasDerivAt_line_fd {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p v : P) : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  rw [one_smul] at h
  exact h

/-- A matrix along a curve has the derivative given by its entries. -/
private theorem hasDerivAt_entries_fd {m p : Type*} [Fintype m] [Fintype p]
    {f : ℝ → Matrix m p ℝ} {f' : Matrix m p ℝ} {r : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) r) : HasDerivAt f f' r :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 (h i)

/-- The entries of a matrix along a curve. -/
private theorem hasDerivAt_entry_fd {m p : Type*} [Fintype m] [Fintype p]
    {f : ℝ → Matrix m p ℝ} {f' : Matrix m p ℝ} {r : ℝ} (h : HasDerivAt f f' r) (i : m) (j : p) :
    HasDerivAt (fun s => f s i j) (f' i j) r :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) j

/-- The product rule for matrices along a curve. -/
private theorem hasDerivAt_matrix_mul_fd {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : ℝ → Matrix m n ℝ} {g : ℝ → Matrix n p ℝ} {f' : Matrix m n ℝ} {g' : Matrix n p ℝ} {r : ℝ}
    (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r) :
    HasDerivAt (fun s => f s * g s) (f' * g r + f r * g') r := by
  refine hasDerivAt_entries_fd fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_entry_fd hf i k).fun_mul (hasDerivAt_entry_fd hg k j)

/-- **`DN(h)[h Y] = N(h) Y` for antisymmetric `Y`,** along a curve through `h`: every row of `h Y`
is orthogonal to that of `h`. -/
private theorem hasDerivAt_rmsNorm_fd {ε : ℝ} (hε : 0 < ε) {Y : Matrix d d ℝ} (hY : Yᵀ = -Y)
    {h : ℝ → Matrix T d ℝ} (hh : HasDerivAt h (h 0 * Y) 0) :
    HasDerivAt (fun s => Skips.rmsNorm ε (h s)) (Skips.rmsNorm ε (h 0) * Y) 0 := by
  classical
  have h1 := ((Skips.differentiable_rmsNorm (T := T) (d := d) hε) (h 0)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hh
  refine h1.congr_deriv ((Skips.fderiv_rmsNorm_apply hε (h 0) (h 0 * Y)).trans ?_)
  funext t
  -- `⟨h_t, h_t Y⟩ = 0`
  have h0 : h 0 t ⬝ᵥ (h 0 * Y) t = 0 := by
    have e1 : (h 0 * Y) t = h 0 t ᵥ* Y := Matrix.mul_apply_eq_vecMul (h 0) Y t
    have e2 : h 0 t ⬝ᵥ (h 0 t ᵥ* Y) = -(h 0 t ⬝ᵥ (h 0 t ᵥ* Y)) := by
      conv_lhs => rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hY,
        Matrix.vecMul_neg, dotProduct_neg]
    rw [e1]
    linarith
  show _ • (h 0 * Y) t - ((h 0 t ⬝ᵥ (h 0 * Y) t) / _ * _) • h 0 t = Skips.rmsRow ε (h 0 t) ᵥ* Y
  rw [h0, zero_div, zero_mul, zero_smul, sub_zero, Skips.rmsRow, smul_vecMul,
    Matrix.mul_apply_eq_vecMul]

/-! ### The change of basis at the gates -/

/-- The matrix with `n` blocks `Y` on the diagonal: the change of basis `Y` of every stream, for the
rows of the streams written one after the other. -/
private def blockRot_fd (n : ℕ) : Matrix d d ℝ →ₗ[ℝ] Matrix (Fin n × d) (Fin n × d) ℝ where
  toFun Y := Matrix.of fun p q => if p.1 = q.1 then Y p.2 q.2 else 0
  map_add' Y Y' := by
    ext p q
    simp only [Matrix.add_apply, Matrix.of_apply]
    split_ifs
    · rfl
    · exact (add_zero _).symm
  map_smul' c Y := by
    ext p q
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_ite, mul_zero, RingHom.id_apply]

omit [Fintype d] in
/-- The blocks of an antisymmetric matrix form an antisymmetric matrix. -/
private theorem blockRot_transpose_fd {Y : Matrix d d ℝ} (hY : Yᵀ = -Y) :
    (blockRot_fd n Y)ᵀ = -blockRot_fd n Y := by
  ext p q
  have h : Y q.2 p.2 = -Y p.2 q.2 := congrFun (congrFun hY p.2) q.2
  show (if q.1 = p.1 then Y q.2 p.2 else 0) = -(if p.1 = q.1 then Y p.2 q.2 else 0)
  by_cases e : p.1 = q.1
  · rw [ite_eq_left e, ite_eq_left e.symm, h]
  · rw [ite_eq_right e, ite_eq_right fun e' => e e'.symm, neg_zero]

omit [Fintype T] in
/-- Changing the basis of every stream changes the basis of the stacked rows. -/
private theorem stackRows_mul_fd (h : Fin n → Matrix T d ℝ) (Y : Matrix d d ℝ) :
    stackRows (fun i => h i * Y) = stackRows h * blockRot_fd n Y := by
  ext t p
  show ∑ c, h p.1 t c * Y c p.2
    = ∑ q : Fin n × d, h q.1 t q.2 * (if q.1 = p.1 then Y q.2 p.2 else 0)
  simp only [Fintype.sum_prod_type, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- If the streams move along `h_i Y` with antisymmetric `Y`, the state `ĥ` of the gates moves along
`ĥ (I ⊗ Y)`. -/
private theorem hasDerivAt_gateState_fd {ε : ℝ} (hε : 0 < ε) {Y : Matrix d d ℝ} (hY : Yᵀ = -Y)
    {h : ℝ → Fin n → Matrix T d ℝ} (hh : ∀ i, HasDerivAt (fun s => h s i) (h 0 i * Y) 0) :
    HasDerivAt (fun s => gateState ε (h s)) (gateState ε (h 0) * blockRot_fd n Y) 0 := by
  refine hasDerivAt_rmsNorm_fd hε (blockRot_transpose_fd hY) ?_
  rw [← stackRows_mul_fd]
  exact hasDerivAt_entries_fd fun t p => hasDerivAt_entry_fd (hh p.1) t p.2

/-- **The direction of a gate `(φ, β, α)`** for the change of basis `Y` and a direction `(ψ, β̇,
α̇)`: `φ̇_(i) = -Y φ_(i) - (α̇ / α) φ_(i) + ψ_(i)`. -/
private noncomputable def gatePart_fd {c B : Type} [AddCommGroup B] [Module ℝ B]
    (φ : Matrix (Fin n × d) c ℝ) (α : ℝ) :
    (Matrix d d ℝ × (Matrix (Fin n × d) c ℝ × B × ℝ)) →ₗ[ℝ] (Matrix (Fin n × d) c ℝ × B × ℝ) where
  toFun p := (-(blockRot_fd n p.1 * φ) - (p.2.2.2 / α) • φ + p.2.1, p.2.2.1, p.2.2.2)
  map_add' p p' := by
    refine Prod.ext ?_ rfl
    show -(blockRot_fd n (p.1 + p'.1) * φ) - ((p.2.2.2 + p'.2.2.2) / α) • φ + (p.2.1 + p'.2.1)
      = -(blockRot_fd n p.1 * φ) - (p.2.2.2 / α) • φ + p.2.1
        + (-(blockRot_fd n p'.1 * φ) - (p'.2.2.2 / α) • φ + p'.2.1)
    rw [map_add, Matrix.add_mul, add_div, add_smul]
    abel
  map_smul' a p := by
    refine Prod.ext ?_ rfl
    show -(blockRot_fd n (a • p.1) * φ) - ((a • p.2.2.2) / α) • φ + a • p.2.1
      = a • (-(blockRot_fd n p.1 * φ) - (p.2.2.2 / α) • φ + p.2.1)
    rw [map_smul, Matrix.smul_mul, smul_add, smul_sub, smul_neg, smul_smul, smul_eq_mul,
      mul_div_assoc]

/-- **The numbers `α ĥ φ` of a gate along such a direction:** the change of basis and the scale
cancel, and `α ĥ ψ` is left. -/
private theorem hasDerivAt_gateNum_fd {c : Type} [Fintype c] {H : ℝ → Matrix T (Fin n × d) ℝ}
    {φ : ℝ → Matrix (Fin n × d) c ℝ} {α : ℝ → ℝ} {Y : Matrix d d ℝ} {ψ : Matrix (Fin n × d) c ℝ}
    {α' : ℝ} (hα0 : α 0 ≠ 0) (hH : HasDerivAt H (H 0 * blockRot_fd n Y) 0)
    (hφ : HasDerivAt φ (-(blockRot_fd n Y * φ 0) - (α' / α 0) • φ 0 + ψ) 0)
    (hα : HasDerivAt α α' 0) (t : T) (e : c) :
    HasDerivAt (fun s => α s * (H s * φ s) t e) (α 0 * (H 0 * ψ) t e) 0 := by
  have h := hα.fun_mul (hasDerivAt_entry_fd (hasDerivAt_matrix_mul_fd hH hφ) t e)
  refine h.congr_deriv ?_
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_assoc,
    Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **The direction of the connection parameters** `g` of a layer for the change of basis `Y` and a
direction `ζ`. -/
private noncomputable def gateMove_fd (g : GateIn n d) :
    (Matrix d d ℝ × GateIn n d) →ₗ[ℝ] GateIn n d where
  toFun p := (gatePart_fd g.1.1 g.1.2.2 (p.1, p.2.1), gatePart_fd g.2.1.1 g.2.1.2.2 (p.1, p.2.2.1),
    gatePart_fd g.2.2.1 g.2.2.2.2 (p.1, p.2.2.2))
  map_add' p p' := Prod.ext (map_add (gatePart_fd g.1.1 g.1.2.2) (p.1, p.2.1) (p'.1, p'.2.1))
    (Prod.ext (map_add (gatePart_fd g.2.1.1 g.2.1.2.2) (p.1, p.2.2.1) (p'.1, p'.2.2.1))
      (map_add (gatePart_fd g.2.2.1 g.2.2.2.2) (p.1, p.2.2.2) (p'.1, p'.2.2.2)))
  map_smul' a p := Prod.ext (map_smul (gatePart_fd g.1.1 g.1.2.2) a (p.1, p.2.1))
    (Prod.ext (map_smul (gatePart_fd g.2.1.1 g.2.1.2.2) a (p.1, p.2.2.1))
      (map_smul (gatePart_fd g.2.2.1 g.2.2.2.2) a (p.1, p.2.2.2)))

/-! ### One layer -/

/-- The matrix `Ω` of the logits of a token. -/
private noncomputable def logits_fd (εg : ℝ) (g : GateIn n d) (h : Fin n → Matrix T d ℝ) (t : T) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r m => g.2.2.2.2 * (gateState εg h * g.2.2.1) t (r, m) + g.2.2.2.1 r m

/-- The change `Ȧ` of the mixing matrix of a token along the direction `ζ`, at the hidden state
`h`. -/
private noncomputable def mixMove_fd (εg : ℝ) (g ζ : GateIn n d) (h : Fin n → Matrix T d ℝ)
    (t : T) : Matrix (Fin n) (Fin n) ℝ :=
  fderiv ℝ sinkhorn (logits_fd εg g h t)
    (Matrix.of fun r m => g.2.2.2.2 * (gateState εg h * ζ.2.2.1) t (r, m) + ζ.2.2.2.1 r m)

/-- **A layer along a flat direction.** If the streams move along `h_i Y`, the weights of the
layer undo the change of basis `Y` of its input, and the read and write gates do not see the
direction `ζ` of the connection parameters, the new streams move along `h'_i Y + (Ȧ h)_i`. -/
private theorem hasDerivAt_step_fd (κ : LayerSpec T d)
    (hκ : AnalyticOnNhd ℝ (fun p : κ.Wt × Matrix T d ℝ => κ.out p.1 p.2) Set.univ)
    {ε εg : ℝ} (hε : 0 < ε) (hεg : 0 < εg) {Y : Matrix d d ℝ} (hY : Yᵀ = -Y)
    {h : ℝ → Fin n → Matrix T d ℝ} (hh : ∀ i, HasDerivAt (fun s => h s i) (h 0 i * Y) 0)
    {q : ℝ → κ.Wt} {q' : κ.Wt} (hq : HasDerivAt q q' 0)
    (hq' : ∀ v : Matrix T d ℝ, fderiv ℝ (fun p => κ.out p v) (q 0) q'
      + fderiv ℝ (κ.out (q 0)) v (v * Y) = κ.out (q 0) v * Y)
    {g : ℝ → GateIn n d} {ζ : GateIn n d} (hg : HasDerivAt g (gateMove_fd (g 0) (Y, ζ)) 0)
    (hα : (g 0).1.2.2 ≠ 0 ∧ (g 0).2.1.2.2 ≠ 0 ∧ (g 0).2.2.2.2 ≠ 0)
    (hpre : gateState εg (h 0) * ζ.1.1 = 0 ∧ ζ.1.2.1 = 0)
    (hpost : gateState εg (h 0) * ζ.2.1.1 = 0 ∧ ζ.2.1.2.1 = 0) (i : Fin n) :
    HasDerivAt (fun s => (mhcConn εg (g s) (h s)).step (h s)
        (κ.out (q s) ((Normalization.rms ε).map ((mhcConn εg (g s) (h s)).read (h s)))) i)
      ((mhcConn εg (g 0) (h 0)).step (h 0)
          (κ.out (q 0) ((Normalization.rms ε).map ((mhcConn εg (g 0) (h 0)).read (h 0)))) i * Y
        + Matrix.of fun t j => ∑ m, mixMove_fd εg (g 0) ζ (h 0) t i m * h 0 m t j) 0 := by
  have hH := hasDerivAt_gateState_fd hεg hY hh
  -- the components of the connection parameters
  have hφ1 : HasDerivAt (fun s => (g s).1.1) (-(blockRot_fd n Y * (g 0).1.1)
      - (ζ.1.2.2 / (g 0).1.2.2) • (g 0).1.1 + ζ.1.1) 0 := hg.fst.fst
  have hβ1 : HasDerivAt (fun s => (g s).1.2.1) ζ.1.2.1 0 := hg.fst.snd.fst
  have hα1 : HasDerivAt (fun s => (g s).1.2.2) ζ.1.2.2 0 := hg.fst.snd.snd
  have hφ2 : HasDerivAt (fun s => (g s).2.1.1) (-(blockRot_fd n Y * (g 0).2.1.1)
      - (ζ.2.1.2.2 / (g 0).2.1.2.2) • (g 0).2.1.1 + ζ.2.1.1) 0 := hg.snd.fst.fst
  have hβ2 : HasDerivAt (fun s => (g s).2.1.2.1) ζ.2.1.2.1 0 := hg.snd.fst.snd.fst
  have hα2 : HasDerivAt (fun s => (g s).2.1.2.2) ζ.2.1.2.2 0 := hg.snd.fst.snd.snd
  have hφ3 : HasDerivAt (fun s => (g s).2.2.1) (-(blockRot_fd n Y * (g 0).2.2.1)
      - (ζ.2.2.2.2 / (g 0).2.2.2.2) • (g 0).2.2.1 + ζ.2.2.1) 0 := hg.snd.snd.fst
  have hβ3 : HasDerivAt (fun s => (g s).2.2.2.1) ζ.2.2.2.1 0 := hg.snd.snd.snd.fst
  have hα3 : HasDerivAt (fun s => (g s).2.2.2.2) ζ.2.2.2.2 0 := hg.snd.snd.snd.snd
  -- the read gates do not move
  have ha : ∀ t i, HasDerivAt (fun s => (mhcConn εg (g s) (h s)).a t i) 0 0 := by
    intro t i
    have h1 := (hasDerivAt_gateNum_fd (α := fun s => (g s).1.2.2) (φ := fun s => (g s).1.1)
      hα.1 hH hφ1 hα1 t i).fun_add (hasDerivAt_pi.1 hβ1 i)
    have h2 := (Real.hasDerivAt_sigmoid _).comp (0 : ℝ) h1
    refine h2.congr_deriv ?_
    rw [hpre.1, hpre.2, Matrix.zero_apply, Pi.zero_apply, mul_zero, add_zero, mul_zero]
  -- the write gates do not move
  have hb : ∀ t i, HasDerivAt (fun s => (mhcConn εg (g s) (h s)).b t i) 0 0 := by
    intro t i
    have h1 := (hasDerivAt_gateNum_fd (α := fun s => (g s).2.1.2.2) (φ := fun s => (g s).2.1.1)
      hα.2.1 hH hφ2 hα2 t i).fun_add (hasDerivAt_pi.1 hβ2 i)
    have h2 := ((Real.hasDerivAt_sigmoid _).comp (0 : ℝ) h1).const_mul 2
    refine h2.congr_deriv ?_
    rw [hpost.1, hpost.2, Matrix.zero_apply, Pi.zero_apply, mul_zero, add_zero, mul_zero, mul_zero]
  -- the mixing matrix moves along `Ȧ`
  have hA : ∀ t i j, HasDerivAt (fun s => (mhcConn εg (g s) (h s)).A t i j)
      (mixMove_fd εg (g 0) ζ (h 0) t i j) 0 := by
    intro t i j
    have h1 : HasDerivAt (fun s => logits_fd εg (g s) (h s) t) (Matrix.of fun r m =>
        (g 0).2.2.2.2 * (gateState εg (h 0) * ζ.2.2.1) t (r, m) + ζ.2.2.2.1 r m) 0 :=
      hasDerivAt_entries_fd fun r m =>
        (hasDerivAt_gateNum_fd (α := fun s => (g s).2.2.2.2) (φ := fun s => (g s).2.2.1)
          hα.2.2 hH hφ3 hα3 t (r, m)).fun_add (hasDerivAt_entry_fd hβ3 r m)
    have h2 := (analyticOnNhd_sinkhorn (logits_fd εg (g 0) (h 0) t)
      (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    exact hasDerivAt_entry_fd h2 i j
  -- the input of the layer moves with the change of basis
  have hread : HasDerivAt (fun s => (mhcConn εg (g s) (h s)).read (h s))
      ((mhcConn εg (g 0) (h 0)).read (h 0) * Y) 0 := by
    refine hasDerivAt_entries_fd fun t k => ?_
    refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (ha t i).fun_mul (hasDerivAt_entry_fd (hh i) t k)).congr_deriv ?_
    simp only [Connections.read, Matrix.mul_apply, Matrix.of_apply, zero_mul, zero_add,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  -- and so does its output
  have ho : HasDerivAt (fun s => κ.out (q s)
      ((Normalization.rms ε).map ((mhcConn εg (g s) (h s)).read (h s))))
      (κ.out (q 0) ((Normalization.rms ε).map ((mhcConn εg (g 0) (h 0)).read (h 0))) * Y) 0 :=
    (hasDerivAt_comp_prod_fd (hκ _ (Set.mem_univ _)).differentiableAt hq
    (hasDerivAt_rmsNorm_fd hε hY hread)).congr_deriv (hq' _)
  refine hasDerivAt_entries_fd fun t k => ?_
  refine ((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    (hA t i j).fun_mul (hasDerivAt_entry_fd (hh j) t k)).fun_add
      ((hb t i).fun_mul (hasDerivAt_entry_fd ho t k))).congr_deriv ?_
  simp only [Connections.step, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, zero_mul,
    zero_add, Finset.sum_add_distrib, add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun j c => (mhcConn εg (g 0) (h 0)).A t i j * (h 0 j t c * Y c k))]
  ring

/-! ### The redundant directions do not act -/

omit [Fintype T] in
/-- (R3) for the gates: "`ĥ_0 φ = N(xE) φ̄`, so the block differences of `φ^pre` and `φ^post` do not
act". If all streams are equal, a matrix whose blocks add up to zero gives zero. -/
private theorem gateState_mul_eq_zero_fd {εg : ℝ} {h : Fin n → Matrix T d ℝ} {u : Matrix T d ℝ}
    (hh : ∀ i, h i = u) {c : Type} {φ : Matrix (Fin n × d) c ℝ} (hφ : blockSum φ = 0) :
    gateState εg h * φ = 0 := by
  ext t e
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ p, gateState εg h t p = r * u t p.2 :=
    ⟨_, fun p => congrArg (fun v : Matrix T d ℝ => _ * v t p.2) (hh p.1)⟩
  have h0 : ∀ j, ∑ i, φ (i, j) e = 0 := fun j => congrFun (congrFun hφ j) e
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [hr, ← Finset.mul_sum, h0, mul_zero, Finset.sum_const_zero, Matrix.zero_apply]

omit [Fintype T] in
/-- The gates `a` and `b` do not see the redundant directions. -/
private theorem gateRed_flat_fd {first : Prop} [Decidable first] {εg : ℝ}
    {h : Fin n → Matrix T d ℝ} {u : Matrix T d ℝ} (hh : first → ∀ i, h i = u)
    {ζ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ} (hζ : ζ ∈ gateRed_fd n d first) :
    gateState εg h * ζ.1 = 0 ∧ ζ.2.1 = 0 := by
  obtain ⟨h1, h2, h3⟩ := mem_gateRed_fd.1 hζ
  refine ⟨?_, h3⟩
  by_cases h' : first
  · exact gateState_mul_eq_zero_fd (hh h') (h1 h')
  · rw [h2 h', Matrix.mul_zero]

omit [Fintype T] in
/-- (R2): "a direction in which every row of `φ̇^res`, arranged in a matrix by `mat`, and `β̇^res`
lie in `𝒦` does not move `A_ℓ`". -/
private theorem mixMove_eq_zero_fd (εg : ℝ) (g : GateIn n d) {ζ : GateIn n d}
    (h : Fin n → Matrix T d ℝ) (t : T) (hφ : ∀ p, logitRow ζ.2.2.1 p ∈ trivialLogits n)
    (hβ : ζ.2.2.2.1 ∈ trivialLogits n) : mixMove_fd εg g ζ h t = 0 := by
  have e : (Matrix.of fun r m => g.2.2.2.2 * (gateState εg h * ζ.2.2.1) t (r, m) + ζ.2.2.2.1 r m)
      = g.2.2.2.2 • ∑ p, gateState εg h t p • logitRow ζ.2.2.1 p + ζ.2.2.2.1 := by
    ext r m
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.mul_apply, smul_eq_mul, logitRow]
  have h1 : (Matrix.of fun r m => g.2.2.2.2 * (gateState εg h * ζ.2.2.1) t (r, m) + ζ.2.2.2.1 r m)
      ∈ LinearMap.ker (fderiv ℝ sinkhorn (logits_fd εg g h t)).toLinearMap := by
    rw [ker_fderiv_sinkhorn, e]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (hφ p))) hβ
  exact LinearMap.mem_ker.1 h1

/-! ### The network along a flat direction -/

/-- The hidden states of an mHC network with the input `u`. -/
private noncomputable def hidden_fd (κ : Fin L → LayerSpec T d) (ε : Fin (L + 1) → ℝ)
    (εg : Fin L → ℝ) (w : LayerWts κ)
    (g : Fin L → GateIn n d) (u : Matrix T d ℝ) : Fin (L + 1) → Fin n → Matrix T d ℝ :=
  streamHidden (lyr κ w) (HiddenNorm.rms ε).map (fun ℓ h => mhcConn (εg ℓ) (g ℓ) h) u

omit [Fintype T] in
/-- In the first layer all streams are equal to the input. -/
private theorem hidden_first_fd (κ : Fin L → LayerSpec T d) (ε : Fin (L + 1) → ℝ)
    (εg : Fin L → ℝ) (w : LayerWts κ)
    (g : Fin L → GateIn n d) (u : Matrix T d ℝ) {ℓ : Fin L} (hℓ : (ℓ : ℕ) = 0) (i : Fin n) :
    hidden_fd κ ε εg w g u ℓ.castSucc i = u := by
  have h : ℓ.castSucc = 0 := Fin.ext hℓ
  rw [h]
  rfl

/-- **The layer `ℓ` of the network along a flat direction:** the new streams move along
`h_ℓ Y + Ȧ_ℓ h_{ℓ-1}`, if the old ones move along `h_{ℓ-1} Y`. -/
private theorem hasDerivAt_hidden_succ_fd (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    {Y : Matrix d d ℝ} (hY : Yᵀ = -Y)
    {w : ℝ → LayerWts κ} {w' : LayerWts κ} {g : ℝ → Fin L → GateIn n d} {ζ : Fin L → GateIn n d}
    {u : ℝ → Matrix T d ℝ} (hw : ∀ ℓ, HasDerivAt (fun s => w s ℓ) (w' ℓ) 0)
    (hstep : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) (w 0 ℓ) (w' ℓ)
      + fderiv ℝ ((κ ℓ).out (w 0 ℓ)) v (v * Y) = (κ ℓ).out (w 0 ℓ) v * Y)
    (hg : ∀ ℓ, HasDerivAt (fun s => g s ℓ) (gateMove_fd (g 0 ℓ) (Y, ζ ℓ)) 0)
    (hα : ∀ ℓ, (g 0 ℓ).1.2.2 ≠ 0 ∧ (g 0 ℓ).2.1.2.2 ≠ 0 ∧ (g 0 ℓ).2.2.2.2 ≠ 0)
    (hζ : ∀ ℓ, ζ ℓ ∈ layerRed_fd n d ℓ) (ℓ : Fin L)
    (hh : ∀ i, HasDerivAt (fun s => hidden_fd κ ε εg (w s) (g s) (u s) ℓ.castSucc i)
      (hidden_fd κ ε εg (w 0) (g 0) (u 0) ℓ.castSucc i * Y) 0) (i : Fin n) :
    HasDerivAt (fun s => hidden_fd κ ε εg (w s) (g s) (u s) ℓ.succ i)
      (hidden_fd κ ε εg (w 0) (g 0) (u 0) ℓ.succ i * Y + Matrix.of fun t j => ∑ m,
        mixMove_fd (εg ℓ) (g 0 ℓ) (ζ ℓ) (hidden_fd κ ε εg (w 0) (g 0) (u 0) ℓ.castSucc) t i m
          * hidden_fd κ ε εg (w 0) (g 0) (u 0) ℓ.castSucc m t j) 0 := by
  have hfirst : (ℓ : ℕ) = 0 → ∀ i, hidden_fd κ ε εg (w 0) (g 0) (u 0) ℓ.castSucc i = u 0 :=
    fun h => hidden_first_fd κ ε εg (w 0) (g 0) (u 0) h
  have h := hasDerivAt_step_fd (κ ℓ) (hκ ℓ) (hε ℓ.castSucc) (hεg ℓ) hY hh (hw ℓ) (hstep ℓ) (hg ℓ)
    (hα ℓ)
    (gateRed_flat_fd hfirst (hζ ℓ).1) (gateRed_flat_fd hfirst (hζ ℓ).2.1) i
  have e : ∀ s, hidden_fd κ ε εg (w s) (g s) (u s) ℓ.succ
      = (mhcConn (εg ℓ) (g s ℓ) (hidden_fd κ ε εg (w s) (g s) (u s) ℓ.castSucc)).step
        (hidden_fd κ ε εg (w s) (g s) (u s) ℓ.castSucc) ((κ ℓ).out (w s ℓ)
          ((Normalization.rms (ε ℓ.castSucc)).map ((mhcConn (εg ℓ) (g s ℓ)
            (hidden_fd κ ε εg (w s) (g s) (u s) ℓ.castSucc)).read
              (hidden_fd κ ε εg (w s) (g s) (u s) ℓ.castSucc)))) :=
    fun s => streamHidden_succ _ _ _ _ ℓ
  simp only [e]
  exact h

/-- **The hidden states move with the change of basis:** along a flat direction, `h_ℓ` moves along
`h_ℓ Y` before the last layer. -/
private theorem hasDerivAt_hidden_fd (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    {Y : Matrix d d ℝ} (hY : Yᵀ = -Y)
    {w : ℝ → LayerWts κ} {w' : LayerWts κ} {g : ℝ → Fin L → GateIn n d} {ζ : Fin L → GateIn n d}
    {u : ℝ → Matrix T d ℝ} (hw : ∀ ℓ, HasDerivAt (fun s => w s ℓ) (w' ℓ) 0)
    (hu : HasDerivAt u (u 0 * Y) 0)
    (hstep : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) (w 0 ℓ) (w' ℓ)
      + fderiv ℝ ((κ ℓ).out (w 0 ℓ)) v (v * Y) = (κ ℓ).out (w 0 ℓ) v * Y)
    (hg : ∀ ℓ, HasDerivAt (fun s => g s ℓ) (gateMove_fd (g 0 ℓ) (Y, ζ ℓ)) 0)
    (hα : ∀ ℓ, (g 0 ℓ).1.2.2 ≠ 0 ∧ (g 0 ℓ).2.1.2.2 ≠ 0 ∧ (g 0 ℓ).2.2.2.2 ≠ 0)
    (hζ : ∀ ℓ, ζ ℓ ∈ layerRed_fd n d ℓ) (ℓ : Fin (L + 1)) (hℓ : (ℓ : ℕ) < L) (i : Fin n) :
    HasDerivAt (fun s => hidden_fd κ ε εg (w s) (g s) (u s) ℓ i)
      (hidden_fd κ ε εg (w 0) (g 0) (u 0) ℓ i * Y) 0 := by
  induction ℓ using Fin.induction generalizing i with
  | zero => exact hu
  | succ ℓ ih =>
    have hℓ' : (ℓ : ℕ) + 1 < L := hℓ
    have h := hasDerivAt_hidden_succ_fd κ hκ hε hεg hY hw hstep hg hα hζ ℓ
      (fun i => ih ℓ.isLt i) i
    refine h.congr_deriv (add_eq_left.2 ?_)
    ext t j
    simp only [Matrix.of_apply, Matrix.zero_apply]
    by_cases h0 : (ℓ : ℕ) = 0
    · -- (R3): "in the first layer `h_0 = 𝟏 x E`, so `A_1 h_0 = h_0` whatever `φ^res` and
      -- `β^res` are"
      simp only [hidden_first_fd κ ε εg (w 0) (g 0) (u 0) h0, ← Finset.sum_mul]
      rw [mixMove_fd, sum_row_fderiv_sinkhorn, zero_mul]
    · -- (R2): `A_ℓ` does not move
      have hne : ¬ ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L) := by omega
      rw [mixMove_eq_zero_fd (εg ℓ) (g 0 ℓ) _ t (fun p => mem_logitRed_fd.1 ((hζ ℓ).2.2.1 p) hne)
        (mem_logitRed_fd.1 (hζ ℓ).2.2.2.1 hne)]
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero]

/-- **The sum of the streams at the end moves with the change of basis.** (R4): "In the last layer
`𝟏^⊤ A_L = 𝟏^⊤`, and only `𝟏^⊤ h_L` is read". -/
private theorem hasDerivAt_sum_hidden_fd (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hL : 1 ≤ L)
    {Y : Matrix d d ℝ} (hY : Yᵀ = -Y)
    {w : ℝ → LayerWts κ} {w' : LayerWts κ} {g : ℝ → Fin L → GateIn n d} {ζ : Fin L → GateIn n d}
    {u : ℝ → Matrix T d ℝ} (hw : ∀ ℓ, HasDerivAt (fun s => w s ℓ) (w' ℓ) 0)
    (hu : HasDerivAt u (u 0 * Y) 0)
    (hstep : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) (w 0 ℓ) (w' ℓ)
      + fderiv ℝ ((κ ℓ).out (w 0 ℓ)) v (v * Y) = (κ ℓ).out (w 0 ℓ) v * Y)
    (hg : ∀ ℓ, HasDerivAt (fun s => g s ℓ) (gateMove_fd (g 0 ℓ) (Y, ζ ℓ)) 0)
    (hα : ∀ ℓ, (g 0 ℓ).1.2.2 ≠ 0 ∧ (g 0 ℓ).2.1.2.2 ≠ 0 ∧ (g 0 ℓ).2.2.2.2 ≠ 0)
    (hζ : ∀ ℓ, ζ ℓ ∈ layerRed_fd n d ℓ) :
    HasDerivAt (fun s => ∑ i, hidden_fd κ ε εg (w s) (g s) (u s) (Fin.last L) i)
      ((∑ i, hidden_fd κ ε εg (w 0) (g 0) (u 0) (Fin.last L) i) * Y) 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  -- the last layer
  have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    hasDerivAt_hidden_succ_fd κ hκ hε hεg hY hw hstep hg hα hζ (Fin.last m)
      (fun i => hasDerivAt_hidden_fd κ hκ hε hεg hY hw hu hstep hg hα hζ (Fin.last m).castSucc
        (Fin.last m).isLt i) i
  refine h.congr_deriv ?_
  rw [Finset.sum_add_distrib, ← Matrix.sum_mul]
  refine add_eq_left.2 ?_
  ext t j
  simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.zero_apply]
  -- the columns of `Ȧ_L` add up to zero
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, mixMove_fd, sum_col_fderiv_sinkhorn, zero_mul, Finset.sum_const_zero]

/-- **The directions of the upper bound are flat:** `Ė = E Y`, `Ḋ = -Y D` for an antisymmetric `Y`,
weights of the layers that undo `Y` to first order, and connection parameters that move along
`φ̇_(i) = -Y φ_(i)` and a redundant direction. -/
private theorem fderiv_mhcFam_eq_zero_fd (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hL : 1 ≤ L)
    (θ η : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) {Y : Matrix d d ℝ}
    (hY : Yᵀ = -Y) (hE : η.1 = θ.1 * Y) (hD : η.2.2 = -(Y * θ.2.2)) {ζ : Fin L → GateIn n d}
    (hstep : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1.1 ℓ) (η.2.1.1 ℓ)
      + fderiv ℝ ((κ ℓ).out (θ.2.1.1 ℓ)) v (v * Y) = (κ ℓ).out (θ.2.1.1 ℓ) v * Y)
    (hg : ∀ ℓ, η.2.1.2 ℓ = gateMove_fd (θ.2.1.2 ℓ) (Y, ζ ℓ))
    (hα : ∀ ℓ, (θ.2.1.2 ℓ).1.2.2 ≠ 0 ∧ (θ.2.1.2 ℓ).2.1.2.2 ≠ 0 ∧ (θ.2.1.2 ℓ).2.2.2.2 ≠ 0)
    (hζ : ∀ ℓ, ζ ℓ ∈ layerRed_fd n d ℓ) (x : Matrix T dIn ℝ) :
    fderiv ℝ (fun θ => mhcFam κ (.rms ε) εg n θ x) θ η = 0 := by
  -- the line `γ` through `θ` along the direction, and its coordinates
  obtain ⟨γ, hγ0, hγ, hγE, hγw, hγg, hγD⟩ :
      ∃ γ : ℝ → NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)), γ 0 = θ
        ∧ HasDerivAt γ η 0 ∧ HasDerivAt (fun s => (γ s).1) η.1 0
        ∧ (∀ ℓ, HasDerivAt (fun s => (γ s).2.1.1 ℓ) (η.2.1.1 ℓ) 0)
        ∧ (∀ ℓ, HasDerivAt (fun s => (γ s).2.1.2 ℓ) (η.2.1.2 ℓ) 0)
        ∧ HasDerivAt (fun s => (γ s).2.2) η.2.2 0 :=
    ⟨fun s => θ + s • η, by simp only [zero_smul, add_zero], hasDerivAt_line_fd θ η,
      hasDerivAt_line_fd θ.1 η.1, fun ℓ => hasDerivAt_line_fd (θ.2.1.1 ℓ) (η.2.1.1 ℓ),
      fun ℓ => hasDerivAt_line_fd (θ.2.1.2 ℓ) (η.2.1.2 ℓ), hasDerivAt_line_fd θ.2.2 η.2.2⟩
  -- the input `u = x E` moves along `u Y`
  have hu : HasDerivAt (fun s => x * (γ s).1) (x * (γ 0).1 * Y) 0 := by
    have h := hasDerivAt_matrix_mul_fd (hasDerivAt_const (0 : ℝ) x) hγE
    refine h.congr_deriv ?_
    rw [Matrix.zero_mul, zero_add, hE, hγ0, Matrix.mul_assoc]
  -- so the sum of the streams at the end moves with `Y`, and so does its normalization
  have hh := hasDerivAt_sum_hidden_fd κ hκ hε hεg hL hY (w := fun s => (γ s).2.1.1)
    (g := fun s => (γ s).2.1.2) (ζ := ζ) hγw hu (by rw [hγ0]; exact hstep)
    (fun ℓ => (hγg ℓ).congr_deriv (by rw [hγ0]; exact hg ℓ)) (by rw [hγ0]; exact hα) hζ
  have hv := hasDerivAt_rmsNorm_fd (hε (Fin.last L)) hY hh
  -- the output does not move: `χ(h) Y D - χ(h) Y D = 0`
  have ho := (hasDerivAt_matrix_mul_fd hv hγD).congr_deriv (g' := 0) (by
    rw [hD, hγ0, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel])
  have hF := ((analyticOnNhd_mhcFam κ hκ (χ := .rms ε) hε hεg n x) (γ 0)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  rw [hγ0] at hF
  exact hF.unique ho

/-! ### The upper bound -/

/-- **Generic matrices with at least as many rows as columns have independent columns.** -/
private theorem generically_rank_fd {m : Type} [Fintype m]
    (hm : Fintype.card d ≤ Fintype.card m) :
    Generically fun M : Matrix m d ℝ => M.rank = Fintype.card d := by
  classical
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hm
  -- the function `det (Mᵀ M)`
  refine ⟨fun M => (Mᵀ * M).det, ?_, ⟨Matrix.of fun i j => if i = φ j then 1 else 0, ?_⟩,
    fun M hM => ?_⟩
  · -- it is a polynomial in the entries
    simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.transpose_apply]
    have hent : ∀ (i : m) (j : d), AnalyticOnNhd ℝ (fun M : Matrix m d ℝ => M i j) Set.univ :=
      fun i j => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m => d → ℝ) i)).analyticOnNhd _
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun l _ =>
        (hent l _).mul (hent l _))
  · -- it is `1` at the first `d` columns of the identity
    have h1 : (Matrix.of fun (i : m) (j : d) => if i = φ j then (1 : ℝ) else 0)ᵀ
        * (Matrix.of fun (i : m) (j : d) => if i = φ j then (1 : ℝ) else 0) = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, φ.injective.eq_iff,
        Matrix.one_apply]
    dsimp only
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · -- where it does not vanish, `Mᵀ M` has the rank `d`, so `M` has it
    refine le_antisymm (Matrix.rank_le_card_width M) ?_
    have h1 : (Mᵀ * M).rank = Fintype.card d :=
      Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hM))
    rw [← h1]
    exact Matrix.rank_mul_le_right _ _

/-- A property of a coordinate `l θ` holds at generic points `θ`, if it is generic and `l` is a
linear map onto the space of the coordinate. -/
private theorem generically_coord_fd {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : F → Prop}
    (h : Generically Q) (l : P →ₗ[ℝ] F) (hl : Function.Surjective l) :
    Generically fun p => Q (l p) :=
  h.comp_linearMap (LinearMap.toContinuousLinearMap l) hl

/-- The first component of an analytic map is analytic. -/
private theorem analytic_fst_fd {P A B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : P → A × B} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun x => (f x).1) Set.univ :=
  analyticOnNhd_fst.comp hf (Set.mapsTo_univ _ _)

/-- The second component of an analytic map is analytic. -/
private theorem analytic_snd_fd {P A B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : P → A × B} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun x => (f x).2) Set.univ :=
  analyticOnNhd_snd.comp hf (Set.mapsTo_univ _ _)

/-- Generic scales do not vanish. -/
private theorem generically_scales_fd : Generically fun g : GateIn n d =>
    g.1.2.2 ≠ 0 ∧ g.2.1.2.2 ≠ 0 ∧ g.2.2.2.2 ≠ 0 := by
  -- the product of the three scales
  have h0 : AnalyticOnNhd ℝ (fun g : GateIn n d => g) Set.univ := analyticOnNhd_id
  have h1 := analytic_snd_fd (analytic_snd_fd (analytic_fst_fd h0))
  have h2 := analytic_snd_fd (analytic_snd_fd (analytic_fst_fd (analytic_snd_fd h0)))
  have h3 := analytic_snd_fd (analytic_snd_fd (analytic_snd_fd (analytic_snd_fd h0)))
  refine ⟨fun g => g.1.2.2 * (g.2.1.2.2 * g.2.2.2.2), h1.mul (h2.mul h3),
    ⟨((0, 0, 1), (0, 0, 1), (0, 0, 1)), ?_⟩, fun g hg => ⟨left_ne_zero_of_mul hg,
      left_ne_zero_of_mul (right_ne_zero_of_mul hg), right_ne_zero_of_mul
        (right_ne_zero_of_mul hg)⟩⟩
  show (1 : ℝ) * (1 * 1) ≠ 0
  norm_num

/-- The embedding, as a linear map of the parameters. -/
private def netE_fd (Mid : Type) [NormedAddCommGroup Mid] [NormedSpace ℝ Mid] :
    NetParams d dIn dOut Mid →ₗ[ℝ] Matrix dIn d ℝ where
  toFun θ := θ.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The weights and the connection parameters of the layer `ℓ`, as a linear map of the parameters.
-/
private def netLayer_fd (κ : Fin L → LayerSpec T d) (n : ℕ) (ℓ : Fin L) :
    NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) →ₗ[ℝ] ((κ ℓ).Wt × GateIn n d) where
  toFun θ := (θ.2.1.1 ℓ, θ.2.1.2 ℓ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype T] in
private theorem netLayer_surjective_fd (κ : Fin L → LayerSpec T d) (n : ℕ) (ℓ : Fin L) :
    Function.Surjective (netLayer_fd (dIn := dIn) (dOut := dOut) κ n ℓ) := by
  classical
  intro q
  refine ⟨(0, (Pi.single (M := fun ℓ => (κ ℓ).Wt) ℓ q.1, fun _ => q.2), 0), Prod.ext ?_ rfl⟩
  exact Pi.single_eq_same (M := fun ℓ => (κ ℓ).Wt) ℓ q.1

/-- **Generic weights:** `E` has rank `d`, every layer has its space of flat directions, and no
scale vanishes. -/
private theorem generically_good_fd (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) :
    Generically fun θ : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) =>
      θ.1.rank = Fintype.card d ∧ ∀ ℓ, (∃ V : Submodule ℝ (κ ℓ).Wt, sym ℓ ≤ Module.finrank ℝ V
        ∧ ∀ η ∈ V, ∀ v, fderiv ℝ (fun q' => (κ ℓ).out q' v) (θ.2.1.1 ℓ) η = 0)
        ∧ (θ.2.1.2 ℓ).1.2.2 ≠ 0 ∧ (θ.2.1.2 ℓ).2.1.2.2 ≠ 0 ∧ (θ.2.1.2 ℓ).2.2.2.2 ≠ 0 := by
  have h1 := generically_coord_fd (generically_rank_fd (d := d) hIn)
    (netE_fd (dOut := dOut) (LayerWts κ × (Fin L → GateIn n d))) fun E => ⟨(E, 0, 0), rfl⟩
  -- one layer
  have h2 : ∀ ℓ, Generically fun q : (κ ℓ).Wt × GateIn n d =>
      (∃ V : Submodule ℝ (κ ℓ).Wt, sym ℓ ≤ Module.finrank ℝ V
        ∧ ∀ η ∈ V, ∀ v, fderiv ℝ (fun q' => (κ ℓ).out q' v) q.1 η = 0)
        ∧ q.2.1.2.2 ≠ 0 ∧ q.2.2.1.2.2 ≠ 0 ∧ q.2.2.2.2.2 ≠ 0 := fun ℓ =>
    (generically_coord_fd (hsym ℓ).generic_flat (LinearMap.fst ℝ (κ ℓ).Wt (GateIn n d))
      Prod.fst_surjective).and (generically_coord_fd generically_scales_fd
        (LinearMap.snd ℝ (κ ℓ).Wt (GateIn n d)) Prod.snd_surjective)
  exact h1.and (Generically.all fun ℓ =>
    generically_coord_fd (h2 ℓ) (netLayer_fd κ n ℓ) (netLayer_surjective_fd κ n ℓ))

/-- Without a change of basis, the direction of a gate determines `(ψ, β̇, α̇)`: the scale `α`
determines the part of (R1). -/
private theorem gatePart_zero_fd {c B : Type} [AddCommGroup B] [Module ℝ B]
    (φ : Matrix (Fin n × d) c ℝ) (α : ℝ) {k : Matrix (Fin n × d) c ℝ × B × ℝ}
    (h : gatePart_fd φ α (0, k) = 0) : k = 0 := by
  have h1 : -(blockRot_fd n (0 : Matrix d d ℝ) * φ) - (k.2.2 / α) • φ + k.1 = 0 :=
    congrArg (fun p => p.1) h
  have h2 : k.2.1 = 0 := congrArg (fun p => p.2.1) h
  have h3 : k.2.2 = 0 := congrArg (fun p => p.2.2) h
  rw [map_zero, Matrix.zero_mul, h3, zero_div, zero_smul, neg_zero, sub_zero, zero_add] at h1
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- **Theorem 5, the upper bound:** the change of basis with an orthogonal matrix, the layer
symmetries and the directions (R1) to (R4) are flat, and for almost all weights they are
independent. -/
theorem ae_funDimOf_mhcFam_le (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ) {ε : Fin (L + 1) → ℝ}
    {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ))
    (μ : Measure (NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcFam κ (.rms ε) εg n) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, sym ℓ
          + mhcRedundant n (Fintype.card d) L)
      ≤ Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) := by
  classical
  have hκ := fun ℓ => (hsym ℓ).analytic
  filter_upwards [(generically_good_fd κ sym hIn hsym).ae μ] with θ hθ
  obtain ⟨hE, hθ⟩ := hθ
  choose V hVdim hVflat using fun ℓ => (hθ ℓ).1
  choose ρ hρ using fun ℓ => (hsym ℓ).changeOfBasis (θ.2.1.1 ℓ)
  -- the directions: the change of basis `Y`, the layer symmetries `v_ℓ`, and the redundant
  -- directions `ζ_ℓ` of the connection parameters
  let Φ : ((Skips.antisymmetric d) × (∀ ℓ, V ℓ) × ∀ ℓ, layerRed_fd n d ℓ) →ₗ[ℝ]
      NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) :=
    { toFun := fun p => (θ.1 * (p.1 : Matrix d d ℝ),
        (fun ℓ => ρ ℓ (p.1 : Matrix d d ℝ) + (p.2.1 ℓ : (κ ℓ).Wt),
          fun ℓ => gateMove_fd (θ.2.1.2 ℓ) ((p.1 : Matrix d d ℝ), (p.2.2 ℓ : GateIn n d))),
        -((p.1 : Matrix d d ℝ) * θ.2.2))
      map_add' := fun p p' => by
        refine Prod.ext (Matrix.mul_add _ _ _) (Prod.ext (Prod.ext (funext fun ℓ => ?_)
          (funext fun ℓ => ?_)) ?_)
        · exact (congrArg (· + _) (map_add (ρ ℓ) _ _)).trans (add_add_add_comm _ _ _ _)
        · exact map_add (gateMove_fd (θ.2.1.2 ℓ)) ((p.1 : Matrix d d ℝ), (p.2.2 ℓ : GateIn n d))
            ((p'.1 : Matrix d d ℝ), (p'.2.2 ℓ : GateIn n d))
        · exact (congrArg Neg.neg (Matrix.add_mul _ _ _)).trans (neg_add _ _)
      map_smul' := fun c p => by
        refine Prod.ext (Matrix.mul_smul _ _ _) (Prod.ext (Prod.ext (funext fun ℓ => ?_)
          (funext fun ℓ => ?_)) ?_)
        · exact (congrArg (· + _) (map_smul (ρ ℓ) c _)).trans (smul_add _ _ _).symm
        · exact map_smul (gateMove_fd (θ.2.1.2 ℓ)) c
            ((p.1 : Matrix d d ℝ), (p.2.2 ℓ : GateIn n d))
        · exact (congrArg Neg.neg (Matrix.smul_mul _ _ _)).trans (smul_neg _ _).symm }
  -- "For almost all weights all these directions are independent: the change of basis is seen at
  -- `E` and (R1) at the scales, and the other directions move different matrices"
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    have e : Φ p = 0 := LinearMap.mem_ker.1 hp
    obtain ⟨Ep, hEp⟩ : ∃ Ep : Matrix d dIn ℝ, Ep * θ.1 = 1 :=
      Matrix.vecMul_surjective_iff_exists_left_inverse.1
        (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
    have e1 : θ.1 * (p.1 : Matrix d d ℝ) = 0 :=
      congrArg (fun η : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) => η.1) e
    have hY : (p.1 : Matrix d d ℝ) = 0 := by
      rw [← Matrix.one_mul (p.1 : Matrix d d ℝ), ← hEp, Matrix.mul_assoc, e1, Matrix.mul_zero]
    have e2 : ∀ ℓ, ρ ℓ (p.1 : Matrix d d ℝ) + (p.2.1 ℓ : (κ ℓ).Wt) = 0 := fun ℓ =>
      congrArg (fun η : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) => η.2.1.1 ℓ) e
    have e3 : ∀ ℓ, gateMove_fd (θ.2.1.2 ℓ)
        ((p.1 : Matrix d d ℝ), (p.2.2 ℓ : GateIn n d)) = 0 := fun ℓ =>
      congrArg (fun η : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) => η.2.1.2 ℓ) e
    simp only [hY, map_zero, zero_add] at e2 e3
    refine Prod.ext (Subtype.ext hY) (Prod.ext (funext fun ℓ => Subtype.ext (e2 ℓ))
      (funext fun ℓ => Subtype.ext ?_))
    exact Prod.ext (gatePart_zero_fd _ _ (congrArg (fun g => g.1) (e3 ℓ)))
      (Prod.ext (gatePart_zero_fd _ _ (congrArg (fun g => g.2.1) (e3 ℓ)))
        (gatePart_zero_fd _ _ (congrArg (fun g => g.2.2) (e3 ℓ))))
  have hflat : ∀ η ∈ LinearMap.range Φ, ∀ x : Matrix T dIn ℝ,
      fderiv ℝ (fun θ' => mhcFam κ (.rms ε) εg n θ' x) θ η = 0 := by
    rintro _ ⟨p, rfl⟩ x
    refine fderiv_mhcFam_eq_zero_fd κ hκ hε hεg hL θ (Φ p) p.1.2 rfl rfl
      (ζ := fun ℓ => (p.2.2 ℓ : GateIn n d)) (fun ℓ v => ?_) (fun ℓ => rfl) (fun ℓ => (hθ ℓ).2)
      (fun ℓ => (p.2.2 ℓ).2) x
    show fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1.1 ℓ)
      (ρ ℓ (p.1 : Matrix d d ℝ) + (p.2.1 ℓ : (κ ℓ).Wt)) + _ = _
    rw [map_add, hVflat ℓ _ (p.2.1 ℓ).2 v, add_zero]
    exact hρ ℓ _ v
  -- the count of the directions
  have hdim : Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, sym ℓ
      + mhcRedundant n (Fintype.card d) L ≤ Module.finrank ℝ (LinearMap.range Φ) := by
    rw [LinearMap.finrank_range_of_inj hΦ, Module.finrank_prod, Module.finrank_prod,
      Skips.finrank_antisymmetric, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      ← sum_layerRedundant n (Fintype.card d) hL, add_assoc]
    simp only [finrank_layerRed_fd hn]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Finset.sum_le_sum fun ℓ _ => hVdim ℓ) _) _
  have h := funDimOf_add_finrank_le (mhcFam κ (.rms ε) εg n) θ (fun x =>
    (analyticOnNhd_mhcFam κ hκ (χ := .rms ε) hε hεg n x θ (Set.mem_univ _)).differentiableAt) _
    hflat
  omega

/-! ### The lower bound -/

/-- The directions of all parameters whose components at the connection parameters are those that
are left, the space `𝓟` of the paper. -/
private abbrev LeftDirs_fd (κ : Fin L → LayerSpec T d) (n : ℕ) (dIn dOut : Type) : Type :=
  Matrix dIn d ℝ × (LayerWts κ × ∀ ℓ : Fin L, layerGateDirs n d ℓ) × Matrix d dOut ℝ

/-- **The rescaled directions of `𝓟`,** as directions of the parameters. -/
private noncomputable def leftDir_fd (κ : Fin L → LayerSpec T d) (n : ℕ) (τ : ℝ) :
    LeftDirs_fd κ n dIn dOut →ₗ[ℝ] NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) :=
  smallMhcDir κ n τ ∘ₗ LinearMap.prodMap LinearMap.id
    (LinearMap.prodMap (gateIncl κ n) LinearMap.id)

omit [Fintype T] in
/-- The rescaling is injective on `𝓟`, for `τ ≠ 0`. -/
private theorem leftDir_injective_fd (κ : Fin L → LayerSpec T d) (n : ℕ) {τ : ℝ} (hτ : τ ≠ 0) :
    Function.Injective (leftDir_fd (dIn := dIn) (dOut := dOut) κ n τ) := by
  have h1 : Function.Injective (gateIncl κ n) := fun η η' h => by
    have h2 : η.1 = η'.1 :=
      congrArg (fun p : LayerWts κ × (Fin L → GateIn n d) => p.1) h
    have h3 : (fun ℓ => (η.2 ℓ : GateIn n d)) = fun ℓ => (η'.2 ℓ : GateIn n d) :=
      congrArg (fun p : LayerWts κ × (Fin L → GateIn n d) => p.2) h
    exact Prod.ext h2 (funext fun ℓ => Subtype.ext (congrFun h3 ℓ))
  exact (smallMhcDir_injective κ n hτ).comp
    (Function.injective_id.prodMap (h1.prodMap Function.injective_id))

omit [Fintype T] in
/-- **The space `𝓟` has the codimension `R`.** -/
private theorem finrank_leftDirs_fd (κ : Fin L → LayerSpec T d) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    Module.finrank ℝ (LeftDirs_fd κ n dIn dOut) + mhcRedundant n (Fintype.card d) L
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) := by
  have h1 : Module.finrank ℝ (∀ ℓ : Fin L, layerGateDirs n d ℓ)
      + mhcRedundant n (Fintype.card d) L = Module.finrank ℝ (Fin L → GateIn n d) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype, ← sum_layerRedundant _ _ hL,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ => finrank_layerGateDirs_add hn ℓ
  have h2 : Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)))
      = Module.finrank ℝ (Matrix dIn d ℝ × (LayerWts κ × (Fin L → GateIn n d))
        × Matrix d dOut ℝ) := rfl
  rw [h2, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_prod, ← h1]
  omega

/-- **The limit of the rescaled derivatives,** the expression of Lemma 7 with `m = n` and
`Ψ = ∑_k Ψ_k`, as a linear map of the directions of `𝓟`. -/
private noncomputable def limitMap_fd (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (εg : Fin L → ℝ)
    (E : Matrix dIn d ℝ) (w : LayerWts κ) (g : Fin L → GateBar n d) (D : Matrix d dOut ℝ)
    (x : Matrix T dIn ℝ) : LeftDirs_fd κ n dIn dOut →ₗ[ℝ] Matrix T dOut ℝ where
  toFun η := fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) ((n : ℝ) • (x * E))
      ((n : ℝ) • (x * η.1)
        + ((trueData κ χ εg w g (x * E)).psi χ εg (x * E) ∘ₗ gateIncl κ n) η.2.1) * D
    + (χ (Fin.last L)).map ((n : ℝ) • (x * E)) * η.2.2
  map_add' η η' := by
    show fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) ((n : ℝ) • (x * E))
        ((n : ℝ) • (x * (η.1 + η'.1))
          + ((trueData κ χ εg w g (x * E)).psi χ εg (x * E) ∘ₗ gateIncl κ n) (η.2.1 + η'.2.1)) * D
      + (χ (Fin.last L)).map ((n : ℝ) • (x * E)) * (η.2.2 + η'.2.2) = _
    rw [Matrix.mul_add, smul_add, map_add (_ ∘ₗ gateIncl κ n), add_add_add_comm, map_add,
      Matrix.add_mul, Matrix.mul_add, add_add_add_comm]
  map_smul' c η := by
    show fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) ((n : ℝ) • (x * E))
        ((n : ℝ) • (x * (c • η.1))
          + ((trueData κ χ εg w g (x * E)).psi χ εg (x * E) ∘ₗ gateIncl κ n) (c • η.2.1)) * D
      + (χ (Fin.last L)).map ((n : ℝ) • (x * E)) * (c • η.2.2) = _
    rw [Matrix.mul_smul, smul_comm (n : ℝ) c, map_smul (_ ∘ₗ gateIncl κ n), ← smul_add, map_smul,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_add, RingHom.id_apply]

/-- A subspace is at most as large as its preimage under an injective map plus the codimension of
the range of the map. -/
private theorem finrank_le_comap_fd {P Q : Type*} [AddCommGroup P] [Module ℝ P]
    [FiniteDimensional ℝ P] [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]
    (F : Submodule ℝ P) (S : Q →ₗ[ℝ] P) (hS : Function.Injective S) {R : ℕ}
    (hR : Module.finrank ℝ Q + R = Module.finrank ℝ P) :
    Module.finrank ℝ F ≤ Module.finrank ℝ (F.comap S) + R := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq F (LinearMap.range S)
  have h2 := Submodule.finrank_le (F ⊔ LinearMap.range S)
  have h3 := LinearMap.finrank_range_of_inj hS
  have h4 : Module.finrank ℝ (F ⊓ LinearMap.range S : Submodule ℝ P)
      ≤ Module.finrank ℝ (F.comap S) := by
    rw [inf_comm, ← Submodule.map_comap_eq]
    exact Submodule.finrank_map_le _ _
  omega

/-- **Weights with few flat directions:** "it suffices to find weights at which the flat
directions in `𝓟` form a space of dimension at most `d (d - 1)/2 + layer symmetries`". -/
private theorem exists_finrank_flatOf_mhcFam_le_fd [DecidableEq T] (κ : Fin L → LayerSpec T d)
    (sym : Fin L → ℕ) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hd : 1 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ))) :
    ∃ θ₀ : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)),
      Module.finrank ℝ (flatOf (mhcFam (T := T) κ (.rms ε) εg n) θ₀)
        ≤ Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, sym ℓ
          + mhcRedundant n (Fintype.card d) L := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  have hχ : (HiddenNorm.rms ε).Pos := hε
  have : Nonempty T := ⟨t⟩
  -- weights at which the solutions of `Ψ = 0` are the layer symmetries, and ends of rank `d`
  obtain ⟨w, g, hw⟩ := exists_finrank_layerSolutions_mhc_le κ sym hn hε hεg hd t hfree
  obtain ⟨E, hE⟩ := (generically_rank_fd hIn).exists_mem
  obtain ⟨D', hD'⟩ := (generically_rank_fd hOut).exists_mem
  obtain ⟨D, hD⟩ : ∃ D : Matrix d dOut ℝ, D.rank = Fintype.card d :=
    ⟨D'ᵀ, by rw [Matrix.rank_transpose, hD']⟩
  -- "The rank is lower semicontinuous, so it suffices to study the directions for which the limit
  -- vanishes": one small `τ ≠ 0`
  obtain ⟨τ, hτ, hτ0⟩ := ((eventually_finrank_comap_flatOf_le (mhcFam (T := T) κ (.rms ε) εg n)
    (smallMhc κ E w g D) (leftDir_fd κ n) (limitMap_fd κ (.rms ε) εg E w g D)
    fun x η => tendsto_fderiv_mhcFam κ hκ hχ hεg hn E w g D x
      (η.1, gateIncl κ n η.2.1, η.2.2)).and self_mem_nhdsWithin).exists
  -- Lemma 7 with `m = n`: these directions are given by an antisymmetric matrix and by a solution
  -- of `Ψ = 0`
  have hlim : Module.finrank ℝ
      (⨅ x, LinearMap.ker (limitMap_fd κ (.rms ε) εg E w g D x) : Submodule ℝ _)
      ≤ (Normalization.rms (ε (Fin.last L))).dim (Fintype.card d) + Module.finrank ℝ
        (layerSolutions (.rms (ε (Fin.last L))) fun u =>
          (trueData κ (.rms ε) εg w g u).psi (.rms ε) εg u ∘ₗ gateIncl κ n) :=
    finrank_ends_le (hχ (Fin.last L)) hE hD (Nat.cast_pos.2 (by omega : 0 < n))
      (fun u => (trueData κ (.rms ε) εg w g u).psi (.rms ε) εg u ∘ₗ gateIncl κ n)
      (fun _ η => psi_trueData_bounded κ hκ hχ (fun h => by cases h) hεg hn w g (gateIncl κ n η)) _
      fun η hη x => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hη x)
  have hdim : (Normalization.rms (ε (Fin.last L))).dim (Fintype.card d)
      = Fintype.card d * (Fintype.card d - 1) / 2 := rfl
  -- the other flat directions add at most the codimension `R` of `𝓟`
  have h := finrank_le_comap_fd (flatOf (mhcFam (T := T) κ (.rms ε) εg n) (smallMhc κ E w g D τ))
    (leftDir_fd κ n τ) (leftDir_injective_fd κ n hτ0) (finrank_leftDirs_fd κ hn hL)
  exact ⟨smallMhc κ E w g D τ, by omega⟩

/-- **Theorem 5 for abstract layers:** at almost all weights the functional dimension of an mHC
network under pre-RMSNorm is the number of parameters minus `d (d - 1)/2`, minus the layer
symmetries, minus the number `R` of redundant connection parameters. -/
theorem ae_funDimOf_mhcFam [DecidableEq T] (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (hL : 1 ≤ L) (hd : 1 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ)))
    (μ : Measure (NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcFam κ (.rms ε) εg n) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, sym ℓ
          + mhcRedundant n (Fintype.card d) L)
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  have hF := fun x : Matrix T dIn ℝ =>
    analyticOnNhd_mhcFam (dOut := dOut) κ hκ (χ := .rms ε) hε hεg n x
  obtain ⟨θ₀, h0⟩ := exists_finrank_flatOf_mhcFam_le_fd κ sym hε hεg hn hL hd hIn hOut hsym t hfree
  have h1 := funDimOf_add_finrank_flatOf (mhcFam κ (.rms ε) εg n) θ₀ fun x =>
    (hF x θ₀ (Set.mem_univ _)).differentiableAt
  -- "As the outputs are analytic in the weights, the same bound then holds for almost all weights"
  filter_upwards [ae_funDimOf_mhcFam_le κ sym hε hεg hn hL hIn hsym μ,
    ae_funDimOf_ge μ (mhcFam κ (.rms ε) εg n) hF θ₀] with θ h2 h3
  omega

end HyperLatent
