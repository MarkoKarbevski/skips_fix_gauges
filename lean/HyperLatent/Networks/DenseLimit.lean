import HyperLatent.Networks.Families
import SkipsLean.Depth.SuffixRMS

/-!
# The dense network with small writes (Lemma 12, the step "Small writes")

Paper, Appendix C.4, proof of Lemma 12: "It suffices to show that the flat directions with
`Ċ_{L+1,j} = 0` for all `j`, and in the case (id) also `Ċ_k0 = 0` for `1 ≤ k ≤ L`, form a space of
dimension at most `dim 𝔤 + layer symmetries` […]. Replace every write by `τ` times itself. We write
the components of a direction at the other weights of the layers as `τ⁻¹` times new ones, and
`Ċ_k0 = τ⁻¹ ξ_k` and `Ċ_kj = τ⁻² ξ_kj` for `1 ≤ j < k ≤ L` […]. As `τ → 0`, the derivative of the
output converges to the expression of Lemma 7 with `m = 1`, `v = χ(u)` and

  `Ψ(u) = ∑_k (𝓛̇_k(v) + ξ_k D𝓛_k(v)[Dχ(u)[u]]) + ∑_{j<k} ξ_kj D𝓛_k(v)[Dχ(u)[𝓛_j(v)]]`,

where `ξ_k = 0` in the case (id). In the case (N) `Ψ` is bounded."

* `connDirs χ`: the directions `Ċ` with these zeros; the numbers `ξ_k`, `ξ_kj` are such a family.
* `densePsi κ χ w u`: the map `Ψ(u)`, linear in the components `(ẇ, ξ)`.
* `smallPoint`, `smallDir`: the parameters with the writes `τ W_write` and all `C_kj = 1`, and the
  rescaled direction.
* `tendsto_fderiv_denseFam`: the limit; `densePsi_bounded`: the bound in the case (N).

For other files: `denseOut_last_zero` and `denseOut_last_succ`, the recursion of the outputs.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

/-! ### Helpers: derivatives and bounded families -/

section Generic

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative in the first variable is the joint derivative along `(η, 0)`. -/
private theorem fderiv_fst_dnl {Φ : E → F → G} {a : E} {b : F}
    (h : DifferentiableAt ℝ (fun p : E × F => Φ p.1 p.2) (a, b)) (η : E) :
    fderiv ℝ (fun q => Φ q b) a η = fderiv ℝ (fun p : E × F => Φ p.1 p.2) (a, b) (η, 0) := by
  have h1 := h.hasFDerivAt.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a b)
  have h2 : HasFDerivAt (fun q => Φ q b) _ a := h1
  rw [h2.fderiv]
  rfl

/-- The derivative in the second variable is the joint derivative along `(0, η)`. -/
private theorem fderiv_snd_dnl {Φ : E → F → G} {a : E} {b : F}
    (h : DifferentiableAt ℝ (fun p : E × F => Φ p.1 p.2) (a, b)) (η : F) :
    fderiv ℝ (Φ a) b η = fderiv ℝ (fun p : E × F => Φ p.1 p.2) (a, b) (0, η) := by
  have h1 := h.hasFDerivAt.comp b (hasFDerivAt_prodMk_right (𝕜 := ℝ) a b)
  have h2 : HasFDerivAt (Φ a) _ b := h1
  rw [h2.fderiv]
  rfl

/-- The chain rule for a map of two variables along a curve. -/
private theorem hasDerivAt_two_dnl {Φ : E → F → G} {a : ℝ → E} {b : ℝ → F} {a' : E} {b' : F}
    (h : DifferentiableAt ℝ (fun p : E × F => Φ p.1 p.2) (a 0, b 0)) (ha : HasDerivAt a a' 0)
    (hb : HasDerivAt b b' 0) :
    HasDerivAt (fun s => Φ (a s) (b s))
      (fderiv ℝ (fun q => Φ q (b 0)) (a 0) a' + fderiv ℝ (Φ (a 0)) (b 0) b') 0 := by
  have h1 : HasDerivAt (fun s => Φ (a s) (b s))
      (fderiv ℝ (fun p : E × F => Φ p.1 p.2) (a 0, b 0) (a', b')) 0 :=
    h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (ha.prodMk hb) rfl
  rw [fderiv_fst_dnl h, fderiv_snd_dnl h, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact h1

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
/-- A continuous map is bounded on a bounded family of points of a proper space. -/
private theorem exists_norm_le_of_bounded_dnl [ProperSpace E] {ι : Type*} {g : E → G}
    (hg : Continuous g) {f : ι → E} {B : ℝ} (hf : ∀ i, ‖f i‖ ≤ B) : ∃ C, ∀ i, ‖g (f i)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, fun i => hC _ (mem_closedBall_zero_iff.2 (hf i))⟩

/-- For a `C¹` map `Φ` of two variables, the derivative at `(a, v)` along `(a', p)` is bounded if
`v` and `p` stay bounded. -/
private theorem exists_norm_fderiv_le_dnl [ProperSpace F] {ι : Type*} {Φ : E → F → G}
    (h : ContDiff ℝ 1 (fun p : E × F => Φ p.1 p.2)) (a a' : E) {v p : ι → F} {B B' : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ B) (hp : ∀ i, ‖p i‖ ≤ B') :
    ∃ C, ∀ i, ‖fderiv ℝ (fun q => Φ q (v i)) a a' + fderiv ℝ (Φ a) (v i) (p i)‖ ≤ C := by
  have hg : Continuous fun q : F × F =>
      fderiv ℝ (fun p : E × F => Φ p.1 p.2) (a, q.1) (a', q.2) := by
    have h1 := h.continuous_fderiv_apply one_ne_zero
    have h2 : Continuous fun q : F × F => (((a, q.1), (a', q.2)) : (E × F) × (E × F)) :=
      (continuous_const.prodMk continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
    have h3 := h1.comp h2
    exact h3
  obtain ⟨C, hC⟩ := exists_norm_le_of_bounded_dnl hg (f := fun i => (v i, p i)) fun i =>
    (Prod.norm_mk _ _).trans_le (max_le_max (hv i) (hp i))
  refine ⟨C, fun i => ?_⟩
  have hd := (h.differentiable one_ne_zero) (a, v i)
  rw [fderiv_fst_dnl hd, fderiv_snd_dnl hd, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact hC i

end Generic

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {L : ℕ}

omit [Fintype T] in
/-- The product rule for two matrix curves. -/
private theorem hasDerivAt_mul_dnl {A : ℝ → Matrix T d ℝ} {B : ℝ → Matrix d dOut ℝ}
    {A' : Matrix T d ℝ} {B' : Matrix d dOut ℝ} (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun τ => A τ * B τ) (A' * B 0 + A 0 * B') 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun c => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA a) b).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB b) c)
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact h

section Outputs

variable (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ) (f : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
  (C : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (u : Matrix T d ℝ)

omit [Fintype T] [Fintype d] in
/-- An output does not change after the layer that writes it. -/
private theorem denseOut_of_le_dnl {j : Fin (L + 1)} (ℓ : Fin (L + 1)) (h : j ≤ ℓ) :
    denseOut Lyr f C u ℓ j = denseOut Lyr f C u j j := by
  induction ℓ using Fin.induction with
  | zero => rw [Fin.le_zero_iff.1 h]
  | succ ℓ ih =>
    rcases h.eq_or_lt with rfl | hlt
    · rfl
    · rw [denseOut_succ_dns, Function.update_of_ne hlt.ne, ih (Fin.le_castSucc_iff.2 hlt)]

omit [Fintype T] [Fintype d] in
/-- The output `o_0 = u`. -/
theorem denseOut_last_zero : denseOut Lyr f C u (Fin.last L) 0 = u := by
  rw [denseOut_of_le_dnl _ _ _ _ _ (Fin.zero_le _), denseOut_zero_dns, Function.update_self]

omit [Fintype T] [Fintype d] in
/-- **The recursion of the outputs of the dense network,** all of them known:
`o_{k+1} = 𝓛_k(χ(∑_{j ≤ k} C_kj o_j))`. -/
theorem denseOut_last_succ (k : Fin L) : denseOut Lyr f C u (Fin.last L) k.succ
    = Lyr k (f k.castSucc (connRead C (denseOut Lyr f C u (Fin.last L)) k.castSucc)) := by
  rw [denseOut_of_le_dnl _ _ _ _ _ (Fin.le_last _), denseOut_succ_dns, Function.update_self]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k.castSucc := (Finset.mem_filter.1 hj).2
  rw [denseOut_of_le_dnl _ _ _ _ _ hj', denseOut_of_le_dnl _ _ _ _ _ (Fin.le_last j)]

end Outputs

/-- **The directions of the connections that are left after the rescalings:** the readout row does
not move, and without normalization the column of the embedding does not move either. -/
def connDirs (χ : HiddenNorm L) : Submodule ℝ (ConnIdx L → ℝ) where
  carrier := {Cd | (∀ j, Cd ⟨(Fin.last L, j), Fin.le_last j⟩ = 0)
    ∧ (χ = .none → ∀ k, Cd ⟨(k, 0), Fin.zero_le k⟩ = 0)}
  zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro C C' ⟨h, h0⟩ ⟨h', h0'⟩
    exact ⟨fun j => by rw [Pi.add_apply, h, h', add_zero], fun hχ k => by
      rw [Pi.add_apply, h0 hχ, h0' hχ, add_zero]⟩
  smul_mem' := by
    rintro c C ⟨h, h0⟩
    exact ⟨fun j => by rw [Pi.smul_apply, h, smul_zero], fun hχ k => by
      rw [Pi.smul_apply, h0 hχ, smul_zero]⟩

/-- The embedding and the first-order outputs of the layers when all of them read `u`: `o_0 = u` and
`o_j = 𝓛_j(χ(u))`, with the normalization `χ` of the layer. -/
noncomputable def firstOuts (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (w : LayerWts κ)
    (u : Matrix T d ℝ) : Fin (L + 1) → Matrix T d ℝ :=
  Fin.cons u fun j => (κ j).out (w j) ((χ j.castSucc).map u)

omit [Fintype T] [Fintype d] in
/-- What a row reads is additive in the connections. -/
private theorem connRead_connExtend_add_dnl (ξ ξ' : ConnIdx L → ℝ)
    (o : Fin (L + 1) → Matrix T d ℝ) (k : Fin (L + 1)) :
    connRead (connExtend (ξ + ξ')) o k
      = connRead (connExtend ξ) o k + connRead (connExtend ξ') o k := by
  simp only [connRead, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := (Finset.mem_filter.1 hj).2
  simp only [connExtend, Matrix.of_apply, dite_eq_left hj', Pi.add_apply, add_smul]

omit [Fintype T] [Fintype d] in
/-- What a row reads is homogeneous in the connections. -/
private theorem connRead_connExtend_smul_dnl (c : ℝ) (ξ : ConnIdx L → ℝ)
    (o : Fin (L + 1) → Matrix T d ℝ) (k : Fin (L + 1)) :
    connRead (connExtend (c • ξ)) o k = c • connRead (connExtend ξ) o k := by
  simp only [connRead, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := (Finset.mem_filter.1 hj).2
  simp only [connExtend, Matrix.of_apply, dite_eq_left hj', Pi.smul_apply, smul_assoc]

/-- **The map `Ψ(u)` of the proof of Lemma 12,** linear in the components `(ẇ, ξ)` of a direction at
the layers and at the connections: layer `k` contributes the derivative of its output in its
weights, and in its input along `Dχ(u)[∑_{j<k} ξ_kj o_j]`, with the normalization `χ` of the
layer. -/
noncomputable def densePsi (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (w : LayerWts κ)
    (u : Matrix T d ℝ) : (LayerWts κ × connDirs χ) →ₗ[ℝ] Matrix T d ℝ where
  toFun η := ∑ k : Fin L, (fderiv ℝ (fun q => (κ k).out q ((χ k.castSucc).map u)) (w k) (η.1 k)
    + fderiv ℝ ((κ k).out (w k)) ((χ k.castSucc).map u) (fderiv ℝ (χ k.castSucc).map u
        (connRead (connExtend (η.2 : ConnIdx L → ℝ)) (firstOuts κ χ w u) k.castSucc)))
  map_add' := by
    intro η η'
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, connRead_connExtend_add_dnl,
      map_add, map_add, map_add, add_add_add_comm]
  map_smul' := by
    intro c η
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply,
      connRead_connExtend_smul_dnl, map_smul, map_smul, map_smul, smul_add]

/-- The parameters with the writes `τ W_write^ℓ` and with all `C_kj = 1`. -/
def smallPoint (κ : Fin L → LayerSpec T d) (E : Matrix dIn d ℝ) (w : LayerWts κ)
    (D : Matrix d dOut ℝ) (τ : ℝ) : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) :=
  (E, (fun ℓ => ((w ℓ).1, τ • (w ℓ).2), 1), D)

/-- **The rescaled direction:** the components at the inner weights of the layers are multiplied by
`τ⁻¹`, `Ċ_k0` by `τ⁻¹` and `Ċ_kj`, `j ≥ 1`, by `τ⁻²`; those at `E`, `D` and the writes stay. -/
noncomputable def smallDir (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (τ : ℝ) :
    (Matrix dIn d ℝ × (LayerWts κ × connDirs χ) × Matrix d dOut ℝ) →ₗ[ℝ]
      NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) where
  toFun η := (η.1, (fun ℓ => (τ⁻¹ • (η.2.1.1 ℓ).1, (η.2.1.1 ℓ).2),
    fun q => (if q.1.2 = 0 then τ⁻¹ else (τ⁻¹) ^ 2) * (η.2.1.2 : ConnIdx L → ℝ) q), η.2.2)
  map_add' := by
    intro η η'
    refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun ℓ => Prod.ext ?_ rfl)
      (funext fun q => ?_)) rfl)
    · exact smul_add _ _ _
    · exact mul_add _ _ _
  map_smul' := by
    intro c η
    refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun ℓ => Prod.ext ?_ rfl)
      (funext fun q => ?_)) rfl)
    · exact smul_comm _ _ _
    · exact mul_left_comm _ _ _

/-! ### The step "Small writes": the network along the rescaled direction

With `s = τ σ`, the network at `smallPoint τ + s smallDir τ η` is, for `τ ≠ 0`, the dense network
with the weights `w + σ ẇ`, the connections `C_k0 = 1 + σ ξ_k0`, `C_kj = τ + σ ξ_kj` and the
embedding `E + s Ė`, by the rescalings of the columns. The outputs of its layers are analytic in
`(τ, σ)`, also at `τ = 0`. -/

section SmallWrites

variable (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (E : Matrix dIn d ℝ) (w : LayerWts κ)
  (x : Matrix T dIn ℝ) (Ed : Matrix dIn d ℝ) (wd : LayerWts κ) (ξ : ConnIdx L → ℝ)

/-- The connections `C_k0 = 1 + σ ξ_k0` and `C_kj = τ + σ ξ_kj` at `p = (τ, σ)`. -/
private noncomputable def lineConn_dnl (p : ℝ × ℝ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  Matrix.of fun k j => (if j = 0 then 1 else p.1) + p.2 * connExtend ξ k j

/-- The outputs `o_j` of the rescaled network at `p = (τ, σ)`. -/
private noncomputable def lineOut_dnl (p : ℝ × ℝ) : Fin (L + 1) → Matrix T d ℝ :=
  denseOut (lyr κ (w + p.2 • wd)) χ.map (lineConn_dnl ξ p) (x * (E + (p.1 * p.2) • Ed)) (Fin.last L)

variable {κ χ}

/-- The outputs of the rescaled network are analytic in `(τ, σ)`. -/
private theorem analyticOnNhd_lineOut_dnl
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hχ : χ.Pos) (j : Fin (L + 1)) :
    AnalyticOnNhd ℝ (fun p => lineOut_dnl κ χ E w x Ed wd ξ p j) Set.univ := by
  refine analyticOnNhd_denseOut hκ hχ (fun ℓ => ?_) (fun k j => ?_) ?_ _ _
  · exact analyticOnNhd_const.add (analyticOnNhd_snd.smul (analyticOnNhd_const (v := wd ℓ)))
  · have h1 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => if j = 0 then (1 : ℝ) else p.1) Set.univ := by
      split_ifs
      · exact analyticOnNhd_const
      · exact analyticOnNhd_fst
    exact h1.add (analyticOnNhd_snd.mul analyticOnNhd_const)
  · have h1 : AnalyticOnNhd ℝ (fun p : ℝ × ℝ => E + (p.1 * p.2) • Ed) Set.univ :=
      analyticOnNhd_const.add ((analyticOnNhd_fst.mul analyticOnNhd_snd).smul analyticOnNhd_const)
    exact Skips.analyticOnNhd_matrix_mul (analyticOnNhd_const (v := x)) h1

omit [Fintype T] in
/-- The output `o_0` of the rescaled network. -/
private theorem lineOut_zero_dnl (p : ℝ × ℝ) :
    lineOut_dnl κ χ E w x Ed wd ξ p 0 = x * (E + (p.1 * p.2) • Ed) :=
  denseOut_last_zero _ _ _ _

omit [Fintype T] in
/-- The recursion of the outputs of the rescaled network. -/
private theorem lineOut_succ_dnl (p : ℝ × ℝ) (k : Fin L) :
    lineOut_dnl κ χ E w x Ed wd ξ p k.succ = (κ k).out (w k + p.2 • wd k)
      ((χ k.castSucc).map
        (connRead (lineConn_dnl ξ p) (lineOut_dnl κ χ E w x Ed wd ξ p) k.castSucc)) :=
  denseOut_last_succ _ _ _ _ _

omit [Fintype T] in
/-- At `τ = σ = 0` every layer reads `u = x E`. -/
private theorem connRead_lineOut_zero_dnl (k : Fin (L + 1)) :
    connRead (lineConn_dnl ξ (0, 0)) (lineOut_dnl κ χ E w x Ed wd ξ (0, 0)) k = x * E := by
  unfold connRead
  rw [Finset.sum_eq_single 0]
  · rw [lineOut_zero_dnl, lineConn_dnl, Matrix.of_apply, ite_eq_left rfl, zero_mul, add_zero,
      one_smul, zero_mul, zero_smul, add_zero]
  · intro j _ hj
    rw [lineConn_dnl, Matrix.of_apply, ite_eq_right hj, zero_mul, add_zero, zero_smul]
  · exact fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.zero_le k⟩)).elim

omit [Fintype T] in
/-- At `τ = σ = 0` the outputs are those of Lemma 7: `o_0 = u` and `o_{k+1} = 𝓛_k(χ(u))`. -/
private theorem lineOut_at_zero_dnl (j : Fin (L + 1)) :
    lineOut_dnl κ χ E w x Ed wd ξ (0, 0) j = firstOuts κ χ w (x * E) j := by
  cases j using Fin.cases with
  | zero => rw [lineOut_zero_dnl, zero_mul, zero_smul, add_zero]; rfl
  | succ k => rw [lineOut_succ_dnl, connRead_lineOut_zero_dnl, zero_smul, add_zero]; rfl

/-- **The derivative of the reads in `σ` at `τ = σ = 0`** is `∑_{j ≤ k} ξ_kj o_j`: the outputs
`o_j`, `j ≥ 1`, are multiplied by `σ ξ_kj`, and `o_0 = u` does not move. -/
private theorem hasDerivAt_read_dnl
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hχ : χ.Pos) (k : Fin (L + 1)) :
    HasDerivAt (fun σ : ℝ => connRead (lineConn_dnl ξ (0, σ))
        (lineOut_dnl κ χ E w x Ed wd ξ (0, σ)) k)
      (connRead (connExtend ξ) (firstOuts κ χ w (x * E)) k) 0 := by
  unfold connRead
  refine HasDerivAt.fun_sum fun j _ => ?_
  rw [← lineOut_at_zero_dnl E w x Ed wd ξ j]
  -- the coefficient moves by `ξ_kj`
  have hc : HasDerivAt (fun σ : ℝ => lineConn_dnl ξ (0, σ) k j) (connExtend ξ k j) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (connExtend ξ k j)).const_add
      (if j = 0 then 1 else (0 : ℝ))
    rw [one_mul] at h1
    exact h1
  cases j using Fin.cases with
  | zero =>
    have h0 : ∀ σ : ℝ, lineOut_dnl κ χ E w x Ed wd ξ (0, σ) 0
        = lineOut_dnl κ χ E w x Ed wd ξ (0, 0) 0 := fun σ => by
      rw [lineOut_zero_dnl, lineOut_zero_dnl, zero_mul, zero_mul]
    simp only [h0]
    exact hc.smul_const _
  | succ i =>
    -- the output has some derivative, which is multiplied by `C_kj = 0`
    have ho : HasDerivAt (fun σ : ℝ => lineOut_dnl κ χ E w x Ed wd ξ (0, σ) i.succ)
        (fderiv ℝ (fun p => lineOut_dnl κ χ E w x Ed wd ξ p i.succ) (0, 0) (0, 1)) 0 :=
      ((analyticOnNhd_lineOut_dnl E w x Ed wd ξ hκ hχ i.succ (0, 0)
        (Set.mem_univ _)).differentiableAt.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))) rfl
    refine (hc.fun_smul ho).congr_deriv ?_
    have hz : lineConn_dnl ξ (0, 0) k i.succ = 0 := by
      rw [lineConn_dnl, Matrix.of_apply, ite_eq_right (Fin.succ_ne_zero i), zero_mul, add_zero]
    rw [hz, zero_smul, zero_add]

/-- **The derivative of the output of layer `k` in `σ` at `τ = σ = 0`** is the term of layer `k` in
`Ψ(u)`. -/
private theorem fderiv_lineOut_dnl
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hχ : χ.Pos) (k : Fin L) :
    fderiv ℝ (fun p => lineOut_dnl κ χ E w x Ed wd ξ p k.succ) (0, 0) (0, 1)
      = fderiv ℝ (fun q => (κ k).out q ((χ k.castSucc).map (x * E))) (w k) (wd k)
        + fderiv ℝ ((κ k).out (w k)) ((χ k.castSucc).map (x * E))
          (fderiv ℝ (χ k.castSucc).map (x * E)
            (connRead (connExtend ξ) (firstOuts κ χ w (x * E)) k.castSucc)) := by
  have h1 : HasDerivAt (fun σ : ℝ => lineOut_dnl κ χ E w x Ed wd ξ (0, σ) k.succ)
      (fderiv ℝ (fun p => lineOut_dnl κ χ E w x Ed wd ξ p k.succ) (0, 0) (0, 1)) 0 :=
    ((analyticOnNhd_lineOut_dnl E w x Ed wd ξ hκ hχ k.succ (0, 0)
      (Set.mem_univ _)).differentiableAt.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))) rfl
  refine h1.unique ?_
  simp only [lineOut_succ_dnl]
  -- the weights move along `ẇ_k`, and what the layer reads along `Dχ(u)[∑ ξ_kj o_j]`
  have ha : HasDerivAt (fun σ : ℝ => w k + σ • wd k) (wd k) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (wd k)).const_add (w k)
    rw [one_smul] at h
    exact h
  have hr0 := connRead_lineOut_zero_dnl (κ := κ) (χ := χ) E w x Ed wd ξ k.castSucc
  have hb := ((Normalization.analyticOnNhd_map (hχ k.castSucc) (x * E)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ)
      (hasDerivAt_read_dnl E w x Ed wd ξ hκ hχ k.castSucc) hr0.symm
  have h2 := hasDerivAt_two_dnl (Φ := (κ k).out)
    ((hκ k _ (Set.mem_univ _)).differentiableAt) ha hb
  simp only [Function.comp_apply, hr0, zero_smul, add_zero] at h2
  exact h2

omit [Fintype T] in
/-- **The network along the rescaled direction,** for `τ ≠ 0`: at `smallPoint τ + s smallDir τ η`
it is the rescaled network at `σ = s / τ`, and the readout reads `x (E + s Ė) + τ ∑_k o_{k+1}`. -/
private theorem denseFam_line_dnl (D : Matrix d dOut ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (η : Matrix dIn d ℝ × (LayerWts κ × connDirs χ) × Matrix d dOut ℝ) (s : ℝ) :
    denseFam κ χ (smallPoint κ E w D τ + s • smallDir κ χ τ η) x
      = (χ (Fin.last L)).map (x * (E + s • η.1)
          + τ • ∑ k : Fin L, lineOut_dnl κ χ E w x η.1 η.2.1.1 η.2.1.2 (τ, τ⁻¹ * s) k.succ)
        * (D + s • η.2.2) := by
  obtain ⟨Ed, ⟨wd, ξ⟩, Dd⟩ := η
  obtain ⟨lam, hlam0, hlams⟩ : ∃ lam : Fin (L + 1) → ℝ, lam 0 = 1 ∧ ∀ j, j ≠ 0 → lam j = τ :=
    ⟨fun j => if j = 0 then 1 else τ, ite_eq_left rfl, fun j hj => ite_eq_right hj⟩
  have hlam : ∀ j, lam j ≠ 0 := fun j => by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hlam0]; exact one_ne_zero
    · rw [hlams j hj]; exact hτ
  -- the network at the moved point, with its columns rescaled by `1, τ, …, τ`
  show denseEval (lyr κ fun ℓ => ((w ℓ).1 + s • τ⁻¹ • (wd ℓ).1, τ • (w ℓ).2 + s • (wd ℓ).2)) χ.map
      (connExtend (1 + s • fun q : ConnIdx L =>
        (if q.1.2 = 0 then τ⁻¹ else (τ⁻¹) ^ 2) * (ξ : ConnIdx L → ℝ) q))
      (E + s • Ed) (D + s • Dd) x = _
  rw [← denseEval_rescale_cols _ _ _ lam hlam]
  -- the layers: `τ⁻¹ f(R + s τ⁻¹ Ṙ, v) (τ W + s Ẇ) = f(R + σ Ṙ, v) (W + σ Ẇ)`
  have hL : (fun (ℓ : Fin L) v => (lam ℓ.succ)⁻¹ • lyr κ (fun ℓ =>
        ((w ℓ).1 + s • τ⁻¹ • (wd ℓ).1, τ • (w ℓ).2 + s • (wd ℓ).2)) ℓ v)
      = lyr κ (w + (τ⁻¹ * s) • wd) := by
    funext ℓ v
    rw [hlams _ (Fin.succ_ne_zero ℓ)]
    show τ⁻¹ • ((κ ℓ).f ((w ℓ).1 + s • τ⁻¹ • (wd ℓ).1) v * (τ • (w ℓ).2 + s • (wd ℓ).2))
      = (κ ℓ).f ((w ℓ).1 + (τ⁻¹ * s) • (wd ℓ).1) v * ((w ℓ).2 + (τ⁻¹ * s) • (wd ℓ).2)
    rw [← Matrix.mul_smul, smul_add, inv_smul_smul₀ hτ, smul_smul, smul_smul, mul_comm s]
  -- the connections
  have hC : ∀ k j, j ≤ k → (Matrix.of fun k j => lam j * connExtend (1 + s • fun q : ConnIdx L =>
        (if q.1.2 = 0 then τ⁻¹ else (τ⁻¹) ^ 2) * (ξ : ConnIdx L → ℝ) q) k j) k j
      = lineConn_dnl ξ (τ, τ⁻¹ * s) k j := by
    intro k j hj
    simp only [lineConn_dnl, connExtend, Matrix.of_apply, dite_eq_left hj, Pi.add_apply,
      Pi.one_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [hlam0, ite_eq_left rfl, ite_eq_left rfl]
      ring
    · rw [hlams j hj0, ite_eq_right hj0, ite_eq_right hj0]
      field_simp
  rw [hL, denseEval_congr _ _ hC, hlam0, inv_one, one_smul]
  -- the readout row does not move
  have hE : x * (E + s • Ed) = x * (E + (τ * (τ⁻¹ * s)) • Ed) := by
    rw [mul_inv_cancel_left₀ hτ]
  unfold denseEval
  rw [hE]
  change (χ (Fin.last L)).map (connRead (lineConn_dnl ξ (τ, τ⁻¹ * s))
    (lineOut_dnl κ χ E w x Ed wd ξ (τ, τ⁻¹ * s)) (Fin.last L)) * (D + s • Dd) = _
  congr 2
  have hrow : ∀ j, lineConn_dnl ξ (τ, τ⁻¹ * s) (Fin.last L) j = if j = 0 then 1 else τ := by
    intro j
    rw [lineConn_dnl, Matrix.of_apply, connExtend, Matrix.of_apply, dite_eq_left (Fin.le_last j),
      ξ.2.1 j, mul_zero, add_zero]
  unfold connRead
  rw [Finset.filter_true_of_mem fun j _ => Fin.le_last j, Fin.sum_univ_succ, hrow,
    ite_eq_left rfl, one_smul, lineOut_zero_dnl, Finset.smul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
  rw [hrow, ite_eq_right (Fin.succ_ne_zero k)]

end SmallWrites

/-- **The step "Small writes":** as `τ → 0`, the derivative of the output of the dense network at
`smallPoint` along the rescaled direction converges to the expression of Lemma 7 with `m = 1`. -/
theorem tendsto_fderiv_denseFam (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (E : Matrix dIn d ℝ) (w : LayerWts κ) (D : Matrix d dOut ℝ)
    (x : Matrix T dIn ℝ) (η : Matrix dIn d ℝ × (LayerWts κ × connDirs χ) × Matrix d dOut ℝ) :
    Tendsto (fun τ => fderiv ℝ (fun θ => denseFam κ χ θ x) (smallPoint κ E w D τ)
        (smallDir κ χ τ η)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) (x * E)
          (x * η.1 + densePsi κ χ w (x * E) η.2.1) * D
        + (χ (Fin.last L)).map (x * E) * η.2.2)) := by
  have hχa := Normalization.analyticOnNhd_map (T := T) (d := d) (hχ (Fin.last L))
  have hoa := fun k : Fin L =>
    analyticOnNhd_lineOut_dnl E w x η.1 η.2.1.1 (η.2.1.2 : ConnIdx L → ℝ) hκ hχ k.succ
  -- `r(τ)`: what the readout reads; `P_k(τ)`: the derivative of output `k` in `σ`
  obtain ⟨r, hr⟩ : ∃ r : ℝ → Matrix T d ℝ, ∀ τ, r τ = x * E + τ • ∑ k : Fin L,
      lineOut_dnl κ χ E w x η.1 η.2.1.1 η.2.1.2 (τ, 0) k.succ := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin L → ℝ → Matrix T d ℝ, ∀ k τ, P k τ = fderiv ℝ
      (fun p => lineOut_dnl κ χ E w x η.1 η.2.1.1 η.2.1.2 p k.succ) (τ, 0) (0, 1) :=
    ⟨_, fun _ _ => rfl⟩
  -- both are continuous
  have hline : Continuous fun τ : ℝ => ((τ, 0) : ℝ × ℝ) := continuous_id.prodMk continuous_const
  have hoc : ∀ k : Fin L, Continuous fun τ : ℝ =>
      lineOut_dnl κ χ E w x η.1 η.2.1.1 η.2.1.2 (τ, 0) k.succ :=
    fun k => (continuousOn_univ.1 (hoa k).continuousOn).comp hline
  have hrc : Continuous r := by
    have h1 : Continuous fun τ : ℝ => ∑ k : Fin L,
        lineOut_dnl κ χ E w x η.1 η.2.1.1 η.2.1.2 (τ, 0) k.succ :=
      continuous_finsetSum _ fun k _ => hoc k
    have h2 := (continuous_id.smul h1).const_add (x * E)
    exact h2.congr fun τ => (hr τ).symm
  have hPc : ∀ k, Continuous (P k) := by
    intro k
    have h1 := (((hoa k).contDiff (n := 1)).continuous_fderiv_apply one_ne_zero).comp
      (hline.prodMk (continuous_const (y := ((0, 1) : ℝ × ℝ))))
    exact h1.congr fun τ => (hP k τ).symm
  -- the derivative along the rescaled direction, for `τ ≠ 0`
  have hder : ∀ τ : ℝ, τ ≠ 0 → fderiv ℝ (fun θ => denseFam κ χ θ x) (smallPoint κ E w D τ)
      (smallDir κ χ τ η)
        = fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) (r τ)
            (x * η.1 + ∑ k, P k τ) * D
          + (χ (Fin.last L)).map (r τ) * η.2.2 := by
    intro τ hτ
    -- along the line, the outputs are `o_{k+1}(τ, τ⁻¹ s)`
    have ho : ∀ k : Fin L, HasDerivAt (fun s : ℝ =>
        lineOut_dnl κ χ E w x η.1 η.2.1.1 η.2.1.2 (τ, τ⁻¹ * s) k.succ) (τ⁻¹ • P k τ) 0 := by
      intro k
      have h1 : HasDerivAt (fun s : ℝ => ((τ, τ⁻¹ * s) : ℝ × ℝ)) (τ⁻¹ • ((0, 1) : ℝ × ℝ)) 0 := by
        have h2 := (hasDerivAt_const (0 : ℝ) τ).prodMk ((hasDerivAt_id (0 : ℝ)).const_mul τ⁻¹)
        rw [Prod.smul_mk, smul_zero, smul_eq_mul]
        exact h2
      have h3 := ((hoa k (τ, 0) (Set.mem_univ _)).differentiableAt.hasFDerivAt
        ).comp_hasDerivAt_of_eq (0 : ℝ) h1 (by rw [mul_zero])
      rw [hP, ← map_smul]
      exact h3
    -- what the readout reads moves along `x Ė + ∑ P_k(τ)`
    have hread : HasDerivAt (fun s : ℝ => x * (E + s • η.1) + τ • ∑ k : Fin L,
        lineOut_dnl κ χ E w x η.1 η.2.1.1 η.2.1.2 (τ, τ⁻¹ * s) k.succ)
        (x * η.1 + ∑ k, P k τ) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => x * E + s • (x * η.1)) (x * η.1) 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).smul_const (x * η.1)).const_add (x * E)
        rw [one_smul] at h
        exact h
      have h2 := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => ho k).const_smul τ
      rw [← Finset.smul_sum, smul_inv_smul₀ hτ] at h2
      have h3 := h1.add h2
      simp only [Matrix.mul_add, Matrix.mul_smul]
      exact h3
    have hr0 : r τ = x * (E + (0 : ℝ) • η.1) + τ • ∑ k : Fin L,
        lineOut_dnl κ χ E w x η.1 η.2.1.1 η.2.1.2 (τ, τ⁻¹ * 0) k.succ := by
      rw [hr, zero_smul, add_zero, mul_zero]
    have hD : HasDerivAt (fun s : ℝ => D + s • η.2.2) η.2.2 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const η.2.2).const_add D
      rw [one_smul] at h
      exact h
    have hRHS := hasDerivAt_mul_dnl (((hχa (r τ)
      (Set.mem_univ _)).differentiableAt.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hread hr0) hD
    have hval : fderiv ℝ (χ (Fin.last L)).map (r τ) (x * η.1 + ∑ k, P k τ) * (D + (0 : ℝ) • η.2.2)
        + (χ (Fin.last L)).map (x * (E + (0 : ℝ) • η.1) + τ • ∑ k : Fin L,
          lineOut_dnl κ χ E w x η.1 η.2.1.1 η.2.1.2 (τ, τ⁻¹ * 0) k.succ) * η.2.2
        = fderiv ℝ (χ (Fin.last L)).map (r τ) (x * η.1 + ∑ k, P k τ) * D
          + (χ (Fin.last L)).map (r τ) * η.2.2 := by
      rw [← hr0, zero_smul, add_zero]
    -- the same line in the space of the parameters
    have hl : HasDerivAt (fun s : ℝ => smallPoint κ E w D τ + s • smallDir κ χ τ η)
        (smallDir κ χ τ η) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const (smallDir κ χ τ η)).const_add
        (smallPoint κ E w D τ)
      rw [one_smul] at h
      exact h
    have hLHS := ((analyticOnNhd_denseFam hκ hχ x (smallPoint κ E w D τ)
      (Set.mem_univ _)).differentiableAt.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hl
        (by rw [zero_smul, add_zero])
    refine hLHS.unique ((hRHS.congr_deriv hval).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_))
    exact denseFam_line_dnl E w x D hτ η s
  -- the limit is the value at `τ = 0`
  have hr0 : r 0 = x * E := by rw [hr, zero_smul, add_zero]
  have hP0 : ∑ k, P k 0 = densePsi κ χ w (x * E) η.2.1 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hP]
    exact fderiv_lineOut_dnl E w x η.1 η.2.1.1 η.2.1.2 hκ hχ k
  have hcont : Continuous fun τ : ℝ =>
      fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) (r τ) (x * η.1 + ∑ k, P k τ) * D
        + (χ (Fin.last L)).map (r τ) * η.2.2 := by
    have h1 : Continuous fun τ : ℝ => ∑ k, P k τ := continuous_finsetSum _ fun k _ => hPc k
    have h2 := ((hχa.contDiff (n := 1)).continuous_fderiv_apply one_ne_zero).comp
      (hrc.prodMk (h1.const_add (x * η.1)))
    have h3 : Continuous fun τ : ℝ => (χ (Fin.last L)).map (r τ) :=
      (continuousOn_univ.1 hχa.continuousOn).comp hrc
    exact (h2.matrix_mul continuous_const).add (h3.matrix_mul continuous_const)
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [hr0, hP0] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (hder τ hτ).symm

omit [Fintype T] in
/-- For `τ ≠ 0` the rescaling of the directions is injective, and its range contains every direction
whose component at the connections lies in `connDirs χ`. -/
theorem smallDir_injective (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) {τ : ℝ} (hτ : τ ≠ 0) :
    Function.Injective (smallDir (dIn := dIn) (dOut := dOut) κ χ τ) := by
  rintro ⟨E, ⟨w, ξ⟩, D⟩ ⟨E', ⟨w', ξ'⟩, D'⟩ h
  -- the five components
  have hE : E = E' := congrArg Prod.fst h
  have hD : D = D' := congrArg (fun p => p.2.2) h
  have hw : ∀ ℓ, (τ⁻¹ • (w ℓ).1, (w ℓ).2) = (τ⁻¹ • (w' ℓ).1, (w' ℓ).2) :=
    fun ℓ => congrFun (congrArg (fun p => p.2.1.1) h) ℓ
  have hξ : ∀ q, (if q.1.2 = 0 then τ⁻¹ else (τ⁻¹) ^ 2) * (ξ : ConnIdx L → ℝ) q
      = (if q.1.2 = 0 then τ⁻¹ else (τ⁻¹) ^ 2) * (ξ' : ConnIdx L → ℝ) q :=
    fun q => congrFun (congrArg (fun p => p.2.1.2) h) q
  have hw' : w = w' := funext fun ℓ => Prod.ext
    (smul_right_injective _ (inv_ne_zero hτ) (Prod.ext_iff.1 (hw ℓ)).1)
    (Prod.ext_iff.1 (hw ℓ)).2
  have hξ' : ξ = ξ' := by
    refine Subtype.ext (funext fun q => mul_left_cancel₀ ?_ (hξ q))
    split_ifs
    · exact inv_ne_zero hτ
    · exact pow_ne_zero 2 (inv_ne_zero hτ)
  rw [hE, hD, hw', hξ']

omit [Fintype T] in
theorem mem_range_smallDir (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) {τ : ℝ} (hτ : τ ≠ 0)
    (η : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ))) (hη : η.2.1.2 ∈ connDirs χ) :
    ∃ η', smallDir κ χ τ η' = η := by
  obtain ⟨E, ⟨w, ξ⟩, D⟩ := η
  obtain ⟨h1, h2⟩ : (∀ j, ξ ⟨(Fin.last L, j), Fin.le_last j⟩ = 0)
    ∧ (χ = .none → ∀ k, ξ ⟨(k, 0), Fin.zero_le k⟩ = 0) := hη
  -- multiply the components back
  refine ⟨(E, (fun ℓ => (τ • (w ℓ).1, (w ℓ).2),
    ⟨fun q => (if q.1.2 = 0 then τ else τ ^ 2) * ξ q, fun j => ?_, fun hχ k => ?_⟩), D), ?_⟩
  · dsimp only
    rw [h1, mul_zero]
  · dsimp only
    rw [h2 hχ, mul_zero]
  · refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun ℓ => Prod.ext ?_ rfl)
      (funext fun q => ?_)) rfl)
    · exact inv_smul_smul₀ hτ _
    · show (if q.1.2 = 0 then τ⁻¹ else (τ⁻¹) ^ 2) * ((if q.1.2 = 0 then τ else τ ^ 2) * ξ q) = ξ q
      split_ifs
      · exact inv_mul_cancel_left₀ hτ _
      · rw [inv_pow]
        exact inv_mul_cancel_left₀ (pow_ne_zero 2 hτ) _

/-! ### The bound of `Ψ` under RMSNorm -/

section Bounded

variable {ε : ℝ}

/-- The numbers of one row `v` of RMSNorm, with `s = √(‖v‖²/d + ε)`: `s > 0`, the entries `v_i / s`
are at most `√d` in absolute value, and `(‖v‖²/d) / s² ≤ 1`. -/
private theorem rmsRow_facts_dnl (hε : 0 < ε) (v : d → ℝ) :
    0 < Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε)
      ∧ Real.sqrt ε ≤ Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε)
      ∧ (∀ i, |v i| ≤ Real.sqrt (Fintype.card d)
          * Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε))
      ∧ 0 ≤ (v ⬝ᵥ v) / (Fintype.card d : ℝ)
      ∧ (v ⬝ᵥ v) / (Fintype.card d : ℝ)
          ≤ Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + ε) ^ 2 := by
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
  have hq : 0 ≤ (v ⬝ᵥ v) / (Fintype.card d : ℝ) := div_nonneg hvv (Nat.cast_nonneg _)
  refine ⟨Real.sqrt_pos.2 (by linarith), Real.sqrt_le_sqrt (by linarith), fun i => ?_, hq, ?_⟩
  · have hd : 0 < (Fintype.card d : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
    -- `v_i² ≤ ‖v‖² ≤ d (‖v‖²/d + ε)`
    rw [← Real.sqrt_mul hd.le]
    refine Real.abs_le_sqrt ?_
    have h1 : v i * v i ≤ v ⬝ᵥ v :=
      Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
        (Finset.mem_univ i)
    rw [mul_add, mul_div_cancel₀ _ hd.ne', pow_two]
    nlinarith
  · rw [Real.sq_sqrt (by linarith)]
    linarith

/-- The values of RMSNorm are bounded. -/
private theorem norm_rmsNorm_le_dnl (hε : 0 < ε) (u : Matrix T d ℝ) :
    ‖Skips.rmsNorm ε u‖ ≤ Real.sqrt (Fintype.card d) := by
  refine (Matrix.norm_le_iff (Real.sqrt_nonneg _)).2 fun t i => ?_
  obtain ⟨hs, -, hv, -, -⟩ := rmsRow_facts_dnl hε (u t)
  show ‖(Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε))⁻¹ * u t i‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs, mul_comm]
  exact hv i

/-- **The derivative of RMSNorm is bounded, uniformly in the point.** -/
private theorem norm_fderiv_rmsNorm_le_dnl (hε : 0 < ε) (u U : Matrix T d ℝ) :
    ‖fderiv ℝ (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) u U‖
      ≤ (Real.sqrt ε)⁻¹ * (1 + Fintype.card d) * ‖U‖ := by
  classical
  have he : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  refine (Matrix.norm_le_iff (by positivity)).2 fun t i => ?_
  obtain ⟨hs, hse, hv, -, -⟩ := rmsRow_facts_dnl hε (u t)
  rw [Skips.fderiv_rmsNorm_apply hε]
  show ‖(Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε))⁻¹ * U t i
    - ((u t ⬝ᵥ U t) / (Fintype.card d : ℝ)
        * (Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε))⁻¹ ^ 3) * u t i‖ ≤ _
  have hd : 0 < (Fintype.card d : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  have hdd : Real.sqrt (Fintype.card d) * Real.sqrt (Fintype.card d) = Fintype.card d :=
    Real.mul_self_sqrt hd.le
  have hU : ∀ j, |U t j| ≤ ‖U‖ := fun j => Matrix.norm_apply_le_norm U
  generalize Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε) = s at *
  generalize Real.sqrt (Fintype.card d) = q at *
  -- `|⟨u_t, U_t⟩| ≤ d q s ‖U‖`
  have hdot : |u t ⬝ᵥ U t| ≤ Fintype.card d * (q * s * ‖U‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (q * s * ‖U‖) fun j _ => ?_).trans_eq ?_
    · rw [abs_mul]
      exact mul_le_mul (hv j) (hU j) (abs_nonneg _) ((abs_nonneg _).trans (hv j))
    · rw [nsmul_eq_mul, Finset.card_univ]
  -- so the second term is at most `d ‖U‖ / s`
  have h2 : |(u t ⬝ᵥ U t) / (Fintype.card d : ℝ) * s⁻¹ ^ 3 * u t i|
      ≤ s⁻¹ * Fintype.card d * ‖U‖ := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hd, abs_of_pos (pow_pos (inv_pos.2 hs) 3)]
    calc |u t ⬝ᵥ U t| / (Fintype.card d : ℝ) * s⁻¹ ^ 3 * |u t i|
        ≤ (q * s * ‖U‖) * s⁻¹ ^ 3 * (q * s) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hv i)
            (abs_nonneg _) (mul_nonneg ?_ (by positivity))
          · rw [div_le_iff₀ hd, mul_comm _ (Fintype.card d : ℝ)]
            exact hdot
          · exact mul_nonneg ((abs_nonneg _).trans (hv i)) (norm_nonneg _)
      _ = s⁻¹ * (q * q) * ‖U‖ := by field_simp
      _ = _ := by rw [hdd]
  have h1 : |s⁻¹ * U t i| ≤ s⁻¹ * ‖U‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hs)]
    exact mul_le_mul_of_nonneg_left (hU i) (inv_pos.2 hs).le
  rw [Real.norm_eq_abs]
  calc _ ≤ s⁻¹ * ‖U‖ + s⁻¹ * Fintype.card d * ‖U‖ := (abs_sub _ _).trans (add_le_add h1 h2)
    _ = s⁻¹ * ((1 + Fintype.card d) * ‖U‖) := by ring
    _ ≤ (Real.sqrt ε)⁻¹ * ((1 + Fintype.card d) * ‖U‖) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ he hse) (by positivity)
    _ = _ := by ring

/-- **`DN(u)[u]` is bounded:** its rows are those of `N(u)`, times `1 - (‖u_t‖²/d) / s²`. -/
private theorem norm_fderiv_rmsNorm_self_le_dnl (hε : 0 < ε) (u : Matrix T d ℝ) :
    ‖fderiv ℝ (Skips.rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) u u‖
      ≤ Real.sqrt (Fintype.card d) := by
  classical
  refine (Matrix.norm_le_iff (Real.sqrt_nonneg _)).2 fun t i => ?_
  obtain ⟨hs, -, hv, hq0, hq⟩ := rmsRow_facts_dnl hε (u t)
  rw [Skips.fderiv_rmsNorm_apply hε]
  show ‖(Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε))⁻¹ * u t i
    - ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ)
        * (Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε))⁻¹ ^ 3) * u t i‖ ≤ _
  generalize Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε) = s at *
  generalize (u t ⬝ᵥ u t) / (Fintype.card d : ℝ) = p at *
  have h1 : 0 ≤ 1 - p * s⁻¹ ^ 2 := by
    rw [inv_pow, ← div_eq_mul_inv, sub_nonneg, div_le_one (pow_pos hs 2)]
    exact hq
  have h2 : 1 - p * s⁻¹ ^ 2 ≤ 1 := by
    have := mul_nonneg hq0 (pow_nonneg (inv_pos.2 hs).le 2)
    linarith
  have e : s⁻¹ * u t i - p * s⁻¹ ^ 3 * u t i = (1 - p * s⁻¹ ^ 2) * (s⁻¹ * u t i) := by ring
  have h3 : |s⁻¹ * u t i| ≤ Real.sqrt (Fintype.card d) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs, mul_comm]
    exact hv i
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
  exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans h3

omit [Fintype T] in
/-- The value of `Ψ(u)`, a sum over the layers. -/
private theorem densePsi_apply_dnl (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (w : LayerWts κ)
    (u : Matrix T d ℝ) (η : LayerWts κ × connDirs χ) : densePsi κ χ w u η
      = ∑ k : Fin L, (fderiv ℝ (fun q => (κ k).out q ((χ k.castSucc).map u)) (w k) (η.1 k)
        + fderiv ℝ ((κ k).out (w k)) ((χ k.castSucc).map u) (fderiv ℝ (χ k.castSucc).map u
          (connRead (connExtend (η.2 : ConnIdx L → ℝ)) (firstOuts κ χ w u) k.castSucc))) := rfl

/-- **What the bound of `Ψ` uses of the normalizations `χ` of the layers:** the values of `χ`, the
derivatives `Dχ(u)` and the matrices `Dχ(u)[u]` are bounded. -/
private theorem densePsi_bounded_of_dnl (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} {B₀ B₁ B₂ : Fin L → ℝ}
    (hv : ∀ k, ∀ u : Matrix T d ℝ, ‖(χ k.castSucc).map u‖ ≤ B₀ k) (hB₁ : ∀ k, 0 ≤ B₁ k)
    (hD : ∀ k, ∀ u U : Matrix T d ℝ, ‖fderiv ℝ (χ k.castSucc).map u U‖ ≤ B₁ k * ‖U‖)
    (hDu : ∀ k, ∀ u : Matrix T d ℝ, ‖fderiv ℝ (χ k.castSucc).map u u‖ ≤ B₂ k) (w : LayerWts κ)
    (η : LayerWts κ × connDirs χ) : ∃ C : ℝ, ∀ u, ‖densePsi κ χ w u η‖ ≤ C := by
  obtain ⟨wd, ξ⟩ := η
  have hc1 := fun k : Fin L => (hκ k).contDiff (n := 1)
  -- `Dχ(u)[o_j]` is bounded: for `o_0 = u`, and for the bounded `o_j` with `j ≥ 1`
  have ho : ∀ (k : Fin L) (j : Fin (L + 1)), ∃ B : ℝ, ∀ u,
      ‖fderiv ℝ (χ k.castSucc).map u (firstOuts κ χ w u j)‖ ≤ B := by
    intro k j
    cases j using Fin.cases with
    | zero => exact ⟨B₂ k, hDu k⟩
    | succ i =>
      have hc : Continuous ((κ i).out (w i)) :=
        (hc1 i).continuous.comp (continuous_const.prodMk continuous_id)
      obtain ⟨B, hB⟩ := exists_norm_le_of_bounded_dnl hc (hv i)
      exact ⟨B₁ k * B, fun u => (hD k u _).trans (mul_le_mul_of_nonneg_left (hB u) (hB₁ k))⟩
  choose B hB using ho
  -- so the direction in which layer `k` moves its input is bounded
  have hp : ∀ k : Fin L, ∀ u, ‖fderiv ℝ (χ k.castSucc).map u
      (connRead (connExtend (ξ : ConnIdx L → ℝ)) (firstOuts κ χ w u) k.castSucc)‖
        ≤ ∑ j ∈ Finset.univ.filter (· ≤ k.castSucc),
          ‖connExtend (ξ : ConnIdx L → ℝ) k.castSucc j‖ * B k j := by
    intro k u
    rw [connRead, map_sum]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hB k j u) (norm_nonneg _)
  -- the term of layer `k` is a continuous function of `v` and of this direction
  have hk : ∀ k : Fin L, ∃ C : ℝ, ∀ u,
      ‖fderiv ℝ (fun q => (κ k).out q ((χ k.castSucc).map u)) (w k) (wd k)
        + fderiv ℝ ((κ k).out (w k)) ((χ k.castSucc).map u) (fderiv ℝ (χ k.castSucc).map u
          (connRead (connExtend (ξ : ConnIdx L → ℝ)) (firstOuts κ χ w u) k.castSucc))‖ ≤ C := by
    intro k
    have hck : ContDiff ℝ 1 (fun p : (κ k).Wt × Matrix T d ℝ => (κ k).out p.1 p.2) :=
      (hκ k).contDiff
    have h := exists_norm_fderiv_le_dnl (Φ := (κ k).out) hck (w k) (wd k) (hv k) (hp k)
    exact h
  choose C hC using hk
  refine ⟨∑ k, C k, fun u => ?_⟩
  rw [densePsi_apply_dnl]
  exact norm_sum_le_of_le _ fun k _ => hC k u

end Bounded

/-- "In the case (N) `Ψ` is bounded." -/
theorem densePsi_bounded (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (hN : χ ≠ .none) (w : LayerWts κ)
    (η : LayerWts κ × connDirs χ) : ∃ C : ℝ, ∀ u, ‖densePsi κ χ w u η‖ ≤ C := by
  cases χ with
  | none => exact absurd rfl hN
  | rms ε =>
    have hε : ∀ ℓ, 0 < ε ℓ := hχ
    -- `N(u)`, `DN(u)` and `DN(u)[u]` are bounded, for the RMSNorm of every layer
    have hv : ∀ (k : Fin L) (u : Matrix T d ℝ),
        ‖(Normalization.rms (ε k.castSucc)).map u‖ ≤ Real.sqrt (Fintype.card d) :=
      fun k => norm_rmsNorm_le_dnl (hε _)
    have hD : ∀ (k : Fin L) (u U : Matrix T d ℝ),
        ‖fderiv ℝ (Normalization.rms (ε k.castSucc)).map u U‖
          ≤ (Real.sqrt (ε k.castSucc))⁻¹ * (1 + Fintype.card d) * ‖U‖ :=
      fun k => norm_fderiv_rmsNorm_le_dnl (hε _)
    have hDu : ∀ (k : Fin L) (u : Matrix T d ℝ),
        ‖fderiv ℝ (Normalization.rms (ε k.castSucc)).map u u‖ ≤ Real.sqrt (Fintype.card d) :=
      fun k => norm_fderiv_rmsNorm_self_le_dnl (hε _)
    exact densePsi_bounded_of_dnl κ hκ (χ := .rms ε) (B₀ := fun _ => Real.sqrt (Fintype.card d))
      (B₁ := fun k => (Real.sqrt (ε k.castSucc))⁻¹ * (1 + Fintype.card d))
      (B₂ := fun _ => Real.sqrt (Fintype.card d)) hv (fun k => by positivity) hD hDu w η

end HyperLatent
