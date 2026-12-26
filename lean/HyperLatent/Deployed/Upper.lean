import HyperLatent.Deployed.Limit
import HyperLatent.Manifold.FunDim

/-!
# mHC as deployed: the redundant connection parameters

Paper, Appendix D.2, proof of Theorem 14, the step "Upper bound". The following directions are flat:
the change of basis with an antisymmetric matrix, which now moves every single stream `h_ℓ` along
`h_ℓ Y`; the layer symmetries; each scale `α` against its matrix `φ`, also at the end; in the layers
`2, …, L` the rows of `φ^res` and `β^res` in the space of the logits that the mixing map does not
see; in the first layer, where all streams are equal and `A_1 𝟏 = 𝟏`, all of `φ^res` and `β^res` and
the block differences of `φ^pre` and `φ^post`.

* `leftRedundant`: the number of redundant connection parameters of a layer; `sum_leftRedundant`:
  they add up to `connRedundant`.
* `finrank_leftGateDirs_add`: the directions that are left have this codimension.
* `ae_funDimOf_mhcFamWith_le`, `ae_funDimOf_mhcEndFam_le`: the upper bounds.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {n L : ℕ}

/-- **The redundant connection parameters of the layer `ℓ`,** if the mixing map does not see `r` of
the logits: three scales; in the first layer the `2 n (n - 1) d` block differences of `φ^pre` and
`φ^post`; and of the `n²` columns of `φ^res` and `β^res`, with `n d + 1` numbers each, all in the
first layer and `r` in the other layers, the last one included. -/
def leftRedundant (r n d : ℕ) {L : ℕ} (ℓ : Fin L) : ℕ :=
  3 + (if (ℓ : ℕ) = 0 then 2 * n * (n - 1) * d else 0)
    + (if (ℓ : ℕ) = 0 then n ^ 2 else r) * (n * d + 1)

/-- The redundant connection parameters of all layers add up to `connRedundant`. -/
theorem sum_leftRedundant (r n d : ℕ) (hL : 1 ≤ L) :
    ∑ ℓ : Fin L, leftRedundant r n d ℓ = connRedundant r n d L := by
  -- the first layer and the `L - 1` others
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  rw [Fin.sum_univ_succ, connRedundant, Nat.add_sub_cancel]
  have h0 : leftRedundant r n d (0 : Fin (m + 1))
      = n ^ 2 * (n * d + 1) + 2 * n * (n - 1) * d + 3 := by
    simp only [leftRedundant, Fin.val_zero, ite_true]
    ring
  have h1 : ∀ i : Fin m, leftRedundant r n d i.succ = r * (n * d + 1) + 3 := by
    intro i
    simp only [leftRedundant, Fin.val_succ, Nat.succ_ne_zero, ite_false]
    ring
  simp only [h0, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### The redundant directions of the connection parameters -/

/-- The redundant logits: all of them in the first layer, and those that the mixing map does not see
in the other layers. -/
private def logitRed_du (M : MixMap n) (first : Prop) [Decidable first] :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  if first then ⊤ else LinearMap.ker M.center

/-- **The redundant directions of the connection parameters** of the layer `ℓ`, up to the change
of `φ` that goes with a scale. -/
private noncomputable def layerRed_du (M : MixMap n) (d : Type) (ℓ : Fin L) :
    Submodule ℝ (GateIn n d) :=
  (gateRed_fd n d ((ℓ : ℕ) = 0)).prod ((gateRed_fd n d ((ℓ : ℕ) = 0)).prod
    ((rowsIn_fd (Fin n × d) (logitRed_du M ((ℓ : ℕ) = 0))).prod
      ((logitRed_du M ((ℓ : ℕ) = 0)).prod ⊤)))

/-- The redundant logits form a space of dimension `n²` in the first layer and `M.red` in the
others. -/
private theorem finrank_logitRed_du (M : MixMap n) (first : Prop) [Decidable first] :
    Module.finrank ℝ (logitRed_du M first) = if first then n ^ 2 else M.red := by
  rw [logitRed_du, finrank_ite_fd, M.finrank_ker, finrank_top, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, mul_one, pow_two]

/-- **The redundant directions of the layer `ℓ` form a space of dimension `leftRedundant`.** -/
private theorem finrank_layerRed_du (M : MixMap n) (hn : 1 ≤ n) (ℓ : Fin L) :
    Module.finrank ℝ (layerRed_du M d ℓ) = leftRedundant M.red n (Fintype.card d) ℓ := by
  rw [layerRed_du, finrank_submodule_prod_fd, finrank_submodule_prod_fd, finrank_submodule_prod_fd,
    finrank_submodule_prod_fd, finrank_rowsIn_fd, finrank_gateRed_fd hn, finrank_logitRed_du,
    finrank_top, Module.finrank_self, Fintype.card_prod, Fintype.card_fin, leftRedundant]
  split_ifs <;> ring

/-- The redundant logits: any matrix in the first layer, the kernel of `center` in the others. -/
private theorem mem_logitRed_du {M : MixMap n} {first : Prop} [Decidable first]
    {X : Matrix (Fin n) (Fin n) ℝ} : X ∈ logitRed_du M first ↔ (¬ first → M.center X = 0) := by
  rw [logitRed_du]
  by_cases h : first
  · rw [ite_eq_left h]
    exact ⟨fun _ h' => absurd h h', fun _ => trivial⟩
  · rw [ite_eq_right h]
    exact ⟨fun h' _ => h', fun h' => h' h⟩

/-- Every matrix of logits is one that is left, `center X`, plus a redundant one. -/
private theorem exists_split_logit_du (M : MixMap n) (first : Prop) [Decidable first]
    (X : Matrix (Fin n) (Fin n) ℝ) : ∃ Y, ∃ Z ∈ logitRed_du M first, Y + Z = X
      ∧ (first → Y = 0) ∧ M.center Y = Y := by
  by_cases h : first
  · exact ⟨0, X, mem_logitRed_du.2 fun h' => absurd h h', zero_add _, fun _ => rfl, map_zero _⟩
  · refine ⟨M.center X, X - M.center X, mem_logitRed_du.2 fun _ => ?_, add_sub_cancel _ _,
      fun h' => absurd h' h, M.center_center X⟩
    rw [map_sub, M.center_center, sub_self]

/-- A redundant matrix of logits among those that are left is zero. -/
private theorem logit_eq_zero_du {M : MixMap n} {first : Prop} [Decidable first]
    {X : Matrix (Fin n) (Fin n) ℝ} (h : X ∈ logitRed_du M first) (h0 : first → X = 0)
    (hc : M.center X = X) : X = 0 := by
  by_cases h' : first
  · exact h0 h'
  · rw [← hc]
    exact mem_logitRed_du.1 h h'

/-- **The redundant directions and those that are left are complements.** -/
private theorem isCompl_layerRed_du (M : MixMap n) (hn : 1 ≤ n) (ℓ : Fin L) :
    IsCompl (leftGateDirs M d ℓ) (layerRed_du M d ℓ) := by
  constructor
  · -- a direction in both spaces is zero, one component after the other
    refine Submodule.disjoint_def.2 fun ζ h h' => ?_
    obtain ⟨⟨h1, h2, h3⟩, h4, h6, h7⟩ := h
    obtain ⟨k1, k2, k3, k4, -⟩ := h'
    refine Prod.ext (gate_eq_zero_fd k1 h1 fun h0 => (h4 h0).1)
      (Prod.ext (gate_eq_zero_fd k2 h2 fun h0 => (h4 h0).2.1) (Prod.ext ?_ (Prod.ext ?_ h3)))
    · ext p e
      have h0 := logit_eq_zero_du (k3 p) (fun h0 => by rw [(h4 h0).2.2.1]; rfl) (h6 p)
      exact congrFun (congrFun h0 e.1) e.2
    · exact logit_eq_zero_du k4 (fun h0 => (h4 h0).2.2.2) h7
  · -- every direction is a sum, one component after the other
    refine codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun ζ => Submodule.mem_sup.2 ?_)
    obtain ⟨y1, z1, hz1, e1, hα1, hd1⟩ := exists_split_gate_fd hn ((ℓ : ℕ) = 0) ζ.1
    obtain ⟨y2, z2, hz2, e2, hα2, hd2⟩ := exists_split_gate_fd hn ((ℓ : ℕ) = 0) ζ.2.1
    choose Y Z hZ e3 hY hYc using fun p => exists_split_logit_du M ((ℓ : ℕ) = 0)
      (logitRow ζ.2.2.1 p)
    obtain ⟨Y', Z', hZ', e4, hY', hYc'⟩ := exists_split_logit_du M ((ℓ : ℕ) = 0) ζ.2.2.2.1
    refine ⟨(y1, y2, (Matrix.of fun p e => Y p e.1 e.2), Y', 0),
      ⟨⟨hα1, hα2, rfl⟩, fun h => ⟨hd1 h, hd2 h, ?_, hY' h⟩, hYc, hYc'⟩,
      (z1, z2, (Matrix.of fun p e => Z p e.1 e.2), Z', ζ.2.2.2.2),
      ⟨hz1, hz2, hZ, hZ', trivial⟩, ?_⟩
    · ext p e
      exact congrFun (congrFun (hY p h) e.1) e.2
    · refine Prod.ext e1 (Prod.ext e2 (Prod.ext ?_ (Prod.ext e4 (zero_add _))))
      ext p e
      exact congrFun (congrFun (e3 p) e.1) e.2

/-- The directions of the connection parameters of a layer that are left have the codimension
`leftRedundant`. -/
theorem finrank_leftGateDirs_add (M : MixMap n) (hn : 1 ≤ n) (ℓ : Fin L) :
    Module.finrank ℝ (leftGateDirs M d ℓ) + leftRedundant M.red n (Fintype.card d) ℓ
      = Module.finrank ℝ (GateIn n d) := by
  rw [← finrank_layerRed_du M hn ℓ]
  exact Submodule.finrank_add_eq_of_isCompl (isCompl_layerRed_du M hn ℓ)

/-! ### The redundant directions do not act -/

/-- The derivative of a mixing map vanishes along the logits that it does not see. -/
private theorem fderiv_mix_eq_zero_du (M : MixMap n) (Ω : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : M.center X = 0) : fderiv ℝ M.S Ω X = 0 := by
  ext i j
  -- `S` is constant on the line through `Ω` along `X`
  have h := hasDerivAt_line_apply (M.analytic Ω (Set.mem_univ Ω)).differentiableAt X i j
  have e : ∀ s : ℝ, M.S (Ω + s • X) = M.S Ω := fun s =>
    M.map_add Ω (s • X) (by rw [map_smul, hX, smul_zero])
  simp only [e] at h
  exact h.unique (hasDerivAt_const _ _)

/-- The rows of a derivative of a mixing map add up to zero, as its own rows add up to one. -/
private theorem sum_row_fderiv_mix_du (M : MixMap n) (Ω X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, fderiv ℝ M.S Ω X i j = 0 := by
  have h := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    hasDerivAt_line_apply (M.analytic Ω (Set.mem_univ Ω)).differentiableAt X i j
  simp only [M.sum_row] at h
  exact h.unique (hasDerivAt_const _ _)

/-- The change `Ȧ` of the mixing matrix of a token along the direction `ζ`, at the hidden state
`h`. -/
private noncomputable def mixMove_du (M : MixMap n) (εg : ℝ) (g ζ : GateIn n d)
    (h : Fin n → Matrix T d ℝ) (t : T) : Matrix (Fin n) (Fin n) ℝ :=
  fderiv ℝ M.S (logits_fd εg g h t)
    (Matrix.of fun r m => g.2.2.2.2 * (gateState εg h * ζ.2.2.1) t (r, m) + ζ.2.2.2.1 r m)

omit [Fintype T] in
/-- **The new streams do not see the redundant logits:** `Ȧ_ℓ h_{ℓ-1} = 0`. In the first layer all
streams are equal and the rows of `Ȧ_1` add up to zero; in the other layers `Ȧ_ℓ = 0`. -/
private theorem mixMove_mul_eq_zero_du (M : MixMap n) (εg : ℝ) (g : GateIn n d) {ζ : GateIn n d}
    {h : Fin n → Matrix T d ℝ} {u : Matrix T d ℝ} {ℓ : Fin L} (hh : (ℓ : ℕ) = 0 → ∀ i, h i = u)
    (hζ : ζ ∈ layerRed_du M d ℓ) (t : T) (i : Fin n) (k : d) :
    ∑ m, mixMove_du M εg g ζ h t i m * h m t k = 0 := by
  by_cases h0 : (ℓ : ℕ) = 0
  · simp only [hh h0, ← Finset.sum_mul]
    rw [mixMove_du, sum_row_fderiv_mix_du, zero_mul]
  · have e : (Matrix.of fun r m =>
        g.2.2.2.2 * (gateState εg h * ζ.2.2.1) t (r, m) + ζ.2.2.2.1 r m)
        = g.2.2.2.2 • ∑ p, gateState εg h t p • logitRow ζ.2.2.1 p + ζ.2.2.2.1 := by
      ext r m
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.mul_apply, smul_eq_mul, logitRow]
    have h1 : mixMove_du M εg g ζ h t = 0 := by
      refine fderiv_mix_eq_zero_du M _ ?_
      rw [e]
      exact LinearMap.mem_ker.1 (add_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ (LinearMap.mem_ker.2 (mem_logitRed_du.1 (hζ.2.2.1 p) h0))))
          (LinearMap.mem_ker.2 (mem_logitRed_du.1 hζ.2.2.2.1 h0)))
    simp only [h1, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]

/-! ### The hidden states along a flat direction -/

/-- A combination `c h` of the streams with weights that do not move moves with the change of
basis. -/
private theorem hasDerivAt_combine_du {Y : Matrix d d ℝ}
    {c : ℝ → T → Fin n → ℝ} {h : ℝ → Fin n → Matrix T d ℝ}
    (hc : ∀ t i, HasDerivAt (fun s => c s t i) 0 0)
    (hh : ∀ i, HasDerivAt (fun s => h s i) (h 0 i * Y) 0) :
    HasDerivAt (fun s => combine (c s) (h s)) (combine (c 0) (h 0) * Y) 0 := by
  refine hasDerivAt_entries_fd fun t k => ?_
  refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (hc t i).fun_mul (hasDerivAt_entry_fd (hh i) t k)).congr_deriv ?_
  simp only [combine, Matrix.mul_apply, Matrix.of_apply, zero_mul, zero_add, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- **A gate `σ(α ĥ φ + β)` does not move** along the direction in which `φ̇_(i) = -Y φ_(i)`, the
change of `φ` undoes that of the scale, and the rest `(ψ, β̇)` is not seen. -/
private theorem hasDerivAt_gate_du {εg : ℝ} (hεg : 0 < εg) {Y : Matrix d d ℝ} (hY : Yᵀ = -Y)
    {h : ℝ → Fin n → Matrix T d ℝ} (hh : ∀ i, HasDerivAt (fun s => h s i) (h 0 i * Y) 0)
    {e : ℝ → EndIn n d} {ζ : EndIn n d}
    (he : HasDerivAt e (gatePart_fd (e 0).1 (e 0).2.2 (Y, ζ)) 0) (hα : (e 0).2.2 ≠ 0)
    (hζ : gateState εg (h 0) * ζ.1 = 0 ∧ ζ.2.1 = 0) (t : T) (i : Fin n) :
    HasDerivAt (fun s => endGate εg (e s) (h s) t i) 0 0 := by
  have hφ : HasDerivAt (fun s => (e s).1) (-(blockRot_fd n Y * (e 0).1)
      - (ζ.2.2 / (e 0).2.2) • (e 0).1 + ζ.1) 0 := he.fst
  have hβ : HasDerivAt (fun s => (e s).2.1) ζ.2.1 0 := he.snd.fst
  have hα' : HasDerivAt (fun s => (e s).2.2) ζ.2.2 0 := he.snd.snd
  have h1 := (hasDerivAt_gateNum_fd (α := fun s => (e s).2.2) (φ := fun s => (e s).1)
    hα (hasDerivAt_gateState_fd hεg hY hh) hφ hα' t i).fun_add (hasDerivAt_pi.1 hβ i)
  have h2 := (Real.hasDerivAt_sigmoid _).comp (0 : ℝ) h1
  refine h2.congr_deriv ?_
  rw [hζ.1, hζ.2, Matrix.zero_apply, Pi.zero_apply, mul_zero, add_zero, mul_zero]

/-- **A layer along a flat direction.** If the streams move along `h_i Y`, the weights of the
layer undo the change of basis `Y` of its input, and the gates and the new streams do not see the
direction `ζ` of the connection parameters, the new streams move along `h'_i Y`. -/
private theorem hasDerivAt_step_du (M : MixMap n) (κ : LayerSpec T d)
    (hκ : AnalyticOnNhd ℝ (fun p : κ.Wt × Matrix T d ℝ => κ.out p.1 p.2) Set.univ)
    {ε εg : ℝ} (hε : 0 < ε) (hεg : 0 < εg) {Y : Matrix d d ℝ} (hY : Yᵀ = -Y)
    {h : ℝ → Fin n → Matrix T d ℝ} (hh : ∀ i, HasDerivAt (fun s => h s i) (h 0 i * Y) 0)
    {q : ℝ → κ.Wt} {q' : κ.Wt} (hq : HasDerivAt q q' 0)
    (hq' : ∀ v : Matrix T d ℝ, fderiv ℝ (fun p => κ.out p v) (q 0) q'
      + fderiv ℝ (κ.out (q 0)) v (v * Y) = κ.out (q 0) v * Y)
    {g : ℝ → GateIn n d} {ζ : GateIn n d} (hg : HasDerivAt g (gateMove_fd (g 0) (Y, ζ)) 0)
    (hα : (g 0).1.2.2 ≠ 0 ∧ (g 0).2.1.2.2 ≠ 0 ∧ (g 0).2.2.2.2 ≠ 0)
    (hpre : gateState εg (h 0) * ζ.1.1 = 0 ∧ ζ.1.2.1 = 0)
    (hpost : gateState εg (h 0) * ζ.2.1.1 = 0 ∧ ζ.2.1.2.1 = 0)
    (hmix : ∀ t i k, ∑ m, mixMove_du M εg (g 0) ζ (h 0) t i m * h 0 m t k = 0) (i : Fin n) :
    HasDerivAt (fun s => (mhcConnWith M.S εg (g s) (h s)).step (h s)
        (κ.out (q s) ((Normalization.rms ε).map
          ((mhcConnWith M.S εg (g s) (h s)).read (h s)))) i)
      ((mhcConnWith M.S εg (g 0) (h 0)).step (h 0)
        (κ.out (q 0) ((Normalization.rms ε).map
          ((mhcConnWith M.S εg (g 0) (h 0)).read (h 0)))) i * Y) 0 := by
  have hg1 : HasDerivAt (fun s => (g s).1)
      (gatePart_fd (g 0).1.1 (g 0).1.2.2 (Y, ζ.1)) 0 := hg.fst
  have hg2 : HasDerivAt (fun s => (g s).2.1)
      (gatePart_fd (g 0).2.1.1 (g 0).2.1.2.2 (Y, ζ.2.1)) 0 := hg.snd.fst
  have hφ3 : HasDerivAt (fun s => (g s).2.2.1) (-(blockRot_fd n Y * (g 0).2.2.1)
      - (ζ.2.2.2.2 / (g 0).2.2.2.2) • (g 0).2.2.1 + ζ.2.2.1) 0 := hg.snd.snd.fst
  have hβ3 : HasDerivAt (fun s => (g s).2.2.2.1) ζ.2.2.2.1 0 := hg.snd.snd.snd.fst
  have hα3 : HasDerivAt (fun s => (g s).2.2.2.2) ζ.2.2.2.2 0 := hg.snd.snd.snd.snd
  -- the read and write gates do not move
  have ha : ∀ t i, HasDerivAt (fun s => (mhcConnWith M.S εg (g s) (h s)).a t i) 0 0 := fun t i =>
    hasDerivAt_gate_du (e := fun s => (g s).1) hεg hY hh hg1 hα.1 hpre t i
  have hb : ∀ t i, HasDerivAt (fun s => (mhcConnWith M.S εg (g s) (h s)).b t i) 0 0 := fun t i =>
    ((hasDerivAt_gate_du (e := fun s => (g s).2.1) hεg hY hh hg2 hα.2.1 hpost t i).const_mul
      2).congr_deriv (mul_zero 2)
  -- the mixing matrix moves along `Ȧ`
  have hA : ∀ t i j, HasDerivAt (fun s => (mhcConnWith M.S εg (g s) (h s)).A t i j)
      (mixMove_du M εg (g 0) ζ (h 0) t i j) 0 := by
    intro t i j
    have h1 : HasDerivAt (fun s => logits_fd εg (g s) (h s) t) (Matrix.of fun r m =>
        (g 0).2.2.2.2 * (gateState εg (h 0) * ζ.2.2.1) t (r, m) + ζ.2.2.2.1 r m) 0 :=
      hasDerivAt_entries_fd fun r m =>
        (hasDerivAt_gateNum_fd (α := fun s => (g s).2.2.2.2) (φ := fun s => (g s).2.2.1)
          hα.2.2 (hasDerivAt_gateState_fd hεg hY hh) hφ3 hα3 t (r, m)).fun_add
            (hasDerivAt_entry_fd hβ3 r m)
    have h2 := (M.analytic (logits_fd εg (g 0) (h 0) t)
      (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    exact hasDerivAt_entry_fd h2 i j
  -- the input of the layer moves with the change of basis, and so does its output
  have hread : HasDerivAt (fun s => (mhcConnWith M.S εg (g s) (h s)).read (h s))
      ((mhcConnWith M.S εg (g 0) (h 0)).read (h 0) * Y) 0 := hasDerivAt_combine_du ha hh
  have ho : HasDerivAt (fun s => κ.out (q s)
      ((Normalization.rms ε).map ((mhcConnWith M.S εg (g s) (h s)).read (h s))))
      (κ.out (q 0) ((Normalization.rms ε).map
        ((mhcConnWith M.S εg (g 0) (h 0)).read (h 0))) * Y) 0 :=
    (hasDerivAt_comp_prod_fd (hκ _ (Set.mem_univ _)).differentiableAt hq
    (hasDerivAt_rmsNorm_fd hε hY hread)).congr_deriv (hq' _)
  refine hasDerivAt_entries_fd fun t k => ?_
  refine ((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    (hA t i j).fun_mul (hasDerivAt_entry_fd (hh j) t k)).fun_add
      ((hb t i).fun_mul (hasDerivAt_entry_fd ho t k))).congr_deriv ?_
  rw [Finset.sum_add_distrib, hmix t i k]
  simp only [Connections.step, Matrix.mul_apply, Matrix.of_apply, zero_mul,
    zero_add, Finset.sum_add_distrib, add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- **Every stream moves with the change of basis:** along a flat direction, every hidden state
`h_ℓ`, also the last one, moves along `h_ℓ Y`. This serves both ends. -/
private theorem hasDerivAt_mhcHidden_du (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    {Y : Matrix d d ℝ} (hY : Yᵀ = -Y)
    {m : ℝ → LayerWts κ × (Fin L → GateIn n d)} {w' : LayerWts κ} {ζ : Fin L → GateIn n d}
    {u : ℝ → Matrix T d ℝ} (hw : ∀ ℓ, HasDerivAt (fun s => (m s).1 ℓ) (w' ℓ) 0)
    (hu : HasDerivAt u (u 0 * Y) 0)
    (hstep : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) ((m 0).1 ℓ) (w' ℓ)
      + fderiv ℝ ((κ ℓ).out ((m 0).1 ℓ)) v (v * Y) = (κ ℓ).out ((m 0).1 ℓ) v * Y)
    (hg : ∀ ℓ, HasDerivAt (fun s => (m s).2 ℓ) (gateMove_fd ((m 0).2 ℓ) (Y, ζ ℓ)) 0)
    (hα : ∀ ℓ, ((m 0).2 ℓ).1.2.2 ≠ 0 ∧ ((m 0).2 ℓ).2.1.2.2 ≠ 0 ∧ ((m 0).2 ℓ).2.2.2.2 ≠ 0)
    (hζ : ∀ ℓ, ζ ℓ ∈ layerRed_du M d ℓ) (ℓ : Fin (L + 1)) (i : Fin n) :
    HasDerivAt (fun s => mhcHidden M.S κ (.rms ε) εg (m s) (u s) ℓ i)
      (mhcHidden M.S κ (.rms ε) εg (m 0) (u 0) ℓ i * Y) 0 := by
  induction ℓ using Fin.induction generalizing i with
  | zero => exact hu
  | succ ℓ ih =>
    -- in the first layer all streams are equal to the input
    have hfirst : (ℓ : ℕ) = 0 → ∀ i,
        mhcHidden M.S κ (.rms ε) εg (m 0) (u 0) ℓ.castSucc i = u 0 := by
      intro h0 i
      have h : ℓ.castSucc = 0 := Fin.ext h0
      rw [h]
      rfl
    have h := hasDerivAt_step_du M (κ ℓ) (hκ ℓ) (hε ℓ.castSucc) (hεg ℓ) hY ih (hw ℓ) (hstep ℓ)
      (hg ℓ) (hα ℓ) (gateRed_flat_fd hfirst (hζ ℓ).1) (gateRed_flat_fd hfirst (hζ ℓ).2.1)
      (fun t i k => mixMove_mul_eq_zero_du M (εg ℓ) ((m 0).2 ℓ) hfirst (hζ ℓ) t i k) i
    have e : ∀ s, mhcHidden M.S κ (.rms ε) εg (m s) (u s) ℓ.succ
        = (mhcConnWith M.S (εg ℓ) ((m s).2 ℓ)
            (mhcHidden M.S κ (.rms ε) εg (m s) (u s) ℓ.castSucc)).step
          (mhcHidden M.S κ (.rms ε) εg (m s) (u s) ℓ.castSucc) ((κ ℓ).out ((m s).1 ℓ)
            ((Normalization.rms (ε ℓ.castSucc)).map ((mhcConnWith M.S (εg ℓ) ((m s).2 ℓ)
              (mhcHidden M.S κ (.rms ε) εg (m s) (u s) ℓ.castSucc)).read
                (mhcHidden M.S κ (.rms ε) εg (m s) (u s) ℓ.castSucc)))) :=
      fun s => streamHidden_succ _ _ _ _ ℓ
    simp only [e]
    exact h

/-! ### The outputs along a flat direction -/

/-- **The direction of the layers and their connections** at `m` for the change of basis `Y`,
directions `v` of the weights and `ζ` of the connection parameters; the weights undo `Y` along
`ρ Y`. -/
private noncomputable def midMove_du (κ : Fin L → LayerSpec T d)
    (m : LayerWts κ × (Fin L → GateIn n d)) (ρ : ∀ ℓ, Matrix d d ℝ →ₗ[ℝ] (κ ℓ).Wt) :
    (Matrix d d ℝ × (LayerWts κ × (Fin L → GateIn n d))) →ₗ[ℝ]
      (LayerWts κ × (Fin L → GateIn n d)) where
  toFun p := (fun ℓ => ρ ℓ p.1 + p.2.1 ℓ, fun ℓ => gateMove_fd (m.2 ℓ) (p.1, p.2.2 ℓ))
  map_add' p p' := by
    refine Prod.ext (funext fun ℓ => ?_) (funext fun ℓ => ?_)
    · exact (congrArg (· + _) (map_add (ρ ℓ) _ _)).trans (add_add_add_comm _ _ _ _)
    · exact map_add (gateMove_fd (m.2 ℓ)) (p.1, p.2.2 ℓ) (p'.1, p'.2.2 ℓ)
  map_smul' c p := by
    refine Prod.ext (funext fun ℓ => ?_) (funext fun ℓ => ?_)
    · exact (congrArg (· + _) (map_smul (ρ ℓ) c _)).trans (smul_add _ _ _).symm
    · exact map_smul (gateMove_fd (m.2 ℓ)) c (p.1, p.2.2 ℓ)

omit [Fintype T] in
/-- Without a change of basis, the direction determines `v` and `ζ`. -/
private theorem midMove_zero_du (κ : Fin L → LayerSpec T d)
    (m : LayerWts κ × (Fin L → GateIn n d)) (ρ : ∀ ℓ, Matrix d d ℝ →ₗ[ℝ] (κ ℓ).Wt)
    {k : LayerWts κ × (Fin L → GateIn n d)} (h : midMove_du κ m ρ (0, k) = 0) : k = 0 := by
  have e2 : ∀ ℓ, ρ ℓ 0 + k.1 ℓ = 0 := fun ℓ => congrArg (fun p => p.1 ℓ) h
  have e3 : ∀ ℓ, gateMove_fd (m.2 ℓ) (0, k.2 ℓ) = 0 := fun ℓ => congrArg (fun p => p.2 ℓ) h
  simp only [map_zero, zero_add] at e2
  refine Prod.ext (funext e2) (funext fun ℓ => ?_)
  exact Prod.ext (gatePart_zero_fd _ _ (congrArg (fun g => g.1) (e3 ℓ)))
    (Prod.ext (gatePart_zero_fd _ _ (congrArg (fun g => g.2.1) (e3 ℓ)))
      (gatePart_zero_fd _ _ (congrArg (fun g => g.2.2) (e3 ℓ))))

/-- **The conditions on a flat direction** `(v, ζ)` at the weights `m`: the weights undo every
change of basis to first order along `ρ Y + v`, no scale is zero, and `ζ` is redundant. -/
private structure Flat_du (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (m : LayerWts κ × (Fin L → GateIn n d)) (ρ : ∀ ℓ, Matrix d d ℝ →ₗ[ℝ] (κ ℓ).Wt)
    (k : LayerWts κ × (Fin L → GateIn n d)) : Prop where
  step : ∀ ℓ (Y : Matrix d d ℝ) (v : Matrix T d ℝ),
    fderiv ℝ (fun q => (κ ℓ).out q v) (m.1 ℓ) (ρ ℓ Y + k.1 ℓ)
      + fderiv ℝ ((κ ℓ).out (m.1 ℓ)) v (v * Y) = (κ ℓ).out (m.1 ℓ) v * Y
  scale : ∀ ℓ, (m.2 ℓ).1.2.2 ≠ 0 ∧ (m.2 ℓ).2.1.2.2 ≠ 0 ∧ (m.2 ℓ).2.2.2.2 ≠ 0
  red : ∀ ℓ, k.2 ℓ ∈ layerRed_du M d ℓ

/-- The hidden states at the end move along `h_L Y`, on a line through the weights along a flat
direction. -/
private theorem Flat_du.hasDerivAt_hidden {M : MixMap n} {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    {m k : LayerWts κ × (Fin L → GateIn n d)} {ρ : ∀ ℓ, Matrix d d ℝ →ₗ[ℝ] (κ ℓ).Wt}
    (hk : Flat_du M κ m ρ k) {Y : Matrix d d ℝ} (hY : Yᵀ = -Y)
    (E : Matrix dIn d ℝ) (x : Matrix T dIn ℝ) (i : Fin n) :
    HasDerivAt (fun s : ℝ => mhcHidden M.S κ (.rms ε) εg (m + s • midMove_du κ m ρ (Y, k))
        (x * (E + s • (E * Y))) (Fin.last L) i)
      (mhcHidden M.S κ (.rms ε) εg (m + (0 : ℝ) • midMove_du κ m ρ (Y, k))
        (x * (E + (0 : ℝ) • (E * Y))) (Fin.last L) i * Y) 0 := by
  have h0 : m + (0 : ℝ) • midMove_du κ m ρ (Y, k) = m := by rw [zero_smul, add_zero]
  -- the input `u = x E` moves along `u Y`
  have hu : HasDerivAt (fun s : ℝ => x * (E + s • (E * Y)))
      (x * (E + (0 : ℝ) • (E * Y)) * Y) 0 := by
    have h := hasDerivAt_matrix_mul_fd (hasDerivAt_const (0 : ℝ) x) (hasDerivAt_line_fd E (E * Y))
    refine h.congr_deriv ?_
    rw [Matrix.zero_mul, zero_add, zero_smul, add_zero, Matrix.mul_assoc]
  exact hasDerivAt_mhcHidden_du M κ hκ hε hεg hY
    (m := fun s : ℝ => m + s • midMove_du κ m ρ (Y, k)) (w' := fun ℓ => ρ ℓ Y + k.1 ℓ) (ζ := k.2)
    (fun ℓ => hasDerivAt_line_fd (m.1 ℓ) (ρ ℓ Y + k.1 ℓ)) hu
    (by rw [h0]; exact fun ℓ v => hk.step ℓ Y v)
    (fun ℓ => by
      rw [h0]
      exact hasDerivAt_line_fd (m.2 ℓ) (gateMove_fd (m.2 ℓ) (Y, k.2 ℓ)))
    (by rw [h0]; exact hk.scale) hk.red (Fin.last L) i

/-- **The output does not move:** if the read state `v` at the end moves along `v Y` and `Ḋ = -Y D`,
then `χ(v) D` is constant to first order. -/
private theorem hasDerivAt_output_du {ε : ℝ} (hε : 0 < ε) {Y : Matrix d d ℝ} (hY : Yᵀ = -Y)
    {v : ℝ → Matrix T d ℝ} (hv : HasDerivAt v (v 0 * Y) 0) (D : Matrix d dOut ℝ) :
    HasDerivAt (fun s => (Normalization.rms ε).map (v s) * (D + s • (-(Y * D)))) 0 0 := by
  refine (hasDerivAt_matrix_mul_fd (hasDerivAt_rmsNorm_fd hε hY hv)
    (hasDerivAt_line_fd D (-(Y * D)))).congr_deriv ?_
  rw [zero_smul, add_zero, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]

/-- If a function is constant to first order on the line through `p` along `η`, its derivative along
`η` vanishes. -/
private theorem fderiv_eq_zero_of_line_du {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → F} {p η : P} (hf : DifferentiableAt ℝ f p)
    (h : HasDerivAt (fun s : ℝ => f (p + s • η)) 0 0) : fderiv ℝ f p η = 0 := by
  have h0 : p + (0 : ℝ) • η = p := by rw [zero_smul, add_zero]
  have h1 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • η) := by
    rw [h0]
    exact hf.hasFDerivAt
  exact (h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line_fd p η)).unique h

/-- **The directions of the upper bound are flat, for the sum of the streams at the end:**
`Ė = E Y`, `Ḋ = -Y D`, and a flat direction of the layers and their connections. -/
private theorem fderiv_mhcFamWith_eq_zero_du (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (θ : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)))
    {ρ : ∀ ℓ, Matrix d d ℝ →ₗ[ℝ] (κ ℓ).Wt} {k : LayerWts κ × (Fin L → GateIn n d)}
    (hk : Flat_du M κ θ.2.1 ρ k) {Y : Matrix d d ℝ} (hY : Yᵀ = -Y) (x : Matrix T dIn ℝ) :
    fderiv ℝ (fun θ => mhcFamWith M.S κ (.rms ε) εg θ x) θ
      (θ.1 * Y, midMove_du κ θ.2.1 ρ (Y, k), -(Y * θ.2.2)) = 0 := by
  refine fderiv_eq_zero_of_line_du ((analyticOnNhd_mhcFamWith M κ hκ (χ := .rms ε) hε hεg x) θ
    (Set.mem_univ _)).differentiableAt ?_
  -- the sum of the streams moves with `Y`
  have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    hk.hasDerivAt_hidden hκ hε hεg hY θ.1 x i
  exact hasDerivAt_output_du (hε (Fin.last L)) hY (h.congr_deriv (Matrix.sum_mul _ _ _).symm) θ.2.2

/-- **The directions of the upper bound are flat, for gates at the end:** the matrix `φ` at the end
moves along `φ̇_(i) = -Y φ_(i)` and the change that undoes that of its scale. -/
private theorem fderiv_mhcEndFam_eq_zero_du (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (hεe : 0 < εe) (θ : NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d))
    {ρ : ∀ ℓ, Matrix d d ℝ →ₗ[ℝ] (κ ℓ).Wt} {k : LayerWts κ × (Fin L → GateIn n d)}
    (hk : Flat_du M κ θ.2.1.1 ρ k) (hα : θ.2.1.2.2.2 ≠ 0) (a : ℝ)
    {Y : Matrix d d ℝ} (hY : Yᵀ = -Y) (x : Matrix T dIn ℝ) :
    fderiv ℝ (fun θ => mhcEndFam M.S κ (.rms ε) εg εe θ x) θ
      (θ.1 * Y, (midMove_du κ θ.2.1.1 ρ (Y, k),
        gatePart_fd θ.2.1.2.1 θ.2.1.2.2.2 (Y, (0, 0, a))), -(Y * θ.2.2)) = 0 := by
  refine fderiv_eq_zero_of_line_du ((analyticOnNhd_mhcEndFam M κ hκ (χ := .rms ε) hε hεg hεe x) θ
    (Set.mem_univ _)).differentiableAt ?_
  have h := fun i => hk.hasDerivAt_hidden hκ hε hεg hY θ.1 x i
  -- the gates at the end do not move
  have h0 : θ.2.1.2 + (0 : ℝ) • gatePart_fd θ.2.1.2.1 θ.2.1.2.2.2 (Y, (0, 0, a)) = θ.2.1.2 := by
    rw [zero_smul, add_zero]
  have hc := hasDerivAt_gate_du (ζ := (0, 0, a)) (e := fun s : ℝ => θ.2.1.2
      + s • gatePart_fd θ.2.1.2.1 θ.2.1.2.2.2 (Y, (0, 0, a))) hεe hY h
    (by rw [h0]; exact hasDerivAt_line_fd _ _) (by rw [h0]; exact hα)
    ⟨Matrix.mul_zero _, rfl⟩
  -- so the combination `c h_L` moves with `Y`
  exact hasDerivAt_output_du (hε (Fin.last L)) hY (hasDerivAt_combine_du hc h) θ.2.2

/-! ### The upper bounds -/

/-- **The count of the flat directions of a network:** if `Ė = E Y`, `Ḋ = -Y D` with any
antisymmetric `Y` and a direction `Ψ (Y, k)` of the middle part are flat, `E` has rank `d`, and
`Ψ (0, k)` determines `k ∈ N`, there are `d (d - 1)/2 + dim N` independent flat directions. -/
private theorem funDimOf_add_le_du {Mid N : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
    [FiniteDimensional ℝ Mid] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (F : NetParams d dIn dOut Mid → Matrix T dIn ℝ → Matrix T dOut ℝ)
    (θ : NetParams d dIn dOut Mid) (hF : ∀ x, DifferentiableAt ℝ (fun θ => F θ x) θ)
    (hE : θ.1.rank = Fintype.card d) (Ψ : (Matrix d d ℝ × N) →ₗ[ℝ] Mid)
    (hΨ : ∀ k, Ψ (0, k) = 0 → k = 0)
    (hflat : ∀ Y : Matrix d d ℝ, Yᵀ = -Y → ∀ k x,
      fderiv ℝ (fun θ => F θ x) θ (θ.1 * Y, Ψ (Y, k), -(Y * θ.2.2)) = 0) :
    Skips.funDimOf F θ + (Fintype.card d * (Fintype.card d - 1) / 2 + Module.finrank ℝ N)
      ≤ Module.finrank ℝ (NetParams d dIn dOut Mid) := by
  classical
  let Φ : ((Skips.antisymmetric d) × N) →ₗ[ℝ] NetParams d dIn dOut Mid :=
    { toFun := fun p => (θ.1 * (p.1 : Matrix d d ℝ), Ψ ((p.1 : Matrix d d ℝ), p.2),
        -((p.1 : Matrix d d ℝ) * θ.2.2))
      map_add' := fun p p' => Prod.ext (Matrix.mul_add _ _ _)
        (Prod.ext (map_add Ψ ((p.1 : Matrix d d ℝ), p.2) ((p'.1 : Matrix d d ℝ), p'.2))
          ((congrArg Neg.neg (Matrix.add_mul _ _ _)).trans (neg_add _ _)))
      map_smul' := fun c p => Prod.ext (Matrix.mul_smul _ _ _)
        (Prod.ext (map_smul Ψ c ((p.1 : Matrix d d ℝ), p.2))
          ((congrArg Neg.neg (Matrix.smul_mul _ _ _)).trans (smul_neg _ _).symm)) }
  -- the change of basis is seen at `E`, the rest at the middle part
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    have e : Φ p = 0 := LinearMap.mem_ker.1 hp
    obtain ⟨Ep, hEp⟩ : ∃ Ep : Matrix d dIn ℝ, Ep * θ.1 = 1 :=
      Matrix.vecMul_surjective_iff_exists_left_inverse.1
        (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
    have e1 : θ.1 * (p.1 : Matrix d d ℝ) = 0 :=
      congrArg (fun η : NetParams d dIn dOut Mid => η.1) e
    have hY : (p.1 : Matrix d d ℝ) = 0 := by
      rw [← Matrix.one_mul (p.1 : Matrix d d ℝ), ← hEp, Matrix.mul_assoc, e1, Matrix.mul_zero]
    have e2 : Ψ ((p.1 : Matrix d d ℝ), p.2) = 0 :=
      congrArg (fun η : NetParams d dIn dOut Mid => η.2.1) e
    rw [hY] at e2
    exact Prod.ext (Subtype.ext hY) (hΨ _ e2)
  have h := funDimOf_add_finrank_le F θ hF (LinearMap.range Φ) (by
    rintro _ ⟨p, rfl⟩ x
    exact hflat _ p.1.2 p.2 x)
  rwa [LinearMap.finrank_range_of_inj hΦ, Module.finrank_prod, Skips.finrank_antisymmetric] at h

/-- The directions of the layers and their connections of the upper bound: a symmetry `v_ℓ ∈ V_ℓ`
and a redundant direction `ζ_ℓ` for every layer. -/
private abbrev MidDirs_du (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (V : ∀ ℓ, Submodule ℝ (κ ℓ).Wt) : Type :=
  (∀ ℓ, V ℓ) × ∀ ℓ : Fin L, layerRed_du M d ℓ

/-- The inclusion of these directions into all directions. -/
private def midIncl_du (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (V : ∀ ℓ, Submodule ℝ (κ ℓ).Wt) :
    MidDirs_du M κ V →ₗ[ℝ] (LayerWts κ × (Fin L → GateIn n d)) where
  toFun k := (fun ℓ => (k.1 ℓ : (κ ℓ).Wt), fun ℓ => (k.2 ℓ : GateIn n d))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype T] [Fintype d] in
/-- The inclusion is injective. -/
private theorem midIncl_eq_zero_du (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (V : ∀ ℓ, Submodule ℝ (κ ℓ).Wt) {k : MidDirs_du M κ V} (h : midIncl_du M κ V k = 0) :
    k = 0 := by
  have h1 : ∀ ℓ, (k.1 ℓ : (κ ℓ).Wt) = 0 := fun ℓ => congrArg (fun p => p.1 ℓ) h
  have h2 : ∀ ℓ, (k.2 ℓ : GateIn n d) = 0 := fun ℓ => congrArg (fun p => p.2 ℓ) h
  exact Prod.ext (funext fun ℓ => Subtype.ext (h1 ℓ)) (funext fun ℓ => Subtype.ext (h2 ℓ))

omit [Fintype T] in
/-- The number of these directions is at least the number of the layer symmetries plus
`connRedundant`. -/
private theorem le_finrank_midDirs_du (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (V : ∀ ℓ, Submodule ℝ (κ ℓ).Wt) {sym : Fin L → ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hV : ∀ ℓ, sym ℓ ≤ Module.finrank ℝ (V ℓ)) :
    ∑ ℓ, sym ℓ + connRedundant M.red n (Fintype.card d) L
      ≤ Module.finrank ℝ (MidDirs_du M κ V) := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    ← sum_leftRedundant M.red n (Fintype.card d) hL]
  simp only [finrank_layerRed_du M hn]
  exact Nat.add_le_add_right (Finset.sum_le_sum fun ℓ _ => hV ℓ) _

/-- **The flat directions of the layers at generic weights:** spaces `V_ℓ` of symmetries and maps
`ρ_ℓ` for the change of basis, so that every direction of `MidDirs_du` is flat. -/
private theorem exists_flat_du (M : MixMap n) (κ : Fin L → LayerSpec T d) {sym : Fin L → ℕ}
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (m : LayerWts κ × (Fin L → GateIn n d))
    (hm : ∀ ℓ, (∃ V : Submodule ℝ (κ ℓ).Wt, sym ℓ ≤ Module.finrank ℝ V
        ∧ ∀ η ∈ V, ∀ v, fderiv ℝ (fun q' => (κ ℓ).out q' v) (m.1 ℓ) η = 0)
        ∧ (m.2 ℓ).1.2.2 ≠ 0 ∧ (m.2 ℓ).2.1.2.2 ≠ 0 ∧ (m.2 ℓ).2.2.2.2 ≠ 0) :
    ∃ (V : ∀ ℓ, Submodule ℝ (κ ℓ).Wt) (ρ : ∀ ℓ, Matrix d d ℝ →ₗ[ℝ] (κ ℓ).Wt),
      (∀ ℓ, sym ℓ ≤ Module.finrank ℝ (V ℓ))
        ∧ ∀ k : MidDirs_du M κ V, Flat_du M κ m ρ (midIncl_du M κ V k) := by
  choose V hVdim hVflat using fun ℓ => (hm ℓ).1
  choose ρ hρ using fun ℓ => (hsym ℓ).changeOfBasis (m.1 ℓ)
  refine ⟨V, ρ, hVdim, fun k => ⟨fun ℓ Y v => ?_, fun ℓ => (hm ℓ).2, fun ℓ => (k.2 ℓ).2⟩⟩
  show fderiv ℝ (fun q => (κ ℓ).out q v) (m.1 ℓ) (ρ ℓ Y + (k.1 ℓ : (κ ℓ).Wt)) + _ = _
  rw [map_add, hVflat ℓ _ (k.1 ℓ).2 v, add_zero]
  exact hρ ℓ Y v

/-- The parameters without the gates at the end, as a linear map of the parameters. -/
private def netFront_du (κ : Fin L → LayerSpec T d) (n : ℕ) :
    NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d) →ₗ[ℝ]
      NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) where
  toFun θ := (θ.1, θ.2.1.1, θ.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype T] in
/-- The middle part of the parameters of mHC with gates at the end has finite dimension. -/
private theorem finiteDimensional_mid_du (κ : Fin L → LayerSpec T d) (n : ℕ) :
    FiniteDimensional ℝ ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d) := by
  have h1 : FiniteDimensional ℝ (LayerWts κ × (Fin L → GateIn n d)) := inferInstance
  have h2 : FiniteDimensional ℝ (EndIn n d) := inferInstance
  exact Module.Finite.prod

/-- The scale of the gates at the end, as a linear map of the parameters. -/
private def endScale_du (κ : Fin L → LayerSpec T d) (n : ℕ) :
    NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d) →ₗ[ℝ] ℝ where
  toFun θ := θ.2.1.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The upper bound for mHC with a mixing map and the sum of the streams at the end.** -/
theorem ae_funDimOf_mhcFamWith_le (M : MixMap n) (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (hL : 1 ≤ L) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ))
    (μ : Measure (NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcFamWith M.S κ (.rms ε) εg) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, sym ℓ
          + connRedundant M.red n (Fintype.card d) L)
      ≤ Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  filter_upwards [(generically_good_fd κ sym hIn hsym).ae μ] with θ hθ
  obtain ⟨V, ρ, hV, hk⟩ := exists_flat_du M κ hsym θ.2.1 hθ.2
  have h := funDimOf_add_le_du (mhcFamWith M.S κ (.rms ε) εg) θ
    (fun x => (analyticOnNhd_mhcFamWith M κ hκ (χ := .rms ε) hε hεg x θ
      (Set.mem_univ _)).differentiableAt) hθ.1
    (midMove_du κ θ.2.1 ρ ∘ₗ LinearMap.prodMap LinearMap.id (midIncl_du M κ V))
    (fun k h => midIncl_eq_zero_du M κ V (midMove_zero_du κ θ.2.1 ρ h))
    (fun Y hY k x => fderiv_mhcFamWith_eq_zero_du M κ hκ hε hεg θ (hk k) hY x)
  have h' := le_finrank_midDirs_du M κ V hn hL hV
  omega

/-- **The upper bound for mHC with a mixing map and gates at the end:** the scale `α` of the gates
at the end is redundant as well. -/
theorem ae_funDimOf_mhcEndFam_le (M : MixMap n) (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (hεe : 0 < εe) (hn : 1 ≤ n) (hL : 1 ≤ L) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ))
    (μ : Measure (NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcEndFam M.S κ (.rms ε) εg εe) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, sym ℓ
          + (connRedundant M.red n (Fintype.card d) L + 1))
      ≤ Module.finrank ℝ
        (NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d)) := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  have := finiteDimensional_mid_du κ n
  -- generic weights: as before, and the scale at the end does not vanish
  have h1 := generically_coord_fd (generically_good_fd (n := n) (dOut := dOut) κ sym hIn hsym)
    (netFront_du κ n) fun θ => ⟨(θ.1, (θ.2.1, 0), θ.2.2), rfl⟩
  have h2 : Generically fun a : ℝ => a ≠ 0 :=
    ⟨fun a => a, analyticOnNhd_id, ⟨1, one_ne_zero⟩, fun _ h => h⟩
  have h3 := generically_coord_fd h2 (endScale_du (dIn := dIn) (dOut := dOut) κ n)
    fun a => ⟨(0, (0, (0, 0, a)), 0), rfl⟩
  filter_upwards [(h1.and h3).ae μ] with θ hθ
  obtain ⟨⟨hE, hm⟩, hα⟩ := hθ
  obtain ⟨V, ρ, hV, hk⟩ := exists_flat_du M κ hsym θ.2.1.1 hm
  -- the middle part: the layers and their connections, and the scale at the end
  let Ψ : (Matrix d d ℝ × (MidDirs_du M κ V × ℝ)) →ₗ[ℝ]
      ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d) :=
    (midMove_du κ θ.2.1.1 ρ ∘ₗ LinearMap.prodMap LinearMap.id
      (midIncl_du M κ V ∘ₗ LinearMap.fst ℝ _ _)).prod
        (gatePart_fd θ.2.1.2.1 θ.2.1.2.2.2 ∘ₗ LinearMap.prodMap LinearMap.id
          (LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _))
  have h := funDimOf_add_le_du (mhcEndFam M.S κ (.rms ε) εg εe) θ
    (fun x => (analyticOnNhd_mhcEndFam M κ hκ (χ := .rms ε) hε hεg hεe x θ
      (Set.mem_univ _)).differentiableAt) hE Ψ
    (fun k h => Prod.ext
      (midIncl_eq_zero_du M κ V (midMove_zero_du κ θ.2.1.1 ρ (congrArg (fun p => p.1) h)))
      (congrArg (fun p : EndIn n d => p.2.2)
        (gatePart_zero_fd θ.2.1.2.1 θ.2.1.2.2.2 (congrArg (fun p => p.2) h))))
    (fun Y hY k x => fderiv_mhcEndFam_eq_zero_du M κ hκ hε hεg hεe θ (hk k.1) hα k.2 hY x)
  rw [Module.finrank_prod (M := MidDirs_du M κ V), Module.finrank_self] at h
  have h' := le_finrank_midDirs_du M κ V hn hL hV
  omega

end HyperLatent
