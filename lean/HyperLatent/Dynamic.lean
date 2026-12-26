import HyperLatent.PaperForms
import HyperLatent.Manifold.FunDim

/-!
# Dynamic hyper-connections: an upper bound

Paper, Appendix F, "Dynamic hyper-connections". "In the dynamic hyper-connections of Zhu et al.
(2025), each stream computes its own column of `A_ℓ` and its own entries of `a_ℓ` and `b_ℓ` from
its own normalized state: a linear map, the same for all streams, then `tanh`, times a trainable
scale, plus trainable constants. One scale serves `a_ℓ` and `A_ℓ`, another one `b_ℓ`. Under
pre-RMSNorm and for `L ≥ 2`, `L + 2n (n - 1) + 2 (n - 1)` connection parameters are redundant: `b_ℓ`
can be rescaled against the write of the layer, in the first layer the constants of `A_1` and `a_1`
act only through sums over the equal streams, and in the last layer those of `A_L` and `b_L` act
only through the sum of the streams."

* `DynIn n d`: the connection parameters of a layer; `dynConn`: its connections; `dynFam`: the
  network.
* `dynRedundant n L`: the number `L + 2n (n - 1) + 2 (n - 1)`.
* `ae_funDimOf_dynFam_le`: the upper bound for layers with symmetries in the sense of
  `HyperLatent/Layers/Spec.lean`; `functionalDimension_dynamic_le`, `funDim_dynamic_le`: for the
  layers of the paper.

That nothing else is redundant is measured in the paper, and not proved.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {n L : ℕ}

/-- **The connection parameters of a layer of dynamic hyper-connections:** the constants `a`, `A`
and `b`; the matrices `W_m ∈ ℝ^d`, `W_r ∈ ℝ^{d × n}` and `W_β ∈ ℝ^d` that read the state of a
stream; and the scales `s_α` of the read weights and of the mixing matrix and `s_β` of the write
weights. -/
abbrev DynIn (n : ℕ) (d : Type) : Type :=
  ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ))
    × ((d → ℝ) × Matrix d (Fin n) ℝ × (d → ℝ)) × ℝ × ℝ

/-- **The connections of a layer at the hidden state `h`.** The stream `j`, normalized by RMSNorm,
gives the entry `j` of `a`, the column `j` of `A` and the entry `j` of `b`: a `tanh` layer times a
scale, plus the constants. -/
noncomputable def dynConn (ε : ℝ) (g : DynIn n d) (h : Fin n → Matrix T d ℝ) : Connections T n where
  a t j := g.2.2.1 * Real.tanh (Skips.rmsNorm ε (h j) t ⬝ᵥ g.2.1.1) + g.1.1 j
  A t := Matrix.of fun i j =>
    g.2.2.1 * Real.tanh ((Skips.rmsNorm ε (h j) * g.2.1.2.1) t i) + g.1.2.1 i j
  b t j := g.2.2.2 * Real.tanh (Skips.rmsNorm ε (h j) t ⬝ᵥ g.2.1.2.2) + g.1.2.2 j

/-- **The network (5) with dynamic hyper-connections** as a family of functions of its parameters.
The input of the connections of the layer `ℓ` is normalized with the constant `εg ℓ`. -/
noncomputable def dynFam (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ) (n : ℕ)
    (θ : NetParams d dIn dOut (LayerWts κ × (Fin L → DynIn n d))) (x : Matrix T dIn ℝ) :
    Matrix T dOut ℝ :=
  streamEval (lyr κ θ.2.1.1) χ.map (fun ℓ h => dynConn (εg ℓ) (θ.2.1.2 ℓ) h) θ.1 θ.2.2 x

/-- **The number of the redundant connection parameters:** one for every layer, `n (n - 1)`
constants of `A_1` and `n - 1` of `a_1`, `n (n - 1)` constants of `A_L` and `n - 1` of `b_L`. -/
def dynRedundant (n L : ℕ) : ℕ := L + 2 * n * (n - 1) + 2 * (n - 1)

/-! ### The network is analytic in its parameters -/

omit [Fintype T] in
/-- A number of a gate, `s tanh(N(h_j)_t W) + c`, depends analytically on parameters. -/
private theorem analytic_num_dy {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {εg : ℝ}
    (hεg : 0 < εg) {v : P → Matrix T d ℝ}
    (hv : ∀ t k, AnalyticOnNhd ℝ (fun p => v p t k) Set.univ) {W : P → d → ℝ}
    (hW : ∀ k, AnalyticOnNhd ℝ (fun p => W p k) Set.univ) {s c : P → ℝ}
    (hs : AnalyticOnNhd ℝ s Set.univ) (hc : AnalyticOnNhd ℝ c Set.univ) (t : T) :
    AnalyticOnNhd ℝ (fun p => s p * Real.tanh (Skips.rmsNorm εg (v p) t ⬝ᵥ W p) + c p)
      Set.univ := by
  have h1 : ∀ k, AnalyticOnNhd ℝ (fun p => Skips.rmsNorm εg (v p) t k) Set.univ := fun k =>
    (analytic_rmsFactor_mhl hεg (u := v) fun k => hv t k).mul (hv t k)
  have h2 : AnalyticOnNhd ℝ (fun p => Skips.rmsNorm εg (v p) t ⬝ᵥ W p) Set.univ :=
    Finset.analyticOnNhd_fun_sum _ fun k _ => (h1 k).mul (hW k)
  have h3 : AnalyticOnNhd ℝ (fun p => Real.tanh (Skips.rmsNorm εg (v p) t ⬝ᵥ W p)) Set.univ :=
    Skips.analyticOnNhd_tanh.comp h2 (Set.mapsTo_univ _ _)
  exact (hs.mul h3).add hc

/-- **The outputs of a network with dynamic hyper-connections are analytic in its parameters,** for
analytic layers and positive constants of all normalizations. -/
private theorem analyticOnNhd_dynFam_dy (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ) (n : ℕ)
    (x : Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ × (Fin L → DynIn n d)) =>
      dynFam κ χ εg n θ x) Set.univ := by
  set Θ := NetParams d dIn dOut (LayerWts κ × (Fin L → DynIn n d)) with hΘ
  -- the components of the parameters
  have hE : AnalyticOnNhd ℝ (fun θ : Θ => θ.1) Set.univ := analyticOnNhd_netE
  have hD : AnalyticOnNhd ℝ (fun θ : Θ => θ.2.2) Set.univ := analyticOnNhd_netD
  have hmid : AnalyticOnNhd ℝ (fun θ : Θ => θ.2.1) Set.univ := analyticOnNhd_netMid
  have hw : ∀ ℓ, AnalyticOnNhd ℝ (fun θ : Θ => θ.2.1.1 ℓ) Set.univ := fun ℓ =>
    analyticOnNhd_pi_iff.1 (analytic_fst_fd hmid) ℓ
  have hg : ∀ ℓ, AnalyticOnNhd ℝ (fun θ : Θ => θ.2.1.2 ℓ) Set.univ := fun ℓ =>
    analyticOnNhd_pi_iff.1 (analytic_snd_fd hmid) ℓ
  -- the hidden states, by induction over the layers
  have hh : ∀ (ℓ : Fin (L + 1)) i t j, AnalyticOnNhd ℝ (fun θ : Θ =>
      streamHidden (lyr κ θ.2.1.1) χ.map (fun ℓ h => dynConn (εg ℓ) (θ.2.1.2 ℓ) h) (x * θ.1)
        ℓ i t j) Set.univ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      intro i t j
      exact analytic_entry_mhl (Skips.analyticOnNhd_matrix_mul (analyticOnNhd_const (v := x)) hE)
        t j
    | succ ℓ ih =>
      intro i t j
      simp only [streamHidden_succ]
      have hc := analytic_fst_fd (hg ℓ)
      have hW := analytic_fst_fd (analytic_snd_fd (hg ℓ))
      have hs := analytic_snd_fd (analytic_snd_fd (hg ℓ))
      have ha : ∀ t i, AnalyticOnNhd ℝ (fun θ : Θ => (dynConn (εg ℓ) (θ.2.1.2 ℓ)
          (streamHidden (lyr κ θ.2.1.1) χ.map (fun ℓ h => dynConn (εg ℓ) (θ.2.1.2 ℓ) h) (x * θ.1)
            ℓ.castSucc)).a t i) Set.univ := fun t i =>
        analytic_num_dy (hεg ℓ) (ih i) (analyticOnNhd_pi_iff.1 (analytic_fst_fd hW))
          (analytic_fst_fd hs) (analyticOnNhd_pi_iff.1 (analytic_fst_fd hc) i) t
      refine analytic_step_mhl (fun t r m => ?_) (fun t i => ?_) ih
        (analytic_out_mhl (hκ ℓ) (hχ ℓ.castSucc) (hw ℓ) ha ih) i t j
      · exact analytic_num_dy (hεg ℓ) (ih m) (W := fun θ k => (θ.2.1.2 ℓ).2.1.2.1 k r)
          (fun k => analytic_entry_mhl (analytic_fst_fd (analytic_snd_fd hW)) k r)
          (analytic_fst_fd hs) (analytic_entry_mhl (analytic_fst_fd (analytic_snd_fd hc)) r m) t
      · exact analytic_num_dy (hεg ℓ) (ih i)
          (analyticOnNhd_pi_iff.1 (analytic_snd_fd (analytic_snd_fd hW)))
          (analytic_snd_fd hs)
          (analyticOnNhd_pi_iff.1 (analytic_snd_fd (analytic_snd_fd hc)) i) t
  -- the sum of the streams, the normalization of the readout and the readout
  have hs : AnalyticOnNhd ℝ (fun θ : Θ => ∑ i, streamHidden (lyr κ θ.2.1.1) χ.map
      (fun ℓ h => dynConn (εg ℓ) (θ.2.1.2 ℓ) h) (x * θ.1) (Fin.last L) i) Set.univ :=
    Finset.analyticOnNhd_fun_sum _ fun i _ => analytic_of_entries_mhl (hh _ i)
  exact Skips.analyticOnNhd_matrix_mul ((analytic_map_mhl (hχ (Fin.last L))).comp hs
    (Set.mapsTo_univ _ _)) hD

/-! ### The redundant constants -/

/-- The sum of the entries, as a linear map. -/
private def sumLin_dy (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, v i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := (Finset.mul_sum _ _ _).symm

/-- The vectors whose entries add up to zero have the dimension `n - 1`. -/
private theorem finrank_sumZero_dy (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (sumLin_dy n)) = n - 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (sumLin_dy n)
  have h2 : LinearMap.range (sumLin_dy n) = ⊤ := LinearMap.range_eq_top.2 fun c => by
    refine ⟨Pi.single ⟨0, hn⟩ c, ?_⟩
    show ∑ i, (Pi.single (⟨0, hn⟩ : Fin n) c : Fin n → ℝ) i = c
    exact Fintype.sum_pi_single' _ _
  rw [h2, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
  omega

/-- The matrices whose rows add up to zero. -/
private def rowsZero_dy (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {X | ∀ i, X i ∈ LinearMap.ker (sumLin_dy n)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun h h' i => add_mem (h i) (h' i)
  smul_mem' := fun c _ h i => Submodule.smul_mem _ c (h i)

/-- The matrices whose columns add up to zero. -/
private def colsZero_dy (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {X | ∀ j, (fun i => X i j) ∈ LinearMap.ker (sumLin_dy n)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun h h' i => add_mem (h i) (h' i)
  smul_mem' := fun c _ h i => Submodule.smul_mem _ c (h i)

/-- The matrices whose rows add up to zero have the dimension `n (n - 1)`. -/
private theorem finrank_rowsZero_dy (hn : 1 ≤ n) :
    Module.finrank ℝ (rowsZero_dy n) = n * (n - 1) := by
  let e : rowsZero_dy n ≃ₗ[ℝ] (Fin n → LinearMap.ker (sumLin_dy n)) :=
    { toFun := fun X i => ⟨X.1 i, X.2 i⟩
      invFun := fun v => ⟨Matrix.of fun i => (v i).1, fun i => (v i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, finrank_sumZero_dy hn, smul_eq_mul]

/-- The matrices whose columns add up to zero have the dimension `n (n - 1)`. -/
private theorem finrank_colsZero_dy (hn : 1 ≤ n) :
    Module.finrank ℝ (colsZero_dy n) = n * (n - 1) := by
  let e : colsZero_dy n ≃ₗ[ℝ] (Fin n → LinearMap.ker (sumLin_dy n)) :=
    { toFun := fun X j => ⟨fun i => X.1 i j, X.2 j⟩
      invFun := fun v => ⟨Matrix.of fun i j => (v j).1 i, fun j => (v j).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, finrank_sumZero_dy hn, smul_eq_mul]

/-- The constants `(a, A, b)` of a layer. -/
private abbrev ConstIn_dy (n : ℕ) : Type :=
  (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)

/-- **The redundant directions of the constants** of the layer `ℓ`: in the first layer those of `a`
and `A` whose rows add up to zero, in the last layer those of `A` and `b` whose columns add up to
zero, and none in the other layers. -/
private def constRed_dy (n : ℕ) (ℓ : Fin L) : Submodule ℝ (ConstIn_dy n) :=
  if (ℓ : ℕ) = 0 then (LinearMap.ker (sumLin_dy n)).prod ((rowsZero_dy n).prod ⊥)
  else if (ℓ : ℕ) + 1 = L then
    (⊥ : Submodule ℝ (Fin n → ℝ)).prod ((colsZero_dy n).prod (LinearMap.ker (sumLin_dy n)))
  else ⊥

/-- The redundant directions of the constants of a layer have the dimension `n (n - 1) + n - 1` in
the first and in the last layer. -/
private theorem finrank_constRed_dy (hn : 1 ≤ n) (ℓ : Fin L) :
    Module.finrank ℝ (constRed_dy n ℓ) = if (ℓ : ℕ) = 0 then n * (n - 1) + (n - 1)
      else if (ℓ : ℕ) + 1 = L then n * (n - 1) + (n - 1) else 0 := by
  rw [constRed_dy, finrank_ite_fd, finrank_ite_fd, finrank_submodule_prod_fd,
    finrank_submodule_prod_fd, finrank_submodule_prod_fd, finrank_submodule_prod_fd,
    finrank_sumZero_dy hn, finrank_rowsZero_dy hn, finrank_colsZero_dy hn, finrank_bot,
    finrank_bot, add_zero, zero_add, Nat.add_comm (n - 1)]

/-- For `L ≥ 2` the redundant constants of all layers are `2 (n (n - 1) + n - 1)`. -/
private theorem sum_finrank_constRed_dy (hn : 1 ≤ n) (hL : 2 ≤ L) :
    ∑ ℓ : Fin L, Module.finrank ℝ (constRed_dy n ℓ) = 2 * n * (n - 1) + 2 * (n - 1) := by
  simp only [finrank_constRed_dy hn]
  -- the first layer, the last layer and the layers between them
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h : ∀ i : Fin m, ¬ ((i : ℕ) + 1 + 1 = m + 2) := fun i => by have := i.isLt; omega
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Nat.succ_ne_zero, h,
    ite_true, ite_false, Finset.sum_const_zero, zero_add]
  ring

/-- In the first layer the redundant directions of `a` and of the rows of `A` add up to zero, and
`b` does not move. -/
private theorem constRed_first_dy {ℓ : Fin L} (hℓ : (ℓ : ℕ) = 0) {ζ : ConstIn_dy n}
    (h : ζ ∈ constRed_dy n ℓ) :
    ∑ i, ζ.1 i = 0 ∧ (∀ i, ∑ j, ζ.2.1 i j = 0) ∧ ζ.2.2 = 0 := by
  rw [constRed_dy, ite_eq_left hℓ] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- In the last layer, if it is not the first one, `a` does not move, and the redundant directions
of the columns of `A` and of `b` add up to zero. -/
private theorem constRed_last_dy {ℓ : Fin L} (hℓ : (ℓ : ℕ) ≠ 0) (hL : (ℓ : ℕ) + 1 = L)
    {ζ : ConstIn_dy n} (h : ζ ∈ constRed_dy n ℓ) :
    ζ.1 = 0 ∧ (∀ j, ∑ i, ζ.2.1 i j = 0) ∧ ∑ i, ζ.2.2 i = 0 := by
  rw [constRed_dy, ite_eq_right hℓ, ite_eq_left hL] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- In the other layers no constant is redundant. -/
private theorem constRed_mid_dy {ℓ : Fin L} (hℓ : (ℓ : ℕ) ≠ 0) (hL : (ℓ : ℕ) + 1 ≠ L)
    {ζ : ConstIn_dy n} (h : ζ ∈ constRed_dy n ℓ) : ζ = 0 := by
  rw [constRed_dy, ite_eq_right hℓ, ite_eq_right hL] at h
  exact h

/-! ### The directions of a layer -/

/-- **The direction of the connection parameters** `g` of a layer for the change of basis `Y`, the
rescaling `c` of the write weights and a direction `ζ` of the constants: the reads of the streams
move along `-Y W`, and `b` and `s_β` along `c b` and `c s_β`. -/
private def connMove_dy (g : DynIn n d) :
    (Matrix d d ℝ × ℝ × ConstIn_dy n) →ₗ[ℝ] DynIn n d where
  toFun p := ((p.2.2.1, p.2.2.2.1, p.2.1 • g.1.2.2 + p.2.2.2.2),
    (-(p.1 *ᵥ g.2.1.1), -(p.1 * g.2.1.2.1), -(p.1 *ᵥ g.2.1.2.2)), 0, p.2.1 * g.2.2.2)
  map_add' p p' := by
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
      (Prod.ext (add_zero _).symm (add_mul _ _ _)))
    · exact (congrArg (· + _) (add_smul _ _ _)).trans (add_add_add_comm _ _ _ _)
    · exact (congrArg Neg.neg (Matrix.add_mulVec _ _ _)).trans (neg_add _ _)
    · exact (congrArg Neg.neg (Matrix.add_mul _ _ _)).trans (neg_add _ _)
    · exact (congrArg Neg.neg (Matrix.add_mulVec _ _ _)).trans (neg_add _ _)
  map_smul' r p := by
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
      (Prod.ext (smul_zero _).symm (mul_assoc _ _ _)))
    · exact (congrArg (· + _) (mul_smul _ _ _)).trans (smul_add _ _ _).symm
    · exact (congrArg Neg.neg (Matrix.smul_mulVec _ _ _)).trans (smul_neg _ _).symm
    · exact (congrArg Neg.neg (Matrix.smul_mul _ _ _)).trans (smul_neg _ _).symm
    · exact (congrArg Neg.neg (Matrix.smul_mulVec _ _ _)).trans (smul_neg _ _).symm

/-- The output of a layer is linear in its write: along `-W` it moves along `-𝓛(v)`. -/
private theorem fderiv_out_write_dy (κ : LayerSpec T d)
    (hκ : AnalyticOnNhd ℝ (fun p : κ.Wt × Matrix T d ℝ => κ.out p.1 p.2) Set.univ)
    (q : κ.Wt) (v : Matrix T d ℝ) :
    fderiv ℝ (fun q' => κ.out q' v) q ((0, -q.2) : κ.Wt) = -κ.out q v := by
  -- the partial map is differentiable
  have h1 : DifferentiableAt ℝ (fun q' => κ.out q' v) q := by
    have h2 : AnalyticOnNhd ℝ (fun q' : κ.Wt => (q', v)) Set.univ :=
      analyticOnNhd_id.prod analyticOnNhd_const
    have h3 := hκ.comp h2 (Set.mapsTo_univ _ _)
    exact (h3 q (Set.mem_univ _)).differentiableAt
  -- along the line it is `f(R, v) (W - s W)`
  have h4 : HasDerivAt (fun s : ℝ => κ.f q.1 v * (q.2 + s • (-q.2))) (-κ.out q v) 0 := by
    refine (hasDerivAt_matrix_mul_fd (hasDerivAt_const (0 : ℝ) (κ.f q.1 v))
      (hasDerivAt_line_fd q.2 (-q.2))).congr_deriv ?_
    rw [Matrix.zero_mul, zero_add, Matrix.mul_neg]
    rfl
  have h0 : q + (0 : ℝ) • ((0, -q.2) : κ.Wt) = q := by rw [zero_smul, add_zero]
  have h5 : HasFDerivAt (fun q' => κ.out q' v) (fderiv ℝ (fun q' => κ.out q' v) q)
      (q + (0 : ℝ) • ((0, -q.2) : κ.Wt)) := by
    rw [h0]
    exact h1.hasFDerivAt
  have h6 := h5.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line_fd q ((0, -q.2) : κ.Wt))
  have h7 : ∀ s : ℝ, κ.out (q + s • ((0, -q.2) : κ.Wt)) v = κ.f q.1 v * (q.2 + s • (-q.2)) := by
    intro s
    have e : q + s • ((0, -q.2) : κ.Wt) = (q.1, q.2 + s • (-q.2)) := by
      refine Prod.ext ?_ rfl
      show q.1 + s • (0 : κ.In) = q.1
      rw [smul_zero, add_zero]
    rw [e]
    rfl
  have h8 : HasDerivAt (fun s : ℝ => κ.out (q + s • ((0, -q.2) : κ.Wt)) v) (-κ.out q v) 0 := by
    simp only [h7]
    exact h4
  exact h6.unique h8

/-! ### One layer along a flat direction -/

/-- **A gate does not see the change of basis:** if the stream moves along `v Y` and the read along
`-Y W`, then `N(v) W` stays, and `s tanh(N(v)_t W) + c` moves only with `s` and `c`. -/
private theorem hasDerivAt_num_dy {εg : ℝ} (hεg : 0 < εg) {Y : Matrix d d ℝ} (hY : Yᵀ = -Y)
    {v : ℝ → Matrix T d ℝ} (hv : HasDerivAt v (v 0 * Y) 0) {W : ℝ → d → ℝ}
    (hW : ∀ k, HasDerivAt (fun s => W s k) ((-(Y *ᵥ W 0)) k) 0) {r c : ℝ → ℝ} {r' c' : ℝ}
    (hr : HasDerivAt r r' 0) (hc : HasDerivAt c c' 0) (t : T) :
    HasDerivAt (fun s => r s * Real.tanh (Skips.rmsNorm εg (v s) t ⬝ᵥ W s) + c s)
      (r' * Real.tanh (Skips.rmsNorm εg (v 0) t ⬝ᵥ W 0) + c') 0 := by
  have hN := hasDerivAt_rmsNorm_fd hεg hY hv
  have h1 : HasDerivAt (fun s => Skips.rmsNorm εg (v s) t ⬝ᵥ W s) 0 0 := by
    refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
      (hasDerivAt_entry_fd hN t k).fun_mul (hW k)).congr_deriv ?_
    -- `N(v) Y W - N(v) Y W = 0`
    have e : (Skips.rmsNorm εg (v 0) * Y) t ⬝ᵥ W 0
        + Skips.rmsNorm εg (v 0) t ⬝ᵥ (-(Y *ᵥ W 0)) = 0 := by
      rw [Matrix.mul_apply_eq_vecMul, dotProduct_neg, Matrix.dotProduct_mulVec, add_neg_cancel]
    rw [Finset.sum_add_distrib]
    exact e
  have h2 := (Skips.hasDerivAt_tanh _).comp (0 : ℝ) h1
  refine ((hr.fun_mul h2).fun_add hc).congr_deriv ?_
  rw [mul_zero, mul_zero, add_zero]
  rfl

/-- **A layer along a flat direction.** If the streams move along `h_i Y`, the output of the layer
along `𝓛(v) Y - c 𝓛(v)`, and the connection parameters along `connMove_dy`, where the direction of
the constants of `a` gives zero on the streams, then the new streams move along
`h'_i Y + (X h)_i + β_i 𝓛(·)`, where `X` and `β` are the directions of the constants of `A` and
`b`. -/
private theorem hasDerivAt_step_dy (κ : LayerSpec T d)
    (hκ : AnalyticOnNhd ℝ (fun p : κ.Wt × Matrix T d ℝ => κ.out p.1 p.2) Set.univ)
    {ε εg : ℝ} (hε : 0 < ε) (hεg : 0 < εg) {Y : Matrix d d ℝ} (hY : Yᵀ = -Y)
    {h : ℝ → Fin n → Matrix T d ℝ} (hh : ∀ i, HasDerivAt (fun s => h s i) (h 0 i * Y) 0)
    {q : ℝ → κ.Wt} {q' : κ.Wt} {c : ℝ} (hq : HasDerivAt q q' 0)
    (hq' : ∀ v : Matrix T d ℝ, fderiv ℝ (fun p => κ.out p v) (q 0) q'
      + fderiv ℝ (κ.out (q 0)) v (v * Y) = κ.out (q 0) v * Y - c • κ.out (q 0) v)
    {g : ℝ → DynIn n d} {ζ : ConstIn_dy n} (hg : HasDerivAt g (connMove_dy (g 0) (Y, c, ζ)) 0)
    (ha0 : ∀ t k, ∑ i, ζ.1 i * h 0 i t k = 0) (i : Fin n) :
    HasDerivAt (fun s => (dynConn εg (g s) (h s)).step (h s)
        (κ.out (q s) ((Normalization.rms ε).map ((dynConn εg (g s) (h s)).read (h s)))) i)
      ((dynConn εg (g 0) (h 0)).step (h 0)
          (κ.out (q 0) ((Normalization.rms ε).map ((dynConn εg (g 0) (h 0)).read (h 0)))) i * Y
        + Matrix.of fun t k => ∑ m, ζ.2.1 i m * h 0 m t k + ζ.2.2 i
          * κ.out (q 0) ((Normalization.rms ε).map ((dynConn εg (g 0) (h 0)).read (h 0))) t k)
      0 := by
  -- the components of the connection parameters
  have hc1 : HasDerivAt (fun s => (g s).1.1) ζ.1 0 := hg.fst.fst
  have hc2 : HasDerivAt (fun s => (g s).1.2.1) ζ.2.1 0 := hg.fst.snd.fst
  have hc3 : HasDerivAt (fun s => (g s).1.2.2) (c • (g 0).1.2.2 + ζ.2.2) 0 := hg.fst.snd.snd
  have hW1 : HasDerivAt (fun s => (g s).2.1.1) (-(Y *ᵥ (g 0).2.1.1)) 0 := hg.snd.fst.fst
  have hW2 : HasDerivAt (fun s => (g s).2.1.2.1) (-(Y * (g 0).2.1.2.1)) 0 := hg.snd.fst.snd.fst
  have hW3 : HasDerivAt (fun s => (g s).2.1.2.2) (-(Y *ᵥ (g 0).2.1.2.2)) 0 := hg.snd.fst.snd.snd
  have hs1 : HasDerivAt (fun s => (g s).2.2.1) 0 0 := hg.snd.snd.fst
  have hs2 : HasDerivAt (fun s => (g s).2.2.2) (c * (g 0).2.2.2) 0 := hg.snd.snd.snd
  -- the connections move only with the constants, and `b` along `c b`
  have ha : ∀ t i, HasDerivAt (fun s => (dynConn εg (g s) (h s)).a t i) (ζ.1 i) 0 := by
    intro t i
    have h1 := hasDerivAt_num_dy hεg hY (hh i) (W := fun s => (g s).2.1.1)
      (hasDerivAt_pi.1 hW1) hs1 (hasDerivAt_pi.1 hc1 i) t
    exact h1.congr_deriv (by rw [zero_mul, zero_add])
  have hA : ∀ t i j, HasDerivAt (fun s => (dynConn εg (g s) (h s)).A t i j) (ζ.2.1 i j) 0 := by
    intro t i j
    have h1 := hasDerivAt_num_dy hεg hY (hh j) (W := fun s k => (g s).2.1.2.1 k i)
      (fun k => hasDerivAt_entry_fd hW2 k i) hs1 (hasDerivAt_entry_fd hc2 i j) t
    exact h1.congr_deriv (by rw [zero_mul, zero_add])
  have hb : ∀ t i, HasDerivAt (fun s => (dynConn εg (g s) (h s)).b t i)
      (c * (dynConn εg (g 0) (h 0)).b t i + ζ.2.2 i) 0 := by
    intro t i
    have h1 := hasDerivAt_num_dy hεg hY (hh i) (W := fun s => (g s).2.1.2.2)
      (hasDerivAt_pi.1 hW3) hs2 (hasDerivAt_pi.1 hc3 i) t
    refine h1.congr_deriv ?_
    simp only [dynConn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- the input of the layer moves with the change of basis
  have hread : HasDerivAt (fun s => (dynConn εg (g s) (h s)).read (h s))
      ((dynConn εg (g 0) (h 0)).read (h 0) * Y) 0 := by
    refine hasDerivAt_entries_fd fun t k => ?_
    refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (ha t i).fun_mul (hasDerivAt_entry_fd (hh i) t k)).congr_deriv ?_
    rw [Finset.sum_add_distrib, ha0 t k, zero_add]
    simp only [Connections.read, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  -- its output moves with the change of basis and with the write
  have ho : HasDerivAt (fun s => κ.out (q s)
      ((Normalization.rms ε).map ((dynConn εg (g s) (h s)).read (h s))))
      (κ.out (q 0) ((Normalization.rms ε).map ((dynConn εg (g 0) (h 0)).read (h 0))) * Y
        - c • κ.out (q 0) ((Normalization.rms ε).map ((dynConn εg (g 0) (h 0)).read (h 0)))) 0 :=
    (hasDerivAt_comp_prod_fd (hκ _ (Set.mem_univ _)).differentiableAt hq
    (hasDerivAt_rmsNorm_fd hε hY hread)).congr_deriv (hq' _)
  -- in `b 𝓛(·)` the two rescalings cancel
  refine hasDerivAt_entries_fd fun t k => ?_
  refine ((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    (hA t i j).fun_mul (hasDerivAt_entry_fd (hh j) t k)).fun_add
      ((hb t i).fun_mul (hasDerivAt_entry_fd ho t k))).congr_deriv ?_
  simp only [Connections.step, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.of_apply, smul_eq_mul, Finset.sum_add_distrib, add_mul,
    Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_sub]
  rw [Finset.sum_comm (f := fun j e => (dynConn εg (g 0) (h 0)).A t i j * (h 0 j t e * Y e k))]
  ring

/-! ### The network along a flat direction -/

/-- The hidden states of the network at the layers and connections `m`, with the input `u`. -/
private noncomputable def hidden_dy (κ : Fin L → LayerSpec T d) (ε : Fin (L + 1) → ℝ)
    (εg : Fin L → ℝ) (m : LayerWts κ × (Fin L → DynIn n d)) (u : Matrix T d ℝ) :
    Fin (L + 1) → Fin n → Matrix T d ℝ :=
  streamHidden (lyr κ m.1) (HiddenNorm.rms ε).map (fun ℓ h => dynConn (εg ℓ) (m.2 ℓ) h) u

/-- **The conditions on a flat curve** `m` of the layers and their connections, for the change of
basis `Y`, rescalings `c_ℓ` and directions `ζ_ℓ` of the constants. -/
private structure Flat_dy (κ : Fin L → LayerSpec T d) (Y : Matrix d d ℝ)
    (m : ℝ → LayerWts κ × (Fin L → DynIn n d)) (w' : LayerWts κ) (c : Fin L → ℝ)
    (ζ : Fin L → ConstIn_dy n) : Prop where
  wts : ∀ ℓ, HasDerivAt (fun s => (m s).1 ℓ) (w' ℓ) 0
  step : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) ((m 0).1 ℓ) (w' ℓ)
    + fderiv ℝ ((κ ℓ).out ((m 0).1 ℓ)) v (v * Y)
      = (κ ℓ).out ((m 0).1 ℓ) v * Y - c ℓ • (κ ℓ).out ((m 0).1 ℓ) v
  conn : ∀ ℓ, HasDerivAt (fun s => (m s).2 ℓ) (connMove_dy ((m 0).2 ℓ) (Y, c ℓ, ζ ℓ)) 0
  red : ∀ ℓ, ζ ℓ ∈ constRed_dy n ℓ

section Along

variable {κ : Fin L → LayerSpec T d} {Y : Matrix d d ℝ}
  {m : ℝ → LayerWts κ × (Fin L → DynIn n d)} {w' : LayerWts κ} {c : Fin L → ℝ}
  {ζ : Fin L → ConstIn_dy n} {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {u : ℝ → Matrix T d ℝ}

/-- **The layer `ℓ` of the network along a flat curve:** the new streams move along
`h_ℓ Y + X_ℓ h_{ℓ-1} + β_ℓ O`, where `O` is the output of the layer. -/
private theorem Flat_dy.hasDerivAt_succ (hm : Flat_dy κ Y m w' c ζ)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hY : Yᵀ = -Y) (ℓ : Fin L)
    (hh : ∀ i, HasDerivAt (fun s => hidden_dy κ ε εg (m s) (u s) ℓ.castSucc i)
      (hidden_dy κ ε εg (m 0) (u 0) ℓ.castSucc i * Y) 0) :
    ∃ O : Matrix T d ℝ, ∀ i, HasDerivAt (fun s => hidden_dy κ ε εg (m s) (u s) ℓ.succ i)
      (hidden_dy κ ε εg (m 0) (u 0) ℓ.succ i * Y + Matrix.of fun t k =>
        ∑ j, (ζ ℓ).2.1 i j * hidden_dy κ ε εg (m 0) (u 0) ℓ.castSucc j t k
          + (ζ ℓ).2.2 i * O t k) 0 := by
  -- the direction of the constants of `a` gives zero on the streams
  have ha : ∀ t k, ∑ i, (ζ ℓ).1 i * hidden_dy κ ε εg (m 0) (u 0) ℓ.castSucc i t k = 0 := by
    intro t k
    by_cases h0 : (ℓ : ℕ) = 0
    · -- in the first layer all streams are equal to the input
      have h1 : ∀ i, hidden_dy κ ε εg (m 0) (u 0) ℓ.castSucc i = u 0 := by
        intro i
        have h : ℓ.castSucc = 0 := Fin.ext h0
        rw [h]
        rfl
      simp only [h1, ← Finset.sum_mul]
      rw [(constRed_first_dy h0 (hm.red ℓ)).1, zero_mul]
    · -- in the other layers they do not move
      have h1 : (ζ ℓ).1 = 0 := by
        by_cases h2 : (ℓ : ℕ) + 1 = L
        · exact (constRed_last_dy h0 h2 (hm.red ℓ)).1
        · rw [constRed_mid_dy h0 h2 (hm.red ℓ)]
          rfl
      simp only [h1, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have e : ∀ s, hidden_dy κ ε εg (m s) (u s) ℓ.succ
      = (dynConn (εg ℓ) ((m s).2 ℓ) (hidden_dy κ ε εg (m s) (u s) ℓ.castSucc)).step
        (hidden_dy κ ε εg (m s) (u s) ℓ.castSucc) ((κ ℓ).out ((m s).1 ℓ)
          ((Normalization.rms (ε ℓ.castSucc)).map ((dynConn (εg ℓ) ((m s).2 ℓ)
            (hidden_dy κ ε εg (m s) (u s) ℓ.castSucc)).read
              (hidden_dy κ ε εg (m s) (u s) ℓ.castSucc)))) :=
    fun s => streamHidden_succ _ _ _ _ ℓ
  refine ⟨(κ ℓ).out ((m 0).1 ℓ) ((Normalization.rms (ε ℓ.castSucc)).map
    ((dynConn (εg ℓ) ((m 0).2 ℓ) (hidden_dy κ ε εg (m 0) (u 0) ℓ.castSucc)).read
      (hidden_dy κ ε εg (m 0) (u 0) ℓ.castSucc))), fun i => ?_⟩
  have h := hasDerivAt_step_dy (κ ℓ) (hκ ℓ) (hε ℓ.castSucc) (hεg ℓ) hY hh (hm.wts ℓ) (hm.step ℓ)
    (hm.conn ℓ) ha i
  simp only [e]
  exact h

/-- **The hidden states move with the change of basis:** along a flat curve, `h_ℓ` moves along
`h_ℓ Y` before the last layer. -/
private theorem Flat_dy.hasDerivAt_hidden (hm : Flat_dy κ Y m w' c ζ)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hY : Yᵀ = -Y) (hu : HasDerivAt u (u 0 * Y) 0)
    (ℓ : Fin (L + 1)) (hℓ : (ℓ : ℕ) < L) (i : Fin n) :
    HasDerivAt (fun s => hidden_dy κ ε εg (m s) (u s) ℓ i)
      (hidden_dy κ ε εg (m 0) (u 0) ℓ i * Y) 0 := by
  induction ℓ using Fin.induction generalizing i with
  | zero => exact hu
  | succ ℓ ih =>
    have hℓ' : (ℓ : ℕ) + 1 < L := hℓ
    obtain ⟨O, h⟩ := hm.hasDerivAt_succ hκ hε hεg hY ℓ (fun i => ih ℓ.isLt i)
    refine (h i).congr_deriv (add_eq_left.2 ?_)
    ext t k
    simp only [Matrix.of_apply, Matrix.zero_apply]
    by_cases h0 : (ℓ : ℕ) = 0
    · -- in the first layer all streams are equal, and the rows of `X` add up to zero
      have h1 : ∀ i, hidden_dy κ ε εg (m 0) (u 0) ℓ.castSucc i = u 0 := by
        intro i
        have h : ℓ.castSucc = 0 := Fin.ext h0
        rw [h]
        rfl
      obtain ⟨-, h2, h3⟩ := constRed_first_dy h0 (hm.red ℓ)
      simp only [h1, ← Finset.sum_mul]
      rw [h2 i, h3, Pi.zero_apply, zero_mul, zero_mul, add_zero]
    · -- in the layers between the first and the last one the constants do not move
      rw [constRed_mid_dy h0 hℓ'.ne (hm.red ℓ)]
      simp only [Prod.snd_zero, Prod.fst_zero, Matrix.zero_apply, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero]

/-- **The sum of the streams at the end moves with the change of basis,** if there are at least two
layers: "in the last layer those of `A_L` and `b_L` act only through the sum of the
streams". -/
private theorem Flat_dy.hasDerivAt_sum (hm : Flat_dy κ Y m w' c ζ)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hY : Yᵀ = -Y) (hu : HasDerivAt u (u 0 * Y) 0)
    (hL : 2 ≤ L) :
    HasDerivAt (fun s => ∑ i, hidden_dy κ ε εg (m s) (u s) (Fin.last L) i)
      ((∑ i, hidden_dy κ ε εg (m 0) (u 0) (Fin.last L) i) * Y) 0 := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  -- the last layer
  obtain ⟨O, h⟩ := hm.hasDerivAt_succ hκ hε hεg hY (Fin.last M)
    (fun i => hm.hasDerivAt_hidden hκ hε hεg hY hu (Fin.last M).castSucc (Fin.last M).isLt i)
  have h0 : ((Fin.last M : Fin (M + 1)) : ℕ) ≠ 0 := by
    rw [Fin.val_last]
    omega
  obtain ⟨-, h2, h3⟩ := constRed_last_dy h0 (by rw [Fin.val_last]) (hm.red (Fin.last M))
  refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h i).congr_deriv ?_
  rw [Finset.sum_add_distrib, ← Matrix.sum_mul]
  refine add_eq_left.2 ?_
  ext t k
  simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.zero_apply, Finset.sum_add_distrib]
  -- the columns of `X` and the entries of `β` add up to zero
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h2, h3, zero_mul, Finset.sum_const_zero, add_zero]

end Along

/-- If a function is constant to first order on the line through `p` along `η`, its derivative along
`η` vanishes. -/
private theorem fderiv_eq_zero_of_line_dy {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → F} {p η : P} (hf : DifferentiableAt ℝ f p)
    (h : HasDerivAt (fun s : ℝ => f (p + s • η)) 0 0) : fderiv ℝ f p η = 0 := by
  have h0 : p + (0 : ℝ) • η = p := by rw [zero_smul, add_zero]
  have h1 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • η) := by
    rw [h0]
    exact hf.hasFDerivAt
  exact (h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line_fd p η)).unique h

/-- **The output does not move:** if the read state `v` at the end moves along `v Y` and `Ḋ = -Y D`,
then `χ(v) D` is constant to first order. -/
private theorem hasDerivAt_output_dy {ε : ℝ} (hε : 0 < ε) {Y : Matrix d d ℝ} (hY : Yᵀ = -Y)
    {v : ℝ → Matrix T d ℝ} (hv : HasDerivAt v (v 0 * Y) 0) (D : Matrix d dOut ℝ) :
    HasDerivAt (fun s => (Normalization.rms ε).map (v s) * (D + s • (-(Y * D)))) 0 0 := by
  refine (hasDerivAt_matrix_mul_fd (hasDerivAt_rmsNorm_fd hε hY hv)
    (hasDerivAt_line_fd D (-(Y * D)))).congr_deriv ?_
  rw [zero_smul, add_zero, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]

omit [Fintype T] in
/-- The line through `m` along `η` is a flat curve, if the components of `η` satisfy the
conditions at `m`. -/
private theorem flat_line_dy (κ : Fin L → LayerSpec T d) {Y : Matrix d d ℝ}
    (m η : LayerWts κ × (Fin L → DynIn n d)) {c : Fin L → ℝ} {ζ : Fin L → ConstIn_dy n}
    (hstep : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) (m.1 ℓ) (η.1 ℓ)
      + fderiv ℝ ((κ ℓ).out (m.1 ℓ)) v (v * Y)
        = (κ ℓ).out (m.1 ℓ) v * Y - c ℓ • (κ ℓ).out (m.1 ℓ) v)
    (hconn : ∀ ℓ, η.2 ℓ = connMove_dy (m.2 ℓ) (Y, c ℓ, ζ ℓ))
    (hζ : ∀ ℓ, ζ ℓ ∈ constRed_dy n ℓ) :
    Flat_dy κ Y (fun s : ℝ => m + s • η) η.1 c ζ := by
  have h0 : m + (0 : ℝ) • η = m := by rw [zero_smul, add_zero]
  refine ⟨fun ℓ => hasDerivAt_line_fd (m.1 ℓ) (η.1 ℓ), ?_, fun ℓ => ?_, hζ⟩
  · simp only [h0]
    exact hstep
  · simp only [h0]
    rw [← hconn ℓ]
    exact hasDerivAt_line_fd (m.2 ℓ) (η.2 ℓ)

/-- **The directions of the upper bound are flat:** `Ė = E Y`, `Ḋ = -Y D` for an antisymmetric `Y`,
and a flat direction `η` of the layers and their connections. -/
private theorem fderiv_dynFam_eq_zero_dy (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hL : 2 ≤ L)
    (θ : NetParams d dIn dOut (LayerWts κ × (Fin L → DynIn n d))) {Y : Matrix d d ℝ}
    (hY : Yᵀ = -Y) {η : LayerWts κ × (Fin L → DynIn n d)} {c : Fin L → ℝ}
    {ζ : Fin L → ConstIn_dy n} (hη : Flat_dy κ Y (fun s : ℝ => θ.2.1 + s • η) η.1 c ζ)
    (x : Matrix T dIn ℝ) :
    fderiv ℝ (fun θ => dynFam κ (.rms ε) εg n θ x) θ (θ.1 * Y, η, -(Y * θ.2.2)) = 0 := by
  -- the input `u = x E` moves along `u Y`
  have hu : HasDerivAt (fun s : ℝ => x * (θ.1 + s • (θ.1 * Y)))
      (x * (θ.1 + (0 : ℝ) • (θ.1 * Y)) * Y) 0 := by
    refine (hasDerivAt_matrix_mul_fd (hasDerivAt_const (0 : ℝ) x)
      (hasDerivAt_line_fd θ.1 (θ.1 * Y))).congr_deriv ?_
    rw [Matrix.zero_mul, zero_add, zero_smul, add_zero, Matrix.mul_assoc]
  -- so the sum of the streams at the end moves with `Y`, and the output does not move
  have hh := hη.hasDerivAt_sum (ε := ε) (εg := εg) hκ hε hεg hY hu hL
  exact fderiv_eq_zero_of_line_dy ((analyticOnNhd_dynFam_dy κ hκ (χ := .rms ε) hε hεg n x) θ
    (Set.mem_univ _)).differentiableAt (hasDerivAt_output_dy (hε (Fin.last L)) hY hh θ.2.2)

/-! ### The count -/

/-- The directions of the layers and their connections: a symmetry `v_ℓ ∈ V_ℓ`, a rescaling `c_ℓ`
and a redundant direction `ζ_ℓ` of the constants for every layer. -/
private abbrev MidDirs_dy (κ : Fin L → LayerSpec T d) (n : ℕ)
    (V : ∀ ℓ, Submodule ℝ (κ ℓ).Wt) : Type :=
  (∀ ℓ, V ℓ) × (Fin L → ℝ) × ∀ ℓ : Fin L, constRed_dy n ℓ

omit [Fintype T] in
/-- The number of these directions is at least the number of the layer symmetries plus
`dynRedundant`. -/
private theorem le_finrank_midDirs_dy (κ : Fin L → LayerSpec T d)
    (V : ∀ ℓ, Submodule ℝ (κ ℓ).Wt) {sym : Fin L → ℕ} (hn : 1 ≤ n) (hL : 2 ≤ L)
    (hV : ∀ ℓ, sym ℓ ≤ Module.finrank ℝ (V ℓ)) :
    ∑ ℓ, sym ℓ + dynRedundant n L ≤ Module.finrank ℝ (MidDirs_dy κ n V) := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype,
    Module.finrank_pi_fintype, sum_finrank_constRed_dy hn hL, dynRedundant]
  have h : ∑ ℓ, sym ℓ ≤ ∑ ℓ, Module.finrank ℝ (V ℓ) := Finset.sum_le_sum fun ℓ _ => hV ℓ
  omega

/-- **The direction of the layers and their connections** at `m` for the change of basis `Y`,
symmetries `v`, rescalings `c` and directions `ζ` of the constants: the weights move along
`ρ Y + v`, and the writes also along `-c W`. -/
private def midMove_dy (κ : Fin L → LayerSpec T d) (V : ∀ ℓ, Submodule ℝ (κ ℓ).Wt)
    (m : LayerWts κ × (Fin L → DynIn n d)) (ρ : ∀ ℓ, Matrix d d ℝ →ₗ[ℝ] (κ ℓ).Wt) :
    (Matrix d d ℝ × MidDirs_dy κ n V) →ₗ[ℝ] (LayerWts κ × (Fin L → DynIn n d)) where
  toFun p := (fun ℓ => ρ ℓ p.1 + ((p.2.1 ℓ : (κ ℓ).Wt)
      + p.2.2.1 ℓ • ((0, -(m.1 ℓ).2) : (κ ℓ).Wt)),
    fun ℓ => connMove_dy (m.2 ℓ) (p.1, p.2.2.1 ℓ, (p.2.2.2 ℓ : ConstIn_dy n)))
  map_add' p p' := by
    refine Prod.ext (funext fun ℓ => ?_) (funext fun ℓ => ?_)
    · show ρ ℓ (p.1 + p'.1) + (((p.2.1 ℓ : (κ ℓ).Wt) + (p'.2.1 ℓ : (κ ℓ).Wt))
          + (p.2.2.1 ℓ + p'.2.2.1 ℓ) • ((0, -(m.1 ℓ).2) : (κ ℓ).Wt))
        = ρ ℓ p.1 + ((p.2.1 ℓ : (κ ℓ).Wt) + p.2.2.1 ℓ • ((0, -(m.1 ℓ).2) : (κ ℓ).Wt))
          + (ρ ℓ p'.1 + ((p'.2.1 ℓ : (κ ℓ).Wt) + p'.2.2.1 ℓ • ((0, -(m.1 ℓ).2) : (κ ℓ).Wt)))
      rw [map_add, add_smul]
      abel
    · exact map_add (connMove_dy (m.2 ℓ)) (p.1, p.2.2.1 ℓ, (p.2.2.2 ℓ : ConstIn_dy n))
        (p'.1, p'.2.2.1 ℓ, (p'.2.2.2 ℓ : ConstIn_dy n))
  map_smul' r p := by
    refine Prod.ext (funext fun ℓ => ?_) (funext fun ℓ => ?_)
    · show ρ ℓ (r • p.1) + (r • (p.2.1 ℓ : (κ ℓ).Wt)
          + (r * p.2.2.1 ℓ) • ((0, -(m.1 ℓ).2) : (κ ℓ).Wt))
        = r • (ρ ℓ p.1 + ((p.2.1 ℓ : (κ ℓ).Wt) + p.2.2.1 ℓ • ((0, -(m.1 ℓ).2) : (κ ℓ).Wt)))
      rw [map_smul, mul_smul, smul_add, smul_add]
    · exact map_smul (connMove_dy (m.2 ℓ)) r (p.1, p.2.2.1 ℓ, (p.2.2.2 ℓ : ConstIn_dy n))

omit [Fintype T] in
/-- **The directions are independent,** where no scale `s_β` vanishes: without a change of basis the
component at `s_β` determines `c`, and then the others determine `ζ` and `v`. -/
private theorem midMove_zero_dy (κ : Fin L → LayerSpec T d) (V : ∀ ℓ, Submodule ℝ (κ ℓ).Wt)
    (m : LayerWts κ × (Fin L → DynIn n d)) (ρ : ∀ ℓ, Matrix d d ℝ →ₗ[ℝ] (κ ℓ).Wt)
    (hs : ∀ ℓ, (m.2 ℓ).2.2.2 ≠ 0) {k : MidDirs_dy κ n V} (h : midMove_dy κ V m ρ (0, k) = 0) :
    k = 0 := by
  have e1 : ∀ ℓ, ρ ℓ 0 + ((k.1 ℓ : (κ ℓ).Wt) + k.2.1 ℓ • ((0, -(m.1 ℓ).2) : (κ ℓ).Wt)) = 0 :=
    fun ℓ => congrArg (fun p => p.1 ℓ) h
  have e2 : ∀ ℓ, connMove_dy (m.2 ℓ) (0, k.2.1 ℓ, (k.2.2 ℓ : ConstIn_dy n)) = 0 :=
    fun ℓ => congrArg (fun p => p.2 ℓ) h
  -- the scales `s_β`
  have hc : ∀ ℓ, k.2.1 ℓ = 0 := fun ℓ => by
    have e3 : k.2.1 ℓ * (m.2 ℓ).2.2.2 = 0 := congrArg (fun g => g.2.2.2) (e2 ℓ)
    exact (mul_eq_zero.1 e3).resolve_right (hs ℓ)
  refine Prod.ext (funext fun ℓ => Subtype.ext ?_) (Prod.ext (funext hc)
    (funext fun ℓ => Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · have e3 := e1 ℓ
    rw [hc ℓ, map_zero, zero_smul, add_zero, zero_add] at e3
    exact e3
  · exact congrArg (fun g => g.1.1) (e2 ℓ)
  · exact congrArg (fun g => g.1.2.1) (e2 ℓ)
  · have e3 : k.2.1 ℓ • (m.2 ℓ).1.2.2 + (k.2.2 ℓ : ConstIn_dy n).2.2 = 0 :=
      congrArg (fun g => g.1.2.2) (e2 ℓ)
    rw [hc ℓ, zero_smul, zero_add] at e3
    exact e3

/-- **The count of the flat directions of a network:** if `Ė = E Y`, `Ḋ = -Y D` with any
antisymmetric `Y` and a direction `Ψ (Y, k)` of the middle part are flat, `E` has rank `d`, and
`Ψ (0, k)` determines `k ∈ N`, there are `d (d - 1)/2 + dim N` independent flat directions. -/
private theorem funDimOf_add_le_dy {Mid N : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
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

/-- The weights and the connection parameters of the layer `ℓ`, as a linear map of the parameters.
-/
private def netLayer_dy (κ : Fin L → LayerSpec T d) (n : ℕ) (ℓ : Fin L) :
    NetParams d dIn dOut (LayerWts κ × (Fin L → DynIn n d)) →ₗ[ℝ] ((κ ℓ).Wt × DynIn n d) where
  toFun θ := (θ.2.1.1 ℓ, θ.2.1.2 ℓ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype T] in
/-- This map is onto. -/
private theorem netLayer_surjective_dy (κ : Fin L → LayerSpec T d) (n : ℕ) (ℓ : Fin L) :
    Function.Surjective (netLayer_dy (dIn := dIn) (dOut := dOut) κ n ℓ) := by
  classical
  intro q
  refine ⟨(0, (Pi.single (M := fun ℓ => (κ ℓ).Wt) ℓ q.1, fun _ => q.2), 0), Prod.ext ?_ rfl⟩
  exact Pi.single_eq_same (M := fun ℓ => (κ ℓ).Wt) ℓ q.1

/-- **Generic weights:** `E` has rank `d`, every layer has its space of flat directions, and no
scale `s_β` vanishes. -/
private theorem generically_good_dy (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) :
    Generically fun θ : NetParams d dIn dOut (LayerWts κ × (Fin L → DynIn n d)) =>
      θ.1.rank = Fintype.card d ∧ ∀ ℓ, (∃ V : Submodule ℝ (κ ℓ).Wt, sym ℓ ≤ Module.finrank ℝ V
        ∧ ∀ η ∈ V, ∀ v, fderiv ℝ (fun q' => (κ ℓ).out q' v) (θ.2.1.1 ℓ) η = 0)
        ∧ (θ.2.1.2 ℓ).2.2.2 ≠ 0 := by
  have h1 := generically_coord_fd (generically_rank_fd (d := d) hIn)
    (netE_fd (dOut := dOut) (LayerWts κ × (Fin L → DynIn n d))) fun E => ⟨(E, 0, 0), rfl⟩
  have h2 : Generically fun g : DynIn n d => g.2.2.2 ≠ 0 :=
    ⟨fun g => g.2.2.2, analytic_snd_fd (analytic_snd_fd (analytic_snd_fd analyticOnNhd_id)),
      ⟨(0, 0, 0, 1), one_ne_zero⟩, fun _ h => h⟩
  -- one layer
  have h3 : ∀ ℓ, Generically fun q : (κ ℓ).Wt × DynIn n d =>
      (∃ V : Submodule ℝ (κ ℓ).Wt, sym ℓ ≤ Module.finrank ℝ V
        ∧ ∀ η ∈ V, ∀ v, fderiv ℝ (fun q' => (κ ℓ).out q' v) q.1 η = 0) ∧ q.2.2.2.2 ≠ 0 := fun ℓ =>
    (generically_coord_fd (hsym ℓ).generic_flat (LinearMap.fst ℝ (κ ℓ).Wt (DynIn n d))
      Prod.fst_surjective).and (generically_coord_fd h2
        (LinearMap.snd ℝ (κ ℓ).Wt (DynIn n d)) Prod.snd_surjective)
  exact h1.and (Generically.all fun ℓ =>
    generically_coord_fd (h3 ℓ) (netLayer_dy κ n ℓ) (netLayer_surjective_dy κ n ℓ))

/-- **The upper bound:** at almost all weights the functional dimension under pre-RMSNorm is at most
the number of parameters minus `d (d - 1)/2`, minus the layer symmetries, minus
`L + 2n (n - 1) + 2 (n - 1)`. -/
theorem ae_funDimOf_dynFam_le (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ) {ε : Fin (L + 1) → ℝ}
    {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n) (hL : 2 ≤ L)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ))
    (μ : Measure (NetParams d dIn dOut (LayerWts κ × (Fin L → DynIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (dynFam κ (.rms ε) εg n) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, sym ℓ + dynRedundant n L)
      ≤ Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ × (Fin L → DynIn n d))) := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  filter_upwards [(generically_good_dy κ sym hIn hsym).ae μ] with θ hθ
  obtain ⟨hE, hm⟩ := hθ
  choose V hVdim hVflat using fun ℓ => (hm ℓ).1
  choose ρ hρ using fun ℓ => (hsym ℓ).changeOfBasis (θ.2.1.1 ℓ)
  -- the weights undo the change of basis, and the write gives the factor `-c`
  have hstep : ∀ ℓ (Y : Matrix d d ℝ) (v₀ : V ℓ) (c : ℝ) (v : Matrix T d ℝ),
      fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1.1 ℓ)
          (ρ ℓ Y + ((v₀ : (κ ℓ).Wt) + c • ((0, -(θ.2.1.1 ℓ).2) : (κ ℓ).Wt)))
        + fderiv ℝ ((κ ℓ).out (θ.2.1.1 ℓ)) v (v * Y)
        = (κ ℓ).out (θ.2.1.1 ℓ) v * Y - c • (κ ℓ).out (θ.2.1.1 ℓ) v := by
    intro ℓ Y v₀ c v
    rw [map_add, map_add, map_smul, hVflat ℓ _ v₀.2 v, zero_add,
      fderiv_out_write_dy (κ ℓ) (hκ ℓ), ← hρ ℓ Y v, smul_neg]
    abel
  have h := funDimOf_add_le_dy (dynFam κ (.rms ε) εg n) θ
    (fun x => (analyticOnNhd_dynFam_dy κ hκ (χ := .rms ε) hε hεg n x θ
      (Set.mem_univ _)).differentiableAt) hE (midMove_dy κ V θ.2.1 ρ)
    (fun k h => midMove_zero_dy κ V θ.2.1 ρ (fun ℓ => (hm ℓ).2) h)
    (fun Y hY k x => fderiv_dynFam_eq_zero_dy κ hκ hε hεg hL θ hY (c := k.2.1)
      (ζ := fun ℓ => (k.2.2 ℓ : ConstIn_dy n))
      (flat_line_dy κ θ.2.1 (midMove_dy κ V θ.2.1 ρ (Y, k))
        (fun ℓ v => hstep ℓ Y (k.1 ℓ) (k.2.1 ℓ) v) (fun ℓ => rfl) fun ℓ => (k.2.2 ℓ).2) x)
  have h' := le_finrank_midDirs_dy (n := n) κ V hn hL hVdim
  omega

/-- **The upper bound for the layers of the paper.** -/
theorem functionalDimension_dynamic_le [DecidableEq T] [DecidableEq d] (κ : Fin L → LayerKind T)
    {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 2 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → DynIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (dynFam (fun ℓ => (κ ℓ).spec d) (.rms ε) εg n) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, (κ ℓ).sym + dynRedundant n L)
      ≤ Module.finrank ℝ (NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → DynIn n d))) :=
  ae_funDimOf_dynFam_le _ (fun ℓ => (κ ℓ).sym) hε hεg hn hL hIn
    (fun ℓ => (κ ℓ).hasSymmetries hd t (hκ ℓ)) μ

/-- The connection parameters of a layer: `n² + 2n` constants, `(n + 2) d` entries of the reads and
two scales. -/
private theorem finrank_dynIn_dy {n d : ℕ} : Module.finrank ℝ (DynIn n (Fin d))
    = n ^ 2 + 2 * n + (n + 2) * d + 2 := by
  show Module.finrank ℝ (((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ))
    × ((Fin d → ℝ) × Matrix (Fin d) (Fin n) ℝ × (Fin d → ℝ)) × ℝ × ℝ) = _
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one]
  ring

/-- **The same with natural numbers.** The right side is the number of parameters: a layer has
`n² + 2n` constants, `(n + 2) d` entries of `W_m`, `W_r` and `W_β`, and two scales. -/
theorem funDim_dynamic_le {T d dIn dOut n L : ℕ} {sees : Fin T → Fin T → Prop}
    [DecidableRel sees] {κ : Fin L → PaperLayer} {t : Fin T} {ε : Fin (L + 1) → ℝ}
    {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hd : 2 ≤ d) (hIn : d ≤ dIn)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n) (hL : 2 ≤ L)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      (LayerWts (paperSpec sees κ d) × (Fin L → DynIn n (Fin d))))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (dynFam (paperSpec sees κ d) (.rms ε) εg n) θ + d * (d - 1) / 2
        + ∑ ℓ, (κ ℓ).sym + (L + 2 * n * (n - 1) + 2 * (n - 1))
      ≤ dIn * d + (∑ ℓ, (κ ℓ).params d + L * (n ^ 2 + 2 * n + (n + 2) * d + 2)) + d * dOut := by
  filter_upwards [functionalDimension_dynamic_le (fun ℓ => (κ ℓ).kind sees) hε hεg
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin, Fintype.card_fin]) t
    (fun ℓ => (hκ ℓ).scope hd) hn hL μ] with θ h
  have h1 : Skips.funDimOf (dynFam (paperSpec sees κ d) (.rms ε) εg n) θ
      + (Fintype.card (Fin d) * (Fintype.card (Fin d) - 1) / 2 + ∑ ℓ, ((κ ℓ).kind sees).sym
        + dynRedundant n L)
      ≤ Module.finrank ℝ (NetParams (Fin d) (Fin dIn) (Fin dOut)
        (LayerWts (paperSpec sees κ d) × (Fin L → DynIn n (Fin d)))) := h
  have h2 : ∑ ℓ, ((κ ℓ).kind sees).sym = ∑ ℓ, (κ ℓ).sym :=
    Finset.sum_congr rfl fun ℓ _ => (hκ ℓ).sym_kind
  rw [finrank_netParams, Module.finrank_prod, finrank_layerWts, Module.finrank_pi_fintype,
    Finset.sum_congr rfl fun _ _ => finrank_dynIn_dy, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul, h2, dynRedundant] at h1
  omega

end HyperLatent
