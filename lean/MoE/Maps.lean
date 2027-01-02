import LinearHybrid.Layers.Reduced
import MoE.Rules
import MoE.Pattern
import MoE.Residual

/-!
# The maps of a mixture of experts and its exact reduction

A mixture of `E` SwiGLU experts with `m` hidden units each has the weights `R` (router), `G` (gates
of the units), `V` (values) and `W` (write). With a fixed selection `σ` the following maps keep its
function:

* `R ↦ R + u 1ᵀ`, for a column `u ∈ ℝ^d`, if the gates are a softmax: the logits of every token get
  a common shift;
* `V_j ↦ g_j V_j` and `W_j ↦ W_j / g_j`, for `g_j ≠ 0`.

They fix entries: **the first column of the router becomes `0`** (only for a softmax), and **the
first entry of every `V_j` becomes `1`**. These are `d · shift + E m` entries, as many as the layer
has symmetries.

* `moeMaps`: these maps, in the form that the theorems on networks of `LinearHybrid` use.
* `moeEntries`, `count_moeEntries`, `moe_reducible`: the fixed entries, their number, and the
  reduction, also together with a change of basis of the hidden states.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology
open scoped Matrix.Norms.Elementwise

/-! ### A common shift of the logits -/

/-- **A softmax does not see a common shift of the logits.** -/
theorem normGate_exp_shift {X : Type} (N S : Finset X) (z : X → ℝ) (c : ℝ) :
    normGate Real.exp N S (fun x => z x + c) = normGate Real.exp N S z := by
  funext x
  by_cases hx : x ∈ S
  · rw [normGate_of_mem hx, normGate_of_mem hx]
    simp only [Real.exp_add, ← Finset.sum_mul]
    exact mul_div_mul_right _ _ (Real.exp_pos c).ne'
  · exact (ite_eq_right hx).trans (ite_eq_right hx).symm

/-- The gates do not see a shift `c`, where `c = 0` for normalized sigmoids. -/
theorem Rule.gate_shift {X : Type} [Fintype X] (ρ : Rule) (S : Finset X) (z : X → ℝ) {c : ℝ}
    (hc : ρ = .sigmoidSelected → c = 0) :
    (ρ.gating X).p S (fun x => z x + c) = (ρ.gating X).p S z := by
  cases ρ
  · exact normGate_exp_shift _ _ _ _
  · exact normGate_exp_shift _ _ _ _
  · simp only [hc rfl, add_zero]

/-! ### The layer -/

variable {T d E m : ℕ}

/-- The layer: a mixture of `E` SwiGLU experts with `m` hidden units each, and the selection
`σ`. -/
noncomputable abbrev moeSpec (d : ℕ) (ρ : Rule) (E m : ℕ) (σ : Fin T → Finset (Fin E)) :
    LayerSpec (Fin T) (Fin d) :=
  gluMoE (Fin d) .silu (ρ.gating (Fin E)) σ (Prod.fst : Fin E × Fin m → Fin E)

/-- **The maps inside the layer** (see the header). -/
def Inside (ρ : Rule) (σ : Fin T → Finset (Fin E)) (q q' : (moeSpec d ρ E m σ).Wt) : Prop :=
  ∃ (u : Fin d → ℝ) (g : Fin E × Fin m → ℝ), (ρ = .sigmoidSelected → u = 0) ∧ (∀ j, g j ≠ 0) ∧
    q' = ((Matrix.of fun i x => q.1.1 i x + u i,
      (q.1.2.1, Matrix.of fun i j => g j * q.1.2.2 i j)), Matrix.of fun j k => q.2 j k / g j)

/-- The product with a matrix whose columns are shifted. -/
private theorem mul_shift {ι n : Type} (v : Matrix ι (Fin d) ℝ) (R : Matrix (Fin d) n ℝ)
    (u : Fin d → ℝ) (t : ι) :
    (v * Matrix.of fun i x => R i x + u i) t = fun x => (v * R) t x + v t ⬝ᵥ u := by
  funext x
  show ∑ i, v t i * (R i x + u i) = ∑ i, v t i * R i x + ∑ i, v t i * u i
  simp only [mul_add, Finset.sum_add_distrib]

/-- The product with a matrix whose columns are multiplied by numbers. -/
private theorem mul_scale {ι n : Type} (v : Matrix ι (Fin d) ℝ) (V : Matrix (Fin d) n ℝ)
    (g : n → ℝ) :
    v * (Matrix.of fun i j => g j * V i j) = Matrix.of fun t j => g j * (v * V) t j := by
  refine Matrix.ext fun t j => ?_
  show ∑ i, v t i * (g j * V i j) = g j * ∑ i, v t i * V i j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- **These maps keep the function of the layer.** -/
theorem Inside.out_eq {ρ : Rule} {σ : Fin T → Finset (Fin E)} {q q' : (moeSpec d ρ E m σ).Wt}
    (h : Inside ρ σ q q') (v : Matrix (Fin T) (Fin d) ℝ) :
    (moeSpec d ρ E m σ).out q' v = (moeSpec d ρ E m σ).out q v := by
  obtain ⟨u, g, hu, hg, rfl⟩ := h
  refine Matrix.ext fun t k => Finset.sum_congr rfl fun j _ => ?_
  show (ρ.gating (Fin E)).p (σ t) ((v * Matrix.of fun i x => q.1.1 i x + u i) t) j.1
      * (Skips.silu ((v * q.1.2.1) t j) * (v * Matrix.of fun i j => g j * q.1.2.2 i j) t j)
      * (q.2 j k / g j)
    = (ρ.gating (Fin E)).p (σ t) ((v * q.1.1) t) j.1
      * (Skips.silu ((v * q.1.2.1) t j) * (v * q.1.2.2) t j) * q.2 j k
  rw [mul_shift, ρ.gate_shift _ _ fun h => by rw [hu h]; exact dotProduct_zero _, mul_scale]
  have h1 := hg j
  show _ * (_ * (g j * (v * q.1.2.2) t j)) * (q.2 j k / g j) = _
  field_simp

/-- A matrix product is analytic in both factors. -/
private theorem analyticAt_mul_mps {n p P : Type*} [Fintype n] [Fintype p] [NormedAddCommGroup P]
    [NormedSpace ℝ P] {A : P → Matrix (Fin d) n ℝ} {B : P → Matrix n p ℝ} {x : P}
    (hA : AnalyticAt ℝ A x) (hB : AnalyticAt ℝ B x) : AnalyticAt ℝ (fun y => A y * B y) x :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => Finset.analyticAt_fun_sum _ fun l _ =>
    (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA i) l).fun_mul
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hB l) j)

/-- **At almost all weights these maps give a surface of dimension `d · shift + E m`.** -/
private theorem generically_surface (hd : 0 < d) (hE : 0 < E) (ρ : Rule)
    (σ : Fin T → Finset (Fin E)) : Generically fun q : (moeSpec d ρ E m σ).Wt =>
      Surface (Inside ρ σ q) (d * ρ.shift + E * m) q := by
  let i₀ : Fin d := ⟨0, hd⟩
  let x₀ : Fin E := ⟨0, hE⟩
  -- the first entries of the value columns do not vanish
  have h0 : Generically fun q : (moeSpec d ρ E m σ).Wt => ∀ j, q.1.2.2 i₀ j ≠ 0 :=
    Generically.all fun j => by
      let l : (moeSpec d ρ E m σ).Wt →ₗ[ℝ] ℝ :=
        { toFun := fun q => q.1.2.2 i₀ j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact ⟨l, fun x _ => (LinearMap.toContinuousLinearMap l).analyticAt x,
        ⟨((0, (0, Matrix.of fun _ _ => 1)), 0), one_ne_zero⟩, fun _ h => h⟩
  refine h0.mono fun q hq => ?_
  let M : Type := (Fin ρ.shift → Fin d → ℝ) × (Fin E × Fin m → ℝ)
  have hshift : ∀ s s' : Fin ρ.shift, s = s' := by
    intro s s'
    have h1 : ρ.shift ≤ 1 := by cases ρ <;> simp [Rule.shift]
    exact Fin.ext (by omega)
  have a1 : AnalyticAt ℝ (fun y : M => fun j => 1 + y.2 j) 0 :=
    analyticAt_pi_iff.2 fun j => analyticAt_const.fun_add (analyticAt_pi_iff.1 analyticAt_snd j)
  have n1 : ∀ j, (1 + (0 : M).2 j : ℝ) ≠ 0 := fun j => by
    show (1 + 0 : ℝ) ≠ 0
    norm_num
  let ψ : (moeSpec d ρ E m σ).Wt →ₗ[ℝ] M :=
    { toFun := fun q' => (fun _ i => q'.1.1 i x₀, fun j => q'.1.2.2 i₀ j / q.1.2.2 i₀ j)
      map_add' := fun _ _ => Prod.ext rfl (funext fun _ => add_div _ _ _)
      map_smul' := fun _ _ => Prod.ext rfl (funext fun _ => mul_div_assoc _ _ _) }
  refine Surface.of_leftInverse (M := M) ?_ (φ := fun y =>
    ((Matrix.of fun i x => q.1.1 i x + ∑ s, y.1 s i,
      (q.1.2.1, Matrix.of fun i j => (1 + y.2 j) * q.1.2.2 i j)),
        Matrix.of fun j k => q.2 j k / (1 + y.2 j))) ?_ ?_ ψ ?_ ?_
  · simp only [M, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, smul_eq_mul, mul_one]
    ring
  · have h0 : ∀ s, AnalyticAt ℝ (fun y : M => y.1 s) 0 := analyticAt_pi_iff.1 analyticAt_fst
    have h1 : ∀ i, AnalyticAt ℝ (fun y : M => ∑ s, y.1 s i) 0 := fun i =>
      Finset.analyticAt_fun_sum _ fun s _ => analyticAt_pi_iff.1 (h0 s) i
    refine AnalyticAt.prod (AnalyticAt.prod ?_ (analyticAt_const.prod ?_)) ?_
    · exact analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun x =>
        analyticAt_const.fun_add (h1 i)
    · exact analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
        (analyticAt_pi_iff.1 a1 j).fun_mul analyticAt_const
    · exact analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.2 fun k =>
        analyticAt_const.fun_div (analyticAt_pi_iff.1 a1 j) (n1 j)
  · refine Prod.ext (Prod.ext (Matrix.ext fun i x => ?_) (Prod.ext rfl (Matrix.ext fun i j => ?_)))
      (Matrix.ext fun j k => ?_)
    · show q.1.1 i x + ∑ s : Fin ρ.shift, (0 : ℝ) = q.1.1 i x
      rw [Finset.sum_const_zero, add_zero]
    · show (1 + 0 : ℝ) * q.1.2.2 i j = q.1.2.2 i j
      rw [add_zero, one_mul]
    · show q.2 j k / (1 + 0 : ℝ) = q.2 j k
      rw [add_zero, div_one]
  · refine .of_forall fun y => Prod.ext (funext fun s => funext fun i => ?_) (funext fun j => ?_)
    · show q.1.1 i x₀ + ∑ s', y.1 s' i = q.1.1 i x₀ + y.1 s i
      rw [Finset.sum_eq_single s (fun s' _ h => absurd (hshift s' s) h) fun h =>
        absurd (Finset.mem_univ s) h]
    · show (1 + y.2 j) * q.1.2.2 i₀ j / q.1.2.2 i₀ j = q.1.2.2 i₀ j / q.1.2.2 i₀ j + y.2 j
      rw [mul_div_cancel_right₀ _ (hq j), div_self (hq j)]
  · have h1 : ∀ᶠ y : M in 𝓝 0, ∀ j, 1 + y.2 j ≠ 0 := eventually_all.2 fun j =>
      (analyticAt_pi_iff.1 a1 j).continuousAt.eventually_ne (n1 j)
    filter_upwards [h1] with y hy
    refine ⟨fun i => ∑ s, y.1 s i, fun j => 1 + y.2 j, fun h => funext fun i => ?_, hy, rfl⟩
    subst h
    rfl

/-- The inner weights of the layer: the router, the gate columns and the value columns. -/
abbrev MoEIn (d E m : ℕ) : Type := Matrix (Fin d) (Fin E) ℝ ×
  (Matrix (Fin d) (Fin E × Fin m) ℝ × Matrix (Fin d) (Fin E × Fin m) ℝ)

/-- The product of a matrix with all columns that act on the input. -/
private def mulReads (A : Matrix (Fin d) (Fin d) ℝ) (R : MoEIn d E m) : MoEIn d E m :=
  (A * R.1, (A * R.2.1, A * R.2.2))

private theorem analyticOnNhd_mulReads : AnalyticOnNhd ℝ
    (fun p : Matrix (Fin d) (Fin d) ℝ × MoEIn d E m => mulReads p.1 p.2) Set.univ := fun _ _ =>
  (analyticAt_mul_mps analyticAt_fst (analyticAt_fst.comp analyticAt_snd)).prod
    ((analyticAt_mul_mps analyticAt_fst
      (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))).prod
        (analyticAt_mul_mps analyticAt_fst
          (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))))

/-- **The maps of the layer,** in the form of `LinearHybrid/Networks/Maps.lean`. -/
noncomputable def moeMaps (hd : 0 < d) (hE : 0 < E) (ρ : Rule) (σ : Fin T → Finset (Fin E)) :
    LayerMaps (moeSpec d ρ E m σ) (d * ρ.shift + E * m) where
  inside := Inside ρ σ
  changeReads := mulReads
  out_eq h v := h.out_eq v
  f_changeReads A R v := by
    show Matrix.of (fun t j => (ρ.gating (Fin E)).p (σ t) ((v * (A * R.1)) t) j.1
        * (Skips.silu ((v * (A * R.2.1)) t j) * (v * (A * R.2.2)) t j))
      = Matrix.of fun t j => (ρ.gating (Fin E)).p (σ t) ((v * A * R.1) t) j.1
        * (Skips.silu ((v * A * R.2.1) t j) * (v * A * R.2.2) t j)
    rw [Matrix.mul_assoc v A R.1, Matrix.mul_assoc v A R.2.1, Matrix.mul_assoc v A R.2.2]
  changeReads_one R :=
    Prod.ext (Matrix.one_mul R.1) (Prod.ext (Matrix.one_mul R.2.1) (Matrix.one_mul R.2.2))
  changeReads_mul A B R := Prod.ext (Matrix.mul_assoc A B R.1).symm
    (Prod.ext (Matrix.mul_assoc A B R.2.1).symm (Matrix.mul_assoc A B R.2.2).symm)
  inside_changeReads := by
    rintro q _ ⟨u, g, hu, hg, rfl⟩ A
    refine ⟨fun i => A i ⬝ᵥ u, g, fun h => funext fun i => by
      rw [hu h]
      exact dotProduct_zero _, hg,
        Prod.ext (Prod.ext ?_ (Prod.ext rfl (mul_scale A q.1.2.2 g))) rfl⟩
    exact funext fun i => mul_shift A q.1.1 u i
  analytic_changeReads := analyticOnNhd_mulReads
  surface := generically_surface hd hE ρ σ

/-! ### The fixed entries -/

/-- **The fixed entries:** the first column of the router is `0`, if the gates are a softmax, and
the first entries of the value columns are `1`. -/
noncomputable def moeEntries (d : ℕ) (hE : 0 < E) (ρ : Rule) (m : ℕ) : Entries (MoEIn d E m) :=
  .prod (.mat (I := Fin ρ.shift × Fin d) (fun x => (x.2, ⟨0, hE⟩)) fun _ => 0)
    (.prod .none (.oneRow id))

/-- **Their number** is the number of symmetries of the layer. -/
theorem count_moeEntries (hd : 0 < d) (hE : 0 < E) (ρ : Rule) :
    (moeEntries d hE ρ m).count = d * ρ.shift + E * m := by
  rw [moeEntries, Entries.count_prod, Entries.count_mat, Entries.count_prod, Entries.count_none,
    Entries.count_oneRow hd]
  simp only [Fintype.card_prod, Fintype.card_fin, zero_add]
  ring

theorem distinct_moeEntries (hE : 0 < E) (ρ : Rule) : (moeEntries d hE ρ m).Distinct := by
  refine Entries.distinct_prod (Entries.distinct_mat (fun x y h => ?_) _)
    (Entries.distinct_prod Entries.distinct_none (Entries.distinct_oneRow Function.injective_id))
  have h1 : ρ.shift ≤ 1 := by cases ρ <;> simp [Rule.shift]
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext_iff.1 h).1

/-- The reduction of the router. -/
private theorem reducibleBy_router (hE : 0 < E) (ρ : Rule) :
    ReducibleBy (d := d) (E := Matrix (Fin d) (Fin E) ℝ)
      (.mat (I := Fin ρ.shift × Fin d) (fun x => (x.2, ⟨0, hE⟩)) fun _ => 0) fun B R R' =>
        ∃ u : Fin d → ℝ, (ρ = .sigmoidSelected → u = 0) ∧
          R' = Matrix.of fun i x => (B * R) i x + u i := by
  refine ⟨fun _ _ => 1, analyticOnNhd_const, ⟨0, one_ne_zero⟩, fun A R _ S _ => ?_⟩
  by_cases h : ρ = .sigmoidSelected
  · subst h
    exact ⟨S * A * R, fun x => x.1.elim0, 0, fun _ => rfl,
      Matrix.ext fun i x => (add_zero _).symm⟩
  · exact ⟨_, fun x => add_neg_cancel _, fun i => -(S * A * R) i ⟨0, hE⟩, fun h' => absurd h' h,
      rfl⟩

/-- **The exact reduction of the layer,** also together with a change of basis of the hidden
states. -/
theorem moe_reducible (hd : 0 < d) (hE : 0 < E) (ρ : Rule) (σ : Fin T → Finset (Fin E)) {N : ℕ}
    (num : Fin E × Fin m → Fin N) :
    (moeMaps hd hE ρ σ).Reducible (moeEntries d hE ρ m) num := by
  refine LayerMaps.Reducible.of_diagonal (s := moeSpec d ρ E m σ) ?_ num
  have h1 := (reducibleBy_router (d := d) hE ρ).prod ((ReducibleBy.free
    (R := fun (B : Matrix (Fin d) (Fin d) ℝ) (G G' : Matrix (Fin d) (Fin E × Fin m) ℝ) =>
      G' = B * G)
      fun B G => ⟨B * G, rfl⟩).prod (reducibleBy_columns hd (id : Fin E × Fin m → Fin E × Fin m)))
  refine ReducibleBy.mono h1 fun B R R' hR => ?_
  obtain ⟨⟨u, hu, h2⟩, h3, b, hb, h4, -⟩ := hR
  exact ⟨b, hb, fun W => ⟨u, b, hu, hb,
    Prod.ext (Prod.ext h2 (Prod.ext h3 (Matrix.ext fun i j => h4 i j))) rfl⟩⟩

end MoE
