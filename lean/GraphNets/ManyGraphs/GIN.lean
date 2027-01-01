import GraphNets.General.Graphs
import GraphNets.General.Moves
import GraphNets.General.Volume

/-!
# Theorem 1 for GIN

Paper, Appendix A: "The first state is `x_v`. Each of `L` layers takes the sum over a node and its
neighbors, and applies two maps `s ↦ ReLU((s W + b - μ) / ς ∘ γ + β)` to `h` units each. The rows
`μ` and `ς` are the stored means and standard deviations of the batch normalization, and `γ` and `β`
its trained gains and offsets. The output is `softmax(∑_{l=0}^L s^(l) U_l + u_l)`, where `s^(l)` is
the sum of the states after layer `l` over all nodes."

Here `L = m + 1`: the first layer reads the features, and the `m` others read states with `h`
numbers.

* `gin`: this network. The stored means and standard deviations are no parameters.
* `ae_funDim_gin`: for almost all weights at least `7 h L + L C + F + 1` parameters are redundant.
* `gin_molecules`: the numbers for the default sizes of the public code, `1,808` of `31,192`.
-/

-- the spaces of the parameters are products of many parts
set_option synthInstance.maxSize 2000

namespace GraphNets

open Matrix MeasureTheory

variable {φ a h κ : Type} {m : ℕ} [Fintype φ] [Fintype a] [Fintype h] [Fintype κ]

/-- The parameters `(W, b, γ, β)` of a map with batch normalization and ReLU. -/
abbrev BnParams (a h : Type) : Type := (a → h → ℝ) × (h → ℝ) × (h → ℝ) × (h → ℝ)

/-- The stored means `μ` and standard deviations `ς` of a batch normalization. -/
structure BnStats (h : Type) where
  mean : h → ℝ
  std : h → ℝ
  std_pos : ∀ i, 0 < std i

/-- The map `s ↦ ReLU((s W + b - μ) / ς ∘ γ + β)`. -/
noncomputable def bnMap (N : BnStats h) : BnParams a h → (a → ℝ) → h → ℝ
  | (W, b, γ, β), s => reluRow fun i =>
    ((s ᵥ* of W) i + b i - N.mean i) / N.std i * γ i + β i

/-- **A layer of GIN:** the sum over a node and its neighbors, and two maps. -/
noncomputable def ginLayer (N₁ N₂ : BnStats h) (p : BnParams a h × BnParams h h) (G : Graph φ)
    (s : Fin G.n → a → ℝ) (v : Fin G.n) : h → ℝ :=
  bnMap N₂ p.2 (bnMap N₁ p.1 (s v + ∑ w ∈ G.neighbors v, s w))

/-- The parameters of GIN: the first layer, the other layers, `(U₀, u₀)`, and `(U_l, u_l)` for the
states after the layers. -/
abbrev GinParams (φ h κ : Type) (m : ℕ) : Type :=
  (BnParams φ h × BnParams h h) × (Fin m → BnParams h h × BnParams h h) ×
  ((φ → κ → ℝ) × (κ → ℝ)) × (Fin (m + 1) → (h → κ → ℝ) × (κ → ℝ))

/-- The states after every layer. `N l` has the stored numbers of the two maps in layer `l`. -/
noncomputable def ginStates (N : Fin (m + 1) → BnStats h × BnStats h) (θ : GinParams φ h κ m)
    (G : Graph φ) : Fin (m + 1) → Fin G.n → h → ℝ :=
  Fin.induction (ginLayer (N 0).1 (N 0).2 θ.1 G G.x)
    fun l s => ginLayer (N l.succ).1 (N l.succ).2 (θ.2.1 l) G s

/-- **GIN** for classes of graphs. -/
noncomputable def gin (N : Fin (m + 1) → BnStats h × BnStats h) (θ : GinParams φ h κ m)
    (G : Graph φ) : κ → ℝ :=
  softmaxRow (((∑ v, G.x v) ᵥ* of θ.2.2.1.1 + θ.2.2.1.2)
    + ∑ l, ((∑ v, ginStates N θ G l v) ᵥ* of (θ.2.2.2 l).1 + (θ.2.2.2 l).2))

/-! ### The moves of one map -/

/-- The moves of the units of a map: a gain, an offset and a scale for every unit. -/
private abbrev UnitMoves (h : Type) : Type := (h → ℝ) × (h → ℝ) × (h → ℝ)

/-- **The moves of a map** at the time `t`. The gains `g` go from `γ` into `W` and `b - μ`, the
offsets `o` go from `β` into `b`, and the units are multiplied by `exp (t u)`. The inputs are
multiplied by `exp (t r)`, and `W` takes this up. -/
private noncomputable def bnMove (N : BnStats h) (p : BnParams a h) :
    (a → ℝ) × UnitMoves h → ℝ → BnParams a h
  | (r, g, o, u), t =>
    (fun i j => Real.exp (t * (g j - r i)) * p.1 i j,
      fun j => N.mean j + Real.exp (t * g j) * (p.2.1 j - N.mean j + t * (o j * N.std j)),
      fun j => Real.exp (t * (u j - g j)) * p.2.2.1 j,
      fun j => Real.exp (t * u j) * (p.2.2.2 j - t * (o j * p.2.2.1 j)))

/-- The velocities of these moves. -/
private noncomputable def bnVel (N : BnStats h) (p : BnParams a h) :
    ((a → ℝ) × UnitMoves h) →ₗ[ℝ] BnParams a h where
  toFun v := (fun i j => (v.2.1 j - v.1 i) * p.1 i j,
    fun j => v.2.1 j * (p.2.1 j - N.mean j) + v.2.2.1 j * N.std j,
    fun j => (v.2.2.2 j - v.2.1 j) * p.2.2.1 j,
    fun j => v.2.2.2 j * p.2.2.2 j - v.2.2.1 j * p.2.2.1 j)
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext <;> simp <;> ring
  map_smul' c v := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> funext <;> simp <;> ring

omit [Fintype h] in
/-- The moves of a map multiply its units by `exp (t u)`. -/
private theorem bnMap_bnMove (N : BnStats h) (p : BnParams a h) (v : (a → ℝ) × UnitMoves h) (t : ℝ)
    (s : a → ℝ) : bnMap N (bnMove N p v t) (fun i => Real.exp (t * v.1 i) * s i)
      = fun j => Real.exp (t * v.2.2.2 j) * bnMap N p s j := by
  obtain ⟨W, b, γ, β⟩ := p
  obtain ⟨r, g, o, u⟩ := v
  funext j
  have hs : ((fun i => Real.exp (t * r i) * s i) ᵥ* of fun i j =>
      Real.exp (t * (g j - r i)) * W i j) j = Real.exp (t * g j) * (s ᵥ* of W) j := by
    simp only [vecMul, dotProduct, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, Real.exp_sub]
    field_simp
  have hN := (N.std_pos j).ne'
  simp only [bnMap, bnMove, reluRow]
  rw [hs, mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero, mul_sub, Real.exp_sub]
  congr 1
  field_simp
  ring

/-- The derivative of one entry of a move. -/
private theorem hasDerivAt_entry (c k x y : ℝ) :
    HasDerivAt (fun t : ℝ => k + Real.exp (t * c) * (x + t * y)) (c * x + y) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (t * c)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).exp
  have h2 : HasDerivAt (fun t : ℝ => x + t * y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  simpa using (h1.mul h2).const_add k

omit [Fintype a] [Fintype h] in
/-- The moves of a map start at its weights. -/
private theorem bnMove_zero (N : BnStats h) (p : BnParams a h) (v : (a → ℝ) × UnitMoves h) :
    bnMove N p v 0 = p := by
  simp [bnMove]

/-- The velocity of the moves of a map. -/
private theorem hasDerivAt_bnMove (N : BnStats h) (p : BnParams a h) (v : (a → ℝ) × UnitMoves h) :
    HasDerivAt (bnMove N p v) (bnVel N p v) 0 := by
  refine .prodMk ?_ (.prodMk ?_ (.prodMk ?_ ?_))
  · refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
    simpa using hasDerivAt_entry (v.2.1 j - v.1 i) 0 (p.1 i j) 0
  · exact hasDerivAt_pi.2 fun j => hasDerivAt_entry _ _ _ _
  · refine hasDerivAt_pi.2 fun j => ?_
    simpa using hasDerivAt_entry (v.2.2.2 j - v.2.1 j) 0 (p.2.2.1 j) 0
  · refine hasDerivAt_pi.2 fun j => ?_
    simpa [sub_eq_add_neg] using
      hasDerivAt_entry (v.2.2.2 j) 0 (p.2.2.2 j) (-(v.2.2.1 j * p.2.2.1 j))

/-- A map whose moves have different velocities: no gain is zero, and no column of `W`. -/
private def Regular (p : BnParams a h) : Prop := (∀ j, ∃ i, p.1 i j ≠ 0) ∧ ∀ j, p.2.2.1 j ≠ 0

omit [Fintype a] [Fintype h] in
/-- If the inputs keep their scale, different moves of a regular map have different velocities. -/
private theorem eq_zero_of_bnVel (N : BnStats h) {p : BnParams a h} (hp : Regular p)
    {v : UnitMoves h} (hv : bnVel N p (0, v) = 0) : v = 0 := by
  simp only [bnVel, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, funext_iff, Pi.zero_apply,
    sub_zero, mul_eq_zero] at hv
  obtain ⟨h1, h2, h3, -⟩ := hv
  have hg : ∀ j, v.1 j = 0 := fun j => by
    obtain ⟨i, hi⟩ := hp.1 j
    exact (h1 i j).resolve_right hi
  have hu : ∀ j, v.2.2 j = 0 := fun j => by
    simpa [hg j] using (h3 j).resolve_right (hp.2 j)
  have ho : ∀ j, v.2.1 j = 0 := fun j => by
    simpa [hg j, (N.std_pos j).ne'] using h2 j
  exact Prod.ext (funext hg) (Prod.ext (funext ho) (funext hu))

omit [Fintype a] in
/-- A map that is a part of the weights is regular at almost all weights. -/
private theorem ae_regular [Nonempty a] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasureSpace P] [HaarVolume P] (L : P →ₗ[ℝ] BnParams a h)
    (hL : ∃ θ, L θ = 1) : ∀ᵐ θ : P, Regular (L θ) := by
  obtain ⟨θ₁, h₁⟩ := hL
  let i : a := Classical.arbitrary a
  have h2 : ∀ᵐ θ : P, ∀ j, (L θ).1 i j ≠ 0 := ae_all_iff.2 fun j =>
    ae_volume_apply_ne_zero ((.proj j ∘ₗ .proj i ∘ₗ .fst ℝ _ _) ∘ₗ L) (p₀ := θ₁) (by simp [h₁])
  have h3 : ∀ᵐ θ : P, ∀ j, (L θ).2.2.1 j ≠ 0 := ae_all_iff.2 fun j =>
    ae_volume_apply_ne_zero ((.proj j ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _) ∘ₗ L)
      (p₀ := θ₁) (by simp [h₁])
  filter_upwards [h2, h3] with θ h2 h3
  exact ⟨fun j => ⟨i, h2 j⟩, h3⟩

/-! ### The moves of a layer -/

/-- The moves of the two maps of a layer. The second map takes up the scales of the first. -/
private noncomputable def layerMove (N : BnStats h × BnStats h) (p : BnParams a h × BnParams h h)
    (v : (a → ℝ) × UnitMoves h × UnitMoves h) (t : ℝ) : BnParams a h × BnParams h h :=
  (bnMove N.1 p.1 (v.1, v.2.1) t, bnMove N.2 p.2 (v.2.1.2.2, v.2.2) t)

/-- The velocities of the moves of a layer. -/
private noncomputable def layerVel (N : BnStats h × BnStats h) (p : BnParams a h × BnParams h h) :
    ((a → ℝ) × UnitMoves h × UnitMoves h) →ₗ[ℝ] BnParams a h × BnParams h h where
  toFun v := (bnVel N.1 p.1 (v.1, v.2.1), bnVel N.2 p.2 (v.2.1.2.2, v.2.2))
  map_add' _ _ := Prod.ext (map_add (bnVel N.1 p.1) (_, _) (_, _))
    (map_add (bnVel N.2 p.2) (_, _) (_, _))
  map_smul' _ _ := Prod.ext (map_smul (bnVel N.1 p.1) _ (_, _)) (map_smul (bnVel N.2 p.2) _ (_, _))

omit [Fintype φ] in
/-- The moves of a layer multiply its units by `exp (t u)`. -/
private theorem ginLayer_layerMove (N : BnStats h × BnStats h) (p : BnParams a h × BnParams h h)
    (v : (a → ℝ) × UnitMoves h × UnitMoves h) (t : ℝ) (G : Graph φ) (s : Fin G.n → a → ℝ) :
    ginLayer N.1 N.2 (layerMove N p v t) G (fun w i => Real.exp (t * v.1 i) * s w i)
      = fun w j => Real.exp (t * v.2.2.2.2 j) * ginLayer N.1 N.2 p G s w j := by
  funext w
  have hs : (fun i => Real.exp (t * v.1 i) * s w i) + ∑ w' ∈ G.neighbors w,
      (fun i => Real.exp (t * v.1 i) * s w' i)
      = fun i => Real.exp (t * v.1 i) * (s w + ∑ w' ∈ G.neighbors w, s w') i := by
    funext i
    simp [Finset.sum_apply, mul_add, Finset.mul_sum]
  simp only [ginLayer, layerMove]
  rw [hs]
  exact (congrArg _ (bnMap_bnMove N.1 p.1 (v.1, v.2.1) t _)).trans
    (bnMap_bnMove N.2 p.2 (v.2.1.2.2, v.2.2) t _)

omit [Fintype a] [Fintype h] in
/-- If the inputs keep their scale, different moves of a layer have different velocities. -/
private theorem eq_zero_of_layerVel (N : BnStats h × BnStats h) {p : BnParams a h × BnParams h h}
    (h₁ : Regular p.1) (h₂ : Regular p.2) {v : UnitMoves h × UnitMoves h}
    (hv : layerVel N p (0, v) = 0) : v = 0 := by
  have h1 : v.1 = 0 := eq_zero_of_bnVel N.1 h₁ (congrArg Prod.fst hv)
  have h2 := congrArg Prod.snd hv
  simp only [layerVel, LinearMap.coe_mk, AddHom.coe_mk, h1] at h2
  exact Prod.ext h1 (eq_zero_of_bnVel N.2 h₂ h2)

/-! ### The moves of the network -/

/-- **The moves of GIN:** those of the maps in all layers, a number for every row of `U₀` and of
every `U_l`, changes of the biases `u_l`, and a number for all classes. -/
private abbrev GinMoves (φ h κ : Type) (m : ℕ) : Type :=
  (Fin (m + 1) → UnitMoves h × UnitMoves h) × (φ → ℝ) × (Fin (m + 1) → h → ℝ) ×
  (Fin (m + 1) → κ → ℝ) × ℝ

/-- The moves of GIN at the time `t`. Every layer and every `U_l` takes up the scales of the units
that it reads, and `u₀` balances the changes of the other biases. -/
private noncomputable def ginMove (N : Fin (m + 1) → BnStats h × BnStats h) (θ : GinParams φ h κ m)
    (v : GinMoves φ h κ m) (t : ℝ) : GinParams φ h κ m :=
  (layerMove (N 0) θ.1 (0, v.1 0) t,
    fun l => layerMove (N l.succ) (θ.2.1 l) ((v.1 l.castSucc).2.2.2, v.1 l.succ) t,
    (fun i k => θ.2.2.1.1 i k + t * v.2.1 i,
      fun k => θ.2.2.1.2 k + t * (v.2.2.2.2 - ∑ l, v.2.2.2.1 l k)),
    fun l => (fun i k => Real.exp (t * -(v.1 l).2.2.2 i) * ((θ.2.2.2 l).1 i k + t * v.2.2.1 l i),
      fun k => (θ.2.2.2 l).2 k + t * v.2.2.2.1 l k))

/-- The velocities of the moves of GIN. -/
private noncomputable def ginVel (N : Fin (m + 1) → BnStats h × BnStats h)
    (θ : GinParams φ h κ m) : GinMoves φ h κ m →ₗ[ℝ] GinParams φ h κ m where
  toFun v := (layerVel (N 0) θ.1 (0, v.1 0),
    fun l => layerVel (N l.succ) (θ.2.1 l) ((v.1 l.castSucc).2.2.2, v.1 l.succ),
    (fun i _ => v.2.1 i, fun k => v.2.2.2.2 - ∑ l, v.2.2.2.1 l k),
    fun l => (fun i k => -(v.1 l).2.2.2 i * (θ.2.2.2 l).1 i k + v.2.2.1 l i, v.2.2.2.1 l))
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext (funext fun l => map_add (layerVel _ _) (_, _) (_, _))
      (Prod.ext (Prod.ext rfl ?_) (funext fun l => Prod.ext ?_ rfl)))
    · simpa using map_add (layerVel (N 0) θ.1) (0, v.1 0) (0, w.1 0)
    · funext k
      simp [Finset.sum_add_distrib]
      ring
    · funext i k
      simp
      ring
  map_smul' c v := by
    refine Prod.ext ?_ (Prod.ext (funext fun l => map_smul (layerVel _ _) _ (_, _))
      (Prod.ext (Prod.ext rfl ?_) (funext fun l => Prod.ext ?_ rfl)))
    · simpa using map_smul (layerVel (N 0) θ.1) c (0, v.1 0)
    · funext k
      simp [Finset.mul_sum, mul_sub]
    · funext i k
      simp
      ring

omit [Fintype φ] [Fintype h] [Fintype κ] in
/-- The moves of GIN start at its weights. -/
private theorem ginMove_zero (N : Fin (m + 1) → BnStats h × BnStats h) (θ : GinParams φ h κ m)
    (v : GinMoves φ h κ m) : ginMove N θ v 0 = θ := by
  simp [ginMove, layerMove, bnMove_zero]

/-- The velocity of the moves of GIN. -/
private theorem hasDerivAt_ginMove (N : Fin (m + 1) → BnStats h × BnStats h)
    (θ : GinParams φ h κ m) (v : GinMoves φ h κ m) :
    HasDerivAt (ginMove N θ v) (ginVel N θ v) 0 := by
  have hl : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => x + t * y) y 0 := fun x y => by
    simpa using hasDerivAt_entry 0 0 x y
  have hp : ∀ {a : Type} [Fintype a] (N : BnStats h × BnStats h) (p : BnParams a h × BnParams h h)
      (v : (a → ℝ) × UnitMoves h × UnitMoves h), HasDerivAt (layerMove N p v) (layerVel N p v) 0 :=
    fun N p v => (hasDerivAt_bnMove _ _ _).prodMk (hasDerivAt_bnMove _ _ _)
  refine (hp _ _ _).prodMk (.prodMk (hasDerivAt_pi.2 fun l => hp _ _ _) (.prodMk (.prodMk ?_ ?_)
    (hasDerivAt_pi.2 fun l => .prodMk ?_ ?_)))
  · exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => hl _ _
  · exact hasDerivAt_pi.2 fun k => hl _ _
  · refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => ?_
    simpa using hasDerivAt_entry (-(v.1 l).2.2.2 i) 0 ((θ.2.2.2 l).1 i k) (v.2.2.1 l i)
  · exact hasDerivAt_pi.2 fun k => hl _ _

omit [Fintype κ] in
/-- The moves multiply the states after every layer by the scales of this layer. -/
private theorem ginStates_ginMove (N : Fin (m + 1) → BnStats h × BnStats h) (θ : GinParams φ h κ m)
    (v : GinMoves φ h κ m) (t : ℝ) (G : Graph φ) (l : Fin (m + 1)) :
    ginStates N (ginMove N θ v t) G l
      = fun w i => Real.exp (t * (v.1 l).2.2.2 i) * ginStates N θ G l w i := by
  induction l using Fin.induction with
  | zero =>
    have h0 := ginLayer_layerMove (N 0) θ.1 (0, v.1 0) t G G.x
    simp only [Pi.zero_apply, mul_zero, Real.exp_zero, one_mul] at h0
    exact h0
  | succ l ih =>
    simp only [ginStates, Fin.induction_succ] at ih ⊢
    rw [ih]
    exact ginLayer_layerMove (N l.succ) (θ.2.1 l) ((v.1 l.castSucc).2.2.2, v.1 l.succ) t G _

/-- **The moves keep all outputs.** -/
private theorem gin_ginMove (N : Fin (m + 1) → BnStats h × BnStats h) (θ : GinParams φ h κ m)
    (v : GinMoves φ h κ m) (t : ℝ) (G : Graph φ) : gin N (ginMove N θ v t) G = gin N θ G := by
  have hU : ∀ l k, ((∑ w, ginStates N (ginMove N θ v t) G l w)
      ᵥ* of ((ginMove N θ v t).2.2.2 l).1) k = ((∑ w, ginStates N θ G l w) ᵥ* of (θ.2.2.2 l).1) k
        + ∑ i, (∑ w, ginStates N θ G l w) i * (t * v.2.2.1 l i) := fun l k => by
    rw [← vecMul_add_row, ginStates_ginMove]
    simp only [vecMul, dotProduct, of_apply, ginMove, Finset.sum_apply, ← Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_neg, Real.exp_neg]
    field_simp
  refine Eq.trans (congrArg softmaxRow (funext fun k => ?_)) (softmaxRow_add_const _
    (∑ i, (∑ w, G.x w) i * (t * v.2.1 i) + t * v.2.2.2.2
      + ∑ l, ∑ i, (∑ w, ginStates N θ G l w) i * (t * v.2.2.1 l i)))
  simp only [Pi.add_apply, Finset.sum_apply, hU]
  simp only [ginMove, vecMul_add_row, Finset.sum_apply, Finset.sum_add_distrib, mul_sub,
    Finset.mul_sum]
  ring

omit [Fintype φ] [Fintype h] [Fintype κ] in
/-- If all maps are regular, different moves have different velocities. -/
private theorem ginVel_injective [Nonempty κ] (N : Fin (m + 1) → BnStats h × BnStats h)
    {θ : GinParams φ h κ m} (h₀ : Regular θ.1.1 ∧ Regular θ.1.2)
    (h₁ : ∀ l, Regular (θ.2.1 l).1 ∧ Regular (θ.2.1 l).2) :
    Function.Injective (ginVel N θ) := by
  refine (injective_iff_map_eq_zero _).2 fun v h => ?_
  simp only [ginVel, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, funext_iff,
    Pi.zero_apply] at h
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h
  let k : κ := Classical.arbitrary κ
  have hm : ∀ l, v.1 l = 0 := fun l => by
    induction l using Fin.induction with
    | zero => exact eq_zero_of_layerVel _ h₀.1 h₀.2 h1
    | succ l ih =>
      have h := h2 l
      rw [ih] at h
      exact eq_zero_of_layerVel _ (h₁ l).1 (h₁ l).2 h
  have hb : ∀ l k, v.2.2.2.1 l k = 0 := fun l k => (h5 l).2 k
  refine Prod.ext (funext hm) (Prod.ext (funext fun i => h3 i k) (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext l i
    simpa [hm l] using (h5 l).1 i k
  · exact funext fun l => funext (hb l)
  · simpa [hb] using h4 k

/-! ### The theorem -/

/-- **Theorem 1 for GIN:** for almost all weights at least `7 h L + L C + F + 1` parameters are
redundant, where `L = m + 1` is the number of layers. -/
theorem ae_funDim_gin [Nonempty φ] [Nonempty h] [Nonempty κ]
    (N : Fin (m + 1) → BnStats h × BnStats h) :
    ∀ᵐ θ : GinParams φ h κ m, funDim (gin N) θ + (7 * Fintype.card h * (m + 1)
      + (m + 1) * Fintype.card κ + Fintype.card φ + 1)
        ≤ Module.finrank ℝ (GinParams φ h κ m) := by
  -- at almost all weights all maps are regular
  let P := GinParams φ h κ m
  have h₀ : ∀ᵐ θ : P, Regular θ.1.1 ∧ Regular θ.1.2 :=
    (ae_regular (P := P) (.fst ℝ _ _ ∘ₗ .fst ℝ _ _) ⟨1, rfl⟩).and
      (ae_regular (P := P) (.snd ℝ _ _ ∘ₗ .fst ℝ _ _) ⟨1, rfl⟩)
  let L (l : Fin m) : P →ₗ[ℝ] BnParams h h × BnParams h h :=
    .proj l ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _
  have h₁ : ∀ᵐ θ : P, ∀ l, Regular (θ.2.1 l).1 ∧ Regular (θ.2.1 l).2 := ae_all_iff.2 fun l =>
    (ae_regular (.fst ℝ _ _ ∘ₗ L l) ⟨1, rfl⟩).and (ae_regular (.snd ℝ _ _ ∘ₗ L l) ⟨1, rfl⟩)
  filter_upwards [h₀, h₁] with θ h₀ h₁
  have h := funDim_add_le_of_injective (F := gin N) _ (ginVel_injective N h₀ h₁) fun v =>
    mem_invisible_of_curve (ginMove N θ v) (ginMove_zero N θ v) (hasDerivAt_ginMove N θ v)
      (.of_forall fun t => gin_ginMove N θ v t)
  refine le_trans (le_of_eq ?_) h
  simp [Module.finrank_prod, Module.finrank_pi_fintype]
  ring

/-- GIN with the default sizes of the public code has `31,192` parameters, and at least `1,808` of
them are redundant. -/
theorem gin_molecules (N : Fin 4 → BnStats (Fin 64) × BnStats (Fin 64)) :
    Module.finrank ℝ (GinParams (Fin 7) (Fin 64) (Fin 2) 3) = 31192 ∧
      ∀ᵐ θ : GinParams (Fin 7) (Fin 64) (Fin 2) 3, 1808 ≤ redundant (gin N) θ := by
  have h0 : Module.finrank ℝ (GinParams (Fin 7) (Fin 64) (Fin 2) 3) = 31192 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
  refine ⟨h0, (ae_funDim_gin N).mono fun θ h => ?_⟩
  simp only [Fintype.card_fin] at h
  rw [redundant]
  omega

end GraphNets
