import SkipsLean.PositionDepth.MixedUpper
import SkipsLean.Dimension.ExpOrbitAttention
import SkipsLean.Dimension.ExpOrbitGated

/-!
# The symmetries inside a block, near the identity

Paper (dimension paper), Corollary 5.3: "by a rescaling of the value of each hidden unit of a
SwiGLU or GeGLU block, close to `1`, and by changes of basis inside the attention heads, close to
the identity", for the blocks of `PositionDepth/MixedSpec.lean`. In every head `(W_Q, W_K, W_V,
W_O) ↦ (W_Q Γ, W_K Γ^{-⊤}, W_V Γ', Γ'^{-1} W_O)` with invertible `Γ`, `Γ'`, where `Γ` commutes with
`R`, so that it preserves the scores; a rescaling of a hidden unit of a gated block is `(e_j, a_j)
↦ (c_j e_j, a_j / c_j)`, `c_j > 0`.

* `PosBlockSpec.InsideNear ρ R W R' W'`: the read `R'` and the write `W'` are the images of `R` and
  `W` under such a map whose matrices and numbers are closer to the identity than `ρ`.
* `PosBlockSpec.InsideNear.f_mul_write`: it does not change the block.
* `PosBlockSpec.Orbit`: these maps form a smooth family of dimension `sym` through `(R, W)`, along
  which the read moves in independent directions; `ae_nonempty_orbit`: at almost all weights every
  block has one.
-/

namespace Skips

open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Elementwise Topology

universe u

variable {T : Type u} {d : Type*}

/-- **The images of a read `R` and a write `W` under the symmetries inside the block** whose
matrices and numbers are closer to the identity than `ρ` (in every entry). Blocks of `tanh` and
GELU units have none but the identity. -/
def PosBlockSpec.InsideNear (ρ : ℝ) : (s : PosBlockSpec T) → Matrix d s.r ℝ → Matrix s.w d ℝ →
    Matrix d s.r ℝ → Matrix s.w d ℝ → Prop
  | @PosBlockSpec.attention _ _ _ H dh _ _ _ _ _ Rm, R, W, R', W' =>
      ∃ Γ Γ' : H → GL dh ℝ,
        (∀ i, (Γ i : Matrix dh dh ℝ) * Rm = Rm * (Γ i : Matrix dh dh ℝ)) ∧
        (∀ i, ‖(Γ i : Matrix dh dh ℝ) - 1‖ < ρ) ∧ (∀ i, ‖(Γ' i : Matrix dh dh ℝ) - 1‖ < ρ) ∧
        (∀ (a : d) (i : H) (k : dh), R' a ((i, Sum.inl k) : H × (dh ⊕ (dh ⊕ dh)))
          = ∑ k', R a ((i, Sum.inl k') : H × (dh ⊕ (dh ⊕ dh))) * (Γ i : Matrix dh dh ℝ) k' k) ∧
        (∀ (a : d) (i : H) (k : dh), R' a ((i, Sum.inr (Sum.inl k)) : H × (dh ⊕ (dh ⊕ dh)))
          = ∑ k', R a ((i, Sum.inr (Sum.inl k')) : H × (dh ⊕ (dh ⊕ dh)))
              * (((Γ i)⁻¹ : GL dh ℝ) : Matrix dh dh ℝ) k k') ∧
        (∀ (a : d) (i : H) (k : dh), R' a ((i, Sum.inr (Sum.inr k)) : H × (dh ⊕ (dh ⊕ dh)))
          = ∑ k', R a ((i, Sum.inr (Sum.inr k')) : H × (dh ⊕ (dh ⊕ dh)))
              * (Γ' i : Matrix dh dh ℝ) k' k) ∧
        ∀ (i : H) (k : dh) (a : d), W' ((i, k) : H × dh) a
          = ∑ k', (((Γ' i)⁻¹ : GL dh ℝ) : Matrix dh dh ℝ) k k' * W ((i, k') : H × dh) a
  | @PosBlockSpec.tanh _ _ _, R, W, R', W' => R' = R ∧ W' = W
  | @PosBlockSpec.gelu _ _ _, R, W, R', W' => R' = R ∧ W' = W
  | @PosBlockSpec.swiglu _ hid _, R, W, R', W' =>
      ∃ c : hid → ℝ, (∀ j, 0 < c j) ∧ (∀ j, |c j - 1| < ρ) ∧
        (∀ (a : d) (j : hid), R' a (Sum.inl j : hid ⊕ hid) = R a (Sum.inl j : hid ⊕ hid)) ∧
        (∀ (a : d) (j : hid), R' a (Sum.inr j : hid ⊕ hid) = c j * R a (Sum.inr j : hid ⊕ hid)) ∧
        ∀ (j : hid) (a : d), W' (j : hid) a = (c j)⁻¹ * W (j : hid) a
  | @PosBlockSpec.geglu _ hid _, R, W, R', W' =>
      ∃ c : hid → ℝ, (∀ j, 0 < c j) ∧ (∀ j, |c j - 1| < ρ) ∧
        (∀ (a : d) (j : hid), R' a (Sum.inl j : hid ⊕ hid) = R a (Sum.inl j : hid ⊕ hid)) ∧
        (∀ (a : d) (j : hid), R' a (Sum.inr j : hid ⊕ hid) = c j * R a (Sum.inr j : hid ⊕ hid)) ∧
        ∀ (j : hid) (a : d), W' (j : hid) a = (c j)⁻¹ * W (j : hid) a

/-! ### Helpers: the maps do not change the block -/

section Block

variable [Fintype T] [Fintype d]

/-- Helper: the attention weights only read the scores of the pairs `t`, `s` such that `t` sees
`s`. -/
private theorem attnWeights_congr_mxo {sees : T → T → Prop} [DecidableRel sees]
    {Z Z' : Matrix T T ℝ} (hZ : ∀ t s, sees t s → Z t s = Z' t s) :
    attnWeights sees Z = attnWeights sees Z' := by
  ext t s
  unfold attnWeights
  simp only [Matrix.of_apply]
  -- the normalizations agree: they sum over the seen tokens only
  have hsum : (∑ s', if sees t s' then Real.exp (Z t s') else 0)
      = ∑ s', if sees t s' then Real.exp (Z' t s') else 0 :=
    Finset.sum_congr rfl fun s' _ => by
      by_cases h' : sees t s'
      · rw [ite_eq_left h', ite_eq_left h', hZ t s' h']
      · rw [ite_eq_right h', ite_eq_right h']
  rw [hsum]
  by_cases h' : sees t s
  · rw [ite_eq_left h', ite_eq_left h', hZ t s h']
  · rw [ite_eq_right h', ite_eq_right h']

/-- Helper: `(q G) K (G⁻¹ kᵀ) = q K kᵀ` when `G` commutes with `K`, written with sums. -/
private theorem score_conj_mxo {n : Type*} [Fintype n] [DecidableEq n] (G : GL n ℝ)
    (K : Matrix n n ℝ) (hG : (G : Matrix n n ℝ) * K = K * (G : Matrix n n ℝ)) (q k : n → ℝ) :
    ∑ j, ∑ j', (∑ l, q l * (G : Matrix n n ℝ) l j) * K j j'
        * (∑ l, k l * ((G⁻¹ : GL n ℝ) : Matrix n n ℝ) j' l)
      = ∑ j, ∑ j', q j * K j j' * k j' := by
  -- both sides are dot products
  have h1 : ∀ a c : n → ℝ, ∑ j, ∑ j', a j * K j j' * c j' = a ⬝ᵥ (K *ᵥ c) := fun a c =>
    Finset.sum_congr rfl fun j _ => by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j' _ => mul_assoc _ _ _
  have h2 : (fun j' => ∑ l, k l * ((G⁻¹ : GL n ℝ) : Matrix n n ℝ) j' l)
      = ((G⁻¹ : GL n ℝ) : Matrix n n ℝ) *ᵥ k :=
    funext fun j' => Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h3 : (fun j => ∑ l, q l * (G : Matrix n n ℝ) l j) = q ᵥ* (G : Matrix n n ℝ) := rfl
  rw [h1 (fun j => ∑ l, q l * (G : Matrix n n ℝ) l j)
    (fun j' => ∑ l, k l * ((G⁻¹ : GL n ℝ) : Matrix n n ℝ) j' l), h1, h2, h3,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hG, Matrix.mul_assoc,
    Units.mul_inv, Matrix.mul_one]

/-- Helper: `(v G) (G⁻¹ w) = v w`, written with sums. -/
private theorem value_conj_mxo {n : Type*} [Fintype n] [DecidableEq n] (G : GL n ℝ)
    (v w : n → ℝ) :
    ∑ k, (∑ l, v l * (G : Matrix n n ℝ) l k)
        * (∑ l, ((G⁻¹ : GL n ℝ) : Matrix n n ℝ) k l * w l) = ∑ k, v k * w k := by
  show (v ᵥ* (G : Matrix n n ℝ)) ⬝ᵥ (((G⁻¹ : GL n ℝ) : Matrix n n ℝ) *ᵥ w) = v ⬝ᵥ w
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

omit [Fintype T] in
/-- Helper: a column of the read that is the combination `∑ R_{c l} g_l` of columns gives the same
combination of the columns of `n R`. -/
private theorem mul_comb_mxo {n : Matrix T d ℝ} {m l : Type*} [Fintype l] {R R' : Matrix d m ℝ}
    {q : m} {c : l → m} {g : l → ℝ} (h : ∀ a, R' a q = ∑ x, R a (c x) * g x) (t : T) :
    (n * R') t q = ∑ x, (n * R) t (c x) * g x := by
  simp only [Matrix.mul_apply, h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm

/-- Helper: the block `∑_k (∑_s A_{ts} V_{sk}) W_{ka}` with the moved values and outputs. -/
private theorem weights_value_mxo {n : Type*} [Fintype n] [DecidableEq n] (G : GL n ℝ)
    (A : T → ℝ) (V : T → n → ℝ) (w : n → ℝ) :
    ∑ k, (∑ s, A s * ∑ l, V s l * (G : Matrix n n ℝ) l k)
        * (∑ l, ((G⁻¹ : GL n ℝ) : Matrix n n ℝ) k l * w l)
      = ∑ k, (∑ s, A s * V s k) * w k := by
  rw [← value_conj_mxo G (fun k => ∑ s, A s * V s k) w]
  refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm

omit [Fintype T] in
/-- Helper: the rescaling of the value of every hidden unit of a gated block does not change the
block, for every gate `σ`. -/
private theorem gated_mxo {hid : Type} [Fintype hid] (σ : ℝ → ℝ) (n : Matrix T d ℝ)
    {R R' : Matrix d (hid ⊕ hid) ℝ} {W W' : Matrix hid d ℝ} {c : hid → ℝ} (hc : ∀ j, 0 < c j)
    (h1 : ∀ a j, R' a (Sum.inl j) = R a (Sum.inl j))
    (h2 : ∀ a j, R' a (Sum.inr j) = c j * R a (Sum.inr j))
    (h3 : ∀ j a, W' j a = (c j)⁻¹ * W j a) :
    (Matrix.of fun t (i : hid) => σ ((n * R') t (Sum.inl i)) * (n * R') t (Sum.inr i)) * W'
      = (Matrix.of fun t (i : hid) => σ ((n * R) t (Sum.inl i)) * (n * R) t (Sum.inr i)) * W := by
  ext t a
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (n * R') t (Sum.inl i) = (n * R) t (Sum.inl i) := by
    simp only [Matrix.mul_apply, h1]
  have e2 : (n * R') t (Sum.inr i) = c i * (n * R) t (Sum.inr i) := by
    simp only [Matrix.mul_apply, h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [Matrix.of_apply]
  rw [e1, e2, h3]
  have := (hc i).ne'
  field_simp

/-- Helper: the map `PosBlockSpec.f` of an attention block, with the plain index types. -/
private noncomputable def attnF_mxo (sees : T → T → Prop) [DecidableRel sees] {H dh : Type}
    [Fintype dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (M : Matrix T (H × (dh ⊕ (dh ⊕ dh))) ℝ) : Matrix T (H × dh) ℝ :=
  Matrix.of fun t (p : H × dh) =>
    ∑ s, attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card dh))⁻¹
        * (∑ j, ∑ j', M t' (p.1, Sum.inl j) * K t' s' j j' * M s' (p.1, Sum.inr (Sum.inl j')))
        + b p.1 t' s') t s
      * M s (p.1, Sum.inr (Sum.inr p.2))

/-- Helper: the block of the attention specification does not change under the changes of basis
inside the heads, for reads and writes with the plain index types. -/
private theorem attention_mxo {sees : T → T → Prop} [DecidableRel sees] {H dh : Type}
    [Fintype H] [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (n : Matrix T d ℝ) {R R' : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ} {W W' : Matrix (H × dh) d ℝ}
    {Γ Γ' : H → GL dh ℝ}
    (hΓ : ∀ i t s, sees t s →
      (Γ i : Matrix dh dh ℝ) * K t s = K t s * (Γ i : Matrix dh dh ℝ))
    (hQ : ∀ (a : d) (i : H) (k : dh), R' a (i, Sum.inl k)
      = ∑ k', R a (i, Sum.inl k') * (Γ i : Matrix dh dh ℝ) k' k)
    (hK : ∀ (a : d) (i : H) (k : dh), R' a (i, Sum.inr (Sum.inl k))
      = ∑ k', R a (i, Sum.inr (Sum.inl k')) * (((Γ i)⁻¹ : GL dh ℝ) : Matrix dh dh ℝ) k k')
    (hV : ∀ (a : d) (i : H) (k : dh), R' a (i, Sum.inr (Sum.inr k))
      = ∑ k', R a (i, Sum.inr (Sum.inr k')) * (Γ' i : Matrix dh dh ℝ) k' k)
    (hO : ∀ (i : H) (k : dh) (a : d), W' (i, k) a
      = ∑ k', (((Γ' i)⁻¹ : GL dh ℝ) : Matrix dh dh ℝ) k k' * W (i, k') a) :
    attnF_mxo sees K b (n * R') * W' = attnF_mxo sees K b (n * R) * W := by
  -- the weights of every head do not change: `Γ_i` commutes with the kernel at the seen pairs
  have hA : ∀ i : H, attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card dh))⁻¹
        * (∑ j, ∑ j', (n * R') t' (i, Sum.inl j) * K t' s' j j'
          * (n * R') s' (i, Sum.inr (Sum.inl j'))) + b i t' s')
      = attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card dh))⁻¹
        * (∑ j, ∑ j', (n * R) t' (i, Sum.inl j) * K t' s' j j'
          * (n * R) s' (i, Sum.inr (Sum.inl j'))) + b i t' s') := by
    intro i
    refine attnWeights_congr_mxo fun t s hts => ?_
    have e1 := fun j => mul_comb_mxo (n := n) (fun a => hQ a i j) t
    have e2 := fun j => mul_comb_mxo (n := n) (fun a => hK a i j) s
    simp only [Matrix.of_apply, e1, e2]
    rw [score_conj_mxo (Γ i) (K t s) (hΓ i t s hts) (fun l => (n * R) t (i, Sum.inl l))
      (fun l => (n * R) s (i, Sum.inr (Sum.inl l)))]
  ext t a
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- head `i`: `(W_V Γ') (Γ'⁻¹ W_O) = W_V W_O`
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (weights_value_mxo (Γ' i)
    (fun s => attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card dh))⁻¹
        * (∑ j, ∑ j', (n * R) t' (i, Sum.inl j) * K t' s' j j'
          * (n * R) s' (i, Sum.inr (Sum.inl j'))) + b i t' s') t s)
    (fun s k => (n * R) s (i, Sum.inr (Sum.inr k))) (fun k => W (i, k) a))
  refine congrArg₂ (· * ·) ?_ (hO i k a)
  show ∑ s, attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card dh))⁻¹
        * (∑ j, ∑ j', (n * R') t' (i, Sum.inl j) * K t' s' j j'
          * (n * R') s' (i, Sum.inr (Sum.inl j'))) + b i t' s') t s
      * (n * R') s (i, Sum.inr (Sum.inr k)) = _
  rw [hA i]
  exact Finset.sum_congr rfl fun s _ =>
    congrArg (_ * ·) (mul_comb_mxo (n := n) (fun a => hV a i k) s)

end Block

section Family

variable [Fintype d]

/-! ### Helpers: the families `exp` -/

/-- Helper: the entry `(a, b)` of `z ↦ exp (π z)`, for a linear map `π` into the square matrices,
with derivative `v ↦ (π v)_{a b}` at `0`. -/
private theorem hasStrictFDerivAt_exp_entry_mxo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : Type*} [Fintype n] [DecidableEq n] (π : E →L[ℝ] Matrix n n ℝ)
    (a b : n) :
    ∃ D : E →L[ℝ] ℝ, HasStrictFDerivAt (fun z => NormedSpace.exp (π z) a b) D 0 ∧
      ∀ v, D v = π v a b := by
  -- `z ↦ exp (π z)` has derivative `π` at `0`, then entry by entry
  have hg : HasStrictFDerivAt (fun Y : Matrix n n ℝ => NormedSpace.exp Y)
      (ContinuousLinearMap.id ℝ (Matrix n n ℝ)) (π 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_matrix_exp_zero
  have hc := hg.comp (0 : E) π.hasStrictFDerivAt
  have he := hasStrictFDerivAt_pi'.1 (hasStrictFDerivAt_pi'.1 hc a) b
  exact ⟨_, he, fun v => rfl⟩

/-- Helper: `z ↦ ∑_{k'} c_{k'} (exp (π z))_{r k', s k'}`, with derivative
`v ↦ ∑_{k'} c_{k'} (π v)_{r k', s k'}` at `0`. -/
private theorem hasStrictFDerivAt_sum_mul_exp_mxo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : Type*} [Fintype n] [DecidableEq n] (π : E →L[ℝ] Matrix n n ℝ)
    (c : n → ℝ) (r s : n → n) :
    ∃ D : E →L[ℝ] ℝ,
      HasStrictFDerivAt (fun z => ∑ k', c k' * NormedSpace.exp (π z) (r k') (s k')) D 0 ∧
      ∀ v, D v = ∑ k', c k' * π v (r k') (s k') := by
  choose D hD hDv using fun k' => hasStrictFDerivAt_exp_entry_mxo π (r k') (s k')
  refine ⟨∑ k', c k' • D k',
    HasStrictFDerivAt.fun_sum fun k' _ => (hD k').const_mul (c k'), fun v => ?_⟩
  rw [sum_apply]
  exact Finset.sum_congr rfl fun k' _ => by rw [← hDv k' v]; rfl

/-- Helper: `z ↦ ∑_{k'} (exp (π z))_{r k', s k'} c_{k'}`, with derivative
`v ↦ ∑_{k'} (π v)_{r k', s k'} c_{k'}` at `0`. -/
private theorem hasStrictFDerivAt_sum_exp_mul_mxo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : Type*} [Fintype n] [DecidableEq n] (π : E →L[ℝ] Matrix n n ℝ)
    (c : n → ℝ) (r s : n → n) :
    ∃ D : E →L[ℝ] ℝ,
      HasStrictFDerivAt (fun z => ∑ k', NormedSpace.exp (π z) (r k') (s k') * c k') D 0 ∧
      ∀ v, D v = ∑ k', π v (r k') (s k') * c k' := by
  choose D hD hDv using fun k' => hasStrictFDerivAt_exp_entry_mxo π (r k') (s k')
  refine ⟨∑ k', c k' • D k',
    HasStrictFDerivAt.fun_sum fun k' _ => (hD k').mul_const (c k'), fun v => ?_⟩
  rw [sum_apply]
  exact Finset.sum_congr rfl fun k' _ => by rw [← hDv k' v, mul_comm]; rfl

/-- Helper: `z ↦ e^{π z} c` for a linear form `π`, with derivative `v ↦ π v c` at `0`. -/
private theorem hasStrictFDerivAt_exp_mul_mxo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (π : E →L[ℝ] ℝ) (c : ℝ) :
    ∃ D : E →L[ℝ] ℝ, HasStrictFDerivAt (fun z => Real.exp (π z) * c) D 0 ∧
      ∀ v, D v = π v * c := by
  have he := (Real.hasStrictDerivAt_exp (π 0)).comp_hasStrictFDerivAt (0 : E) π.hasStrictFDerivAt
  have hc := he.mul_const c
  refine ⟨_, hc, fun v => ?_⟩
  show c * (Real.exp (π 0) * π v) = π v * c
  rw [map_zero, Real.exp_zero]
  ring

/-- Helper: `z ↦ (e^{π z})⁻¹ c` for a linear form `π`, with derivative `v ↦ -π v c` at `0`. -/
private theorem hasStrictFDerivAt_exp_inv_mul_mxo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (π : E →L[ℝ] ℝ) (c : ℝ) :
    ∃ D : E →L[ℝ] ℝ, HasStrictFDerivAt (fun z => (Real.exp (π z))⁻¹ * c) D 0 ∧
      ∀ v, D v = -π v * c := by
  have he := (Real.hasStrictDerivAt_exp (π 0)).comp_hasStrictFDerivAt (0 : E) π.hasStrictFDerivAt
  have hi := (hasStrictDerivAt_inv (Real.exp_pos (π 0)).ne').comp_hasStrictFDerivAt (0 : E) he
  have hc := hi.mul_const c
  refine ⟨_, hc, fun v => ?_⟩
  show c * (-(Real.exp (π 0) ^ 2)⁻¹ * (Real.exp (π 0) * π v)) = -π v * c
  rw [map_zero, Real.exp_zero]
  ring

/-- Helper: `exp (π z)` is close to `1` for `z` close to `0`, for a linear map `π` into the square
matrices. -/
private theorem eventually_exp_near_mxo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n] (π : E →L[ℝ] Matrix n n ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ z in 𝓝 (0 : E), ‖(expGL (π z) : Matrix n n ℝ) - 1‖ < ρ := by
  have hg : HasStrictFDerivAt (fun Y : Matrix n n ℝ => NormedSpace.exp Y)
      (ContinuousLinearMap.id ℝ (Matrix n n ℝ)) (π 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_matrix_exp_zero
  have hc : ContinuousAt (fun z => NormedSpace.exp (π z)) (0 : E) :=
    (hg.comp (0 : E) π.hasStrictFDerivAt).continuousAt
  have ht : Tendsto (fun z => NormedSpace.exp (π z)) (𝓝 (0 : E)) (𝓝 (1 : Matrix n n ℝ)) := by
    have h := hc.tendsto
    rwa [map_zero, NormedSpace.exp_zero] at h
  exact (tendsto_iff_norm_sub_tendsto_zero.1 ht).eventually (gt_mem_nhds hρ)

/-- Helper: a matrix `M` of rank equal to its number of columns cancels on the left,
`M X = M Y → X = Y` (its kernel is `0` by rank–nullity). -/
private theorem mul_left_cancel_mxo {m n k : Type*} [Fintype n] (M : Matrix m n ℝ)
    (hM : M.rank = Fintype.card n) {X Y : Matrix n k ℝ} (h : M * X = M * Y) : X = Y := by
  -- `v ↦ M v` is injective: `rank M + dim ker M = card n`
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at this
    rw [Matrix.rank] at hM
    omega
  -- compare `X` and `Y` column by column
  ext i j
  have hcol : M.mulVecLin (fun l => X l j) = M.mulVecLin (fun l => Y l j) := by
    funext p
    have := congrFun (congrFun h p) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  exact congrFun (hinj hcol) i

/-! ### Helpers: the families of an attention block and of a gated block -/

/-- Helper: the read of an attention block after the changes of basis `exp X_i` between queries and
keys and `exp Y_i` between values and outputs. -/
private noncomputable def readExp_mxo {H dh : Type} [Fintype dh] [DecidableEq dh]
    {Rm : Matrix dh dh ℝ} (R : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ)
    (p : (H → commutant Rm) × (H → Matrix dh dh ℝ)) : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ :=
  Matrix.of fun a q => match q with
    | (i, Sum.inl k) => ∑ k', R a (i, Sum.inl k')
        * NormedSpace.exp (p.1 i : Matrix dh dh ℝ) k' k
    | (i, Sum.inr (Sum.inl k)) => ∑ k', R a (i, Sum.inr (Sum.inl k'))
        * NormedSpace.exp (-(p.1 i : Matrix dh dh ℝ)) k k'
    | (i, Sum.inr (Sum.inr k)) => ∑ k', R a (i, Sum.inr (Sum.inr k'))
        * NormedSpace.exp (p.2 i) k' k

/-- Helper: the write of an attention block after the same changes of basis. -/
private noncomputable def writeExp_mxo {H dh : Type} [Fintype dh] [DecidableEq dh]
    {Rm : Matrix dh dh ℝ} (W : Matrix (H × dh) d ℝ)
    (p : (H → commutant Rm) × (H → Matrix dh dh ℝ)) : Matrix (H × dh) d ℝ :=
  Matrix.of fun q a => ∑ k', NormedSpace.exp (-p.2 q.1) q.2 k' * W (q.1, k') a

/-- Helper: the projection `(X, Y) ↦ X_i`. -/
private noncomputable def projX_mxo {H dh : Type} [Fintype H] [Fintype dh] (Rm : Matrix dh dh ℝ)
    (i : H) : (H → commutant Rm) × (H → Matrix dh dh ℝ) →L[ℝ] Matrix dh dh ℝ :=
  (commutant Rm).subtypeL.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : H => commutant Rm) i).comp
      (ContinuousLinearMap.fst ℝ (H → commutant Rm) (H → Matrix dh dh ℝ)))

/-- Helper: the projection `(X, Y) ↦ Y_i`. -/
private noncomputable def projY_mxo {H dh : Type} [Fintype H] [Fintype dh] (Rm : Matrix dh dh ℝ)
    (i : H) : (H → commutant Rm) × (H → Matrix dh dh ℝ) →L[ℝ] Matrix dh dh ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : H => Matrix dh dh ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (H → commutant Rm) (H → Matrix dh dh ℝ))

omit [Fintype d] in
/-- Helper: the read `readExp_mxo` is strictly differentiable at `0`, and its derivative has the
queries `W_Q X_i` and the values `W_V Y_i`. -/
private theorem hasStrictFDerivAt_readExp_mxo {H dh : Type} [Fintype H] [Fintype dh]
    [DecidableEq dh] (Rm : Matrix dh dh ℝ) (R : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) :
    ∃ D : (H → commutant Rm) × (H → Matrix dh dh ℝ) →L[ℝ] Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ,
      HasStrictFDerivAt (readExp_mxo R) D 0 ∧ ∀ v,
        (∀ a i k, D v a (i, Sum.inl k)
          = ∑ k', R a (i, Sum.inl k') * (v.1 i : Matrix dh dh ℝ) k' k) ∧
        ∀ a i k, D v a (i, Sum.inr (Sum.inr k))
          = ∑ k', R a (i, Sum.inr (Sum.inr k')) * v.2 i k' k := by
  choose D1 h1 h1v using fun (a : d) (i : H) (k : dh) =>
    hasStrictFDerivAt_sum_mul_exp_mxo (projX_mxo Rm i) (fun k' => R a (i, Sum.inl k')) id
      (fun _ => k)
  choose D2 h2 h2v using fun (a : d) (i : H) (k : dh) =>
    hasStrictFDerivAt_sum_mul_exp_mxo (-projX_mxo Rm i) (fun k' => R a (i, Sum.inr (Sum.inl k')))
      (fun _ => k) id
  choose D3 h3 h3v using fun (a : d) (i : H) (k : dh) =>
    hasStrictFDerivAt_sum_mul_exp_mxo (projY_mxo Rm i) (fun k' => R a (i, Sum.inr (Sum.inr k')))
      id (fun _ => k)
  refine ⟨ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun q =>
    Sum.elim (D1 a q.1) (Sum.elim (D2 a q.1) (D3 a q.1)) q.2, ?_, fun v => ⟨?_, ?_⟩⟩
  · refine hasStrictFDerivAt_pi.2 fun a => hasStrictFDerivAt_pi.2 fun q => ?_
    obtain ⟨i, k | k | k⟩ := q
    · exact h1 a i k
    · exact h2 a i k
    · exact h3 a i k
  · exact fun a i k => h1v a i k v
  · exact fun a i k => h3v a i k v

/-- Helper: the write `writeExp_mxo` is strictly differentiable at `0`. -/
private theorem hasStrictFDerivAt_writeExp_mxo {H dh : Type} [Fintype H] [Fintype dh]
    [DecidableEq dh] (Rm : Matrix dh dh ℝ) (W : Matrix (H × dh) d ℝ) :
    ∃ D : (H → commutant Rm) × (H → Matrix dh dh ℝ) →L[ℝ] Matrix (H × dh) d ℝ,
      HasStrictFDerivAt (writeExp_mxo W) D 0 := by
  choose D h _ using fun (q : H × dh) (a : d) =>
    hasStrictFDerivAt_sum_exp_mul_mxo (-projY_mxo Rm q.1) (fun k' => W (q.1, k') a)
      (fun _ => q.2) id
  exact ⟨ContinuousLinearMap.pi fun q => ContinuousLinearMap.pi fun a => D q a,
    hasStrictFDerivAt_pi.2 fun q => hasStrictFDerivAt_pi.2 fun a => h q a⟩

/-- Helper: the read of a gated block after the rescaling `e^{y_j}` of the values. -/
private noncomputable def readGate_mxo {hid : Type} (R : Matrix d (hid ⊕ hid) ℝ) (y : hid → ℝ) :
    Matrix d (hid ⊕ hid) ℝ :=
  Matrix.of fun a q => match q with
    | Sum.inl j => R a (Sum.inl j)
    | Sum.inr j => Real.exp (y j) * R a (Sum.inr j)

/-- Helper: the write of a gated block after the same rescaling. -/
private noncomputable def writeGate_mxo {hid : Type} (W : Matrix hid d ℝ) (y : hid → ℝ) :
    Matrix hid d ℝ :=
  Matrix.of fun j a => (Real.exp (y j))⁻¹ * W j a

/-- Helper: the family of the rescalings `e^{y_j}` of the values of a gated block without zero
value columns: it passes through `(R, W)`, is strictly differentiable at `0`, and moves the read in
independent directions. -/
private theorem gate_family_mxo {hid : Type} [Fintype hid] (R : Matrix d (hid ⊕ hid) ℝ)
    (W : Matrix hid d ℝ) (hR : ∀ i : hid, (fun k => R k (Sum.inr i)) ≠ 0) :
    (readGate_mxo R 0, writeGate_mxo W 0) = (R, W) ∧
    ∃ D : (hid → ℝ) →L[ℝ] Matrix d (hid ⊕ hid) ℝ × Matrix hid d ℝ,
      HasStrictFDerivAt (fun y => (readGate_mxo R y, writeGate_mxo W y)) D 0 ∧
      ∀ y, (D y).1 = 0 → y = 0 := by
  constructor
  · refine Prod.ext ?_ ?_
    · ext a (j | j)
      · rfl
      · show Real.exp 0 * R a (Sum.inr j) = _
        rw [Real.exp_zero, one_mul]
    · ext j a
      show (Real.exp 0)⁻¹ * W j a = _
      rw [Real.exp_zero, inv_one, one_mul]
  · choose D1 h1 h1v using fun (a : d) (j : hid) => hasStrictFDerivAt_exp_mul_mxo
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : hid => ℝ) j) (R a (Sum.inr j))
    choose D2 h2 _ using fun (j : hid) (a : d) => hasStrictFDerivAt_exp_inv_mul_mxo
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : hid => ℝ) j) (W j a)
    refine ⟨(ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun q =>
      Sum.elim (fun _ => 0) (D1 a) q).prod
      (ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun a => D2 j a),
      HasStrictFDerivAt.prodMk ?_ ?_, fun y hy => funext fun j => ?_⟩
    · refine hasStrictFDerivAt_pi.2 fun a => hasStrictFDerivAt_pi.2 fun q => ?_
      obtain j | j := q
      · exact hasStrictFDerivAt_const _ _
      · exact h1 a j
    · exact hasStrictFDerivAt_pi.2 fun j => hasStrictFDerivAt_pi.2 fun a => h2 j a
    · -- the value column of unit `j` moves by `y_j` times itself
      obtain ⟨a, ha⟩ := Function.ne_iff.1 (hR j)
      have h : D1 a j y = 0 := congrFun (congrFun hy a) (Sum.inr j)
      rw [h1v] at h
      exact (mul_eq_zero.1 h).resolve_right ha

omit [Fintype d] in
/-- Helper: `|e^{y_j} - 1| < ρ` for all `j`, for `y` close to `0`. -/
private theorem eventually_gate_near_mxo {hid : Type} [Fintype hid] {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ y in 𝓝 (0 : hid → ℝ), ∀ j, |Real.exp (y j) - 1| < ρ := by
  refine eventually_all.2 fun j => ?_
  have hc : Continuous fun y : hid → ℝ => |Real.exp (y j) - 1| := by fun_prop
  exact (hc.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hρ)

end Family

/-! ### Helpers: generic parameters -/

section Generic

variable [Fintype d] {dIn dOut : Type*} {L : ℕ} [Fintype dIn] [Fintype dOut]

/-- Helper: the read has the ranks that make the symmetries of the block independent (Lemma B.1):
the query and the value matrix of every head have rank `d_h`, no value column of a gated block
vanishes. -/
private def GoodRead_mxo {T : Type u} {d : Type*} : (s : PosBlockSpec T) → Matrix d s.r ℝ → Prop
  | @PosBlockSpec.attention _ _ _ H dh _ _ _ _ _ _, R =>
      (∀ i : H, (R.submatrix id fun k : dh => ((i, Sum.inl k) : H × (dh ⊕ (dh ⊕ dh)))).rank
        = Fintype.card dh) ∧
      ∀ i : H, (R.submatrix id
        fun k : dh => ((i, Sum.inr (Sum.inr k)) : H × (dh ⊕ (dh ⊕ dh)))).rank = Fintype.card dh
  | @PosBlockSpec.tanh _ _ _, _ => True
  | @PosBlockSpec.gelu _ _ _, _ => True
  | @PosBlockSpec.swiglu _ hid _, R => ∀ i : hid, (fun k => R k (Sum.inr i : hid ⊕ hid)) ≠ 0
  | @PosBlockSpec.geglu _ hid _, R => ∀ i : hid, (fun k => R k (Sum.inr i : hid ⊕ hid)) ≠ 0

/-- Helper (the private `ae_rank_read_cols_ubt` of `Dimension/UpperBoundTransformer.lean`): at
generic parameters, `n ≤ d` distinct columns `c` of the read of block `ℓ` have rank `n`. -/
private theorem ae_rank_read_cols_mxo {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) {n : Type*} [Fintype n] {c : n → A.r ℓ}
    (hc : Function.Injective c) (hn : Fintype.card n ≤ Fintype.card d) :
    ∀ᵐ θ ∂μ, ((θ.read ℓ).submatrix id c).rank = Fintype.card n := by
  classical
  -- `n` rows `ρ`, and the square submatrix of the read on the rows `ρ` and the columns `c`
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hn
  obtain ⟨M, hM⟩ : ∃ M : Matrix d (A.r ℓ) ℝ, M.submatrix ρ c = 1 := by
    refine ⟨Matrix.of fun a b => if ∃ x, ρ x = a ∧ c x = b then 1 else 0, ?_⟩
    ext x y
    simp [Matrix.one_apply, hc.eq_iff]
  let Φ : Params A dIn dOut →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun θ => ((θ.read ℓ).submatrix id c).submatrix ρ id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- its determinant is analytic, and `1` at the parameter whose read `ℓ` is `M`
  have han : AnalyticOnNhd ℝ (fun θ => (Φ θ).det) Set.univ := by
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ =>
        analyticOnNhd_linear ((Matrix.entryLinearMap ℝ ℝ (σ i) i).comp Φ))
  have hne : ∃ θ, (Φ θ).det ≠ 0 := by
    refine ⟨⟨0, Pi.single ℓ M, 0, 0⟩, ?_⟩
    show ((Pi.single (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ M ℓ).submatrix ρ c).det ≠ 0
    rw [Pi.single_eq_same, hM, Matrix.det_one]
    exact one_ne_zero
  filter_upwards [ae_ne_zero_of_analytic μ han hne] with θ hθ
  -- an invertible `n × n` submatrix gives rank `≥ n`, and the rank is at most the width `n`
  have h1 : (((θ.read ℓ).submatrix id c).submatrix ρ id).rank = Fintype.card n :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hθ))
  have h2 : (((θ.read ℓ).submatrix id c).submatrix ρ id).rank
      ≤ ((θ.read ℓ).submatrix id c).rank :=
    Matrix.rank_submatrix_le _ ρ id
  have h3 := Matrix.rank_le_card_width ((θ.read ℓ).submatrix id c)
  omega

/-- Helper: at generic parameters no column of the read of block `ℓ` vanishes. -/
private theorem ae_col_ne_zero_mxo [Nonempty d] {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) (c : A.r ℓ) : ∀ᵐ θ ∂μ, (fun k => θ.read ℓ k c) ≠ 0 := by
  filter_upwards [ae_rank_read_cols_mxo μ ℓ (n := Unit) (c := fun _ => c)
    (Function.injective_of_subsingleton _) (Fintype.card_pos (α := d))] with θ hθ h0
  have h : (θ.read ℓ).submatrix id (fun _ : Unit => c) = 0 := by
    ext k _
    exact congrFun h0 k
  rw [h, Matrix.rank_zero, Fintype.card_unit] at hθ
  exact zero_ne_one hθ

/-- Helper: at generic parameters the read of a wide block has the ranks of Lemma B.1. -/
private theorem ae_goodRead_mxo [Nonempty d] {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) (s : PosBlockSpec T) (er : s.r ≃ A.r ℓ) (hs : s.Wide d) :
    ∀ᵐ θ ∂μ, GoodRead_mxo s ((θ.read ℓ).submatrix id er) := by
  cases s with
  | attention sees H dh K b R =>
    have h1 : ∀ᵐ θ ∂μ, ∀ i : H, ((θ.read ℓ).submatrix id
        fun k : dh => er ((i, Sum.inl k) : H × (dh ⊕ (dh ⊕ dh)))).rank = Fintype.card dh :=
      ae_all_iff.2 fun i => ae_rank_read_cols_mxo μ ℓ
        (er.injective.comp fun _ _ h => Sum.inl_injective (Prod.mk.inj h).2) hs.1
    have h2 : ∀ᵐ θ ∂μ, ∀ i : H, ((θ.read ℓ).submatrix id
        fun k : dh => er ((i, Sum.inr (Sum.inr k)) : H × (dh ⊕ (dh ⊕ dh)))).rank
          = Fintype.card dh :=
      ae_all_iff.2 fun i => ae_rank_read_cols_mxo μ ℓ
        (er.injective.comp fun _ _ h =>
          Sum.inr_injective (Sum.inr_injective (Prod.mk.inj h).2)) hs.1
    filter_upwards [h1, h2] with θ h1 h2
    exact ⟨h1, h2⟩
  | tanh hid => exact Filter.Eventually.of_forall fun _ => trivial
  | gelu hid => exact Filter.Eventually.of_forall fun _ => trivial
  | swiglu hid =>
    have h : ∀ᵐ θ ∂μ, ∀ i : hid, (fun k => θ.read ℓ k (er (Sum.inr i : hid ⊕ hid))) ≠ 0 :=
      ae_all_iff.2 fun i => ae_col_ne_zero_mxo μ ℓ _
    exact h
  | geglu hid =>
    have h : ∀ᵐ θ ∂μ, ∀ i : hid, (fun k => θ.read ℓ k (er (Sum.inr i : hid ⊕ hid))) ≠ 0 :=
      ae_all_iff.2 fun i => ae_col_ne_zero_mxo μ ℓ _
    exact h

end Generic

variable [Fintype T] [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
/-- **The maps inside the block do not change it:** `f(n R') W' = f(n R) W` for all inputs `n` of
the block. -/
theorem PosBlockSpec.InsideNear.f_mul_write {s : PosBlockSpec T} (hc : s.Commutes) {ρ : ℝ}
    {R R' : Matrix d s.r ℝ} {W W' : Matrix s.w d ℝ} (h : s.InsideNear ρ R W R' W')
    (n : Matrix T d ℝ) : s.f (n * R') * W' = s.f (n * R) * W := by
  cases s with
  | attention sees H dh K b Rm =>
    obtain ⟨Γ, Γ', hΓ, -, -, hQ, hK, hV, hO⟩ := h
    exact attention_mxo K b n (fun i => hc _ (hΓ i)) hQ hK hV hO
  | tanh hid => rw [h.1, h.2]
  | gelu hid => rw [h.1, h.2]
  | swiglu hid =>
    obtain ⟨c, hc, -, h1, h2, h3⟩ := h
    exact gated_mxo silu n hc h1 h2 h3
  | geglu hid =>
    obtain ⟨c, hc, -, h1, h2, h3⟩ := h
    exact gated_mxo Skips.gelu n hc h1 h2 h3

/-- **A smooth family of these maps through `(R, W)`:** `φ(y)`, `y ∈ ℝ^{sym}`, is the image of `(R,
W)` under a map inside the block that is close to the identity for small `y`, `φ` is strictly
differentiable at `0`, and the read moves in independent directions there. -/
structure PosBlockSpec.Orbit (s : PosBlockSpec T) (R : Matrix d s.r ℝ) (W : Matrix s.w d ℝ) where
  φ : (Fin s.sym → ℝ) → Matrix d s.r ℝ × Matrix s.w d ℝ
  φ' : (Fin s.sym → ℝ) →L[ℝ] Matrix d s.r ℝ × Matrix s.w d ℝ
  zero : φ 0 = (R, W)
  deriv : HasStrictFDerivAt φ φ' 0
  injective : ∀ y, (φ' y).1 = 0 → y = 0
  near : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ y in 𝓝 (0 : Fin s.sym → ℝ), s.InsideNear ρ R W (φ y).1 (φ y).2

/-! ### Helpers: the family of one block -/

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: a family on a space `E` of dimension `sym` gives one on `ℝ^{sym}`, along a linear
equivalence. -/
private theorem nonempty_orbit_of_mxo {s : PosBlockSpec T} {R : Matrix d s.r ℝ}
    {W : Matrix s.w d ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = s.sym)
    (φ : E → Matrix d s.r ℝ × Matrix s.w d ℝ) (φ' : E →L[ℝ] Matrix d s.r ℝ × Matrix s.w d ℝ)
    (h0 : φ 0 = (R, W)) (hφ : HasStrictFDerivAt φ φ' 0) (hinj : ∀ y, (φ' y).1 = 0 → y = 0)
    (hn : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ y in 𝓝 (0 : E), s.InsideNear ρ R W (φ y).1 (φ y).2) :
    Nonempty (s.Orbit R W) := by
  let e : (Fin s.sym → ℝ) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun, hE])
  have he : e 0 = 0 := map_zero e
  have hφ1 : HasStrictFDerivAt φ φ' (e 0) := by rwa [he]
  exact ⟨{
    φ := fun y => φ (e y)
    φ' := φ'.comp (e : (Fin s.sym → ℝ) →L[ℝ] E)
    zero := by rw [he, h0]
    deriv := hφ1.comp (0 : Fin s.sym → ℝ) e.hasStrictFDerivAt
    injective := fun y hy => e.map_eq_zero_iff.1 (hinj (e y) hy)
    near := fun ρ hρ => (e.continuous.tendsto' 0 0 he).eventually (hn ρ hρ) }⟩

omit [Fintype T] [DecidableEq d] in
/-- Helper: an attention block whose query and value matrices have rank `d_h` has a family of
symmetries of dimension `H (r_R + d_h²)`. -/
private theorem nonempty_orbit_attention_mxo (sees : T → T → Prop) [DecidableRel sees]
    {H dh : Type} [Fintype H] [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ)
    (b : H → T → T → ℝ) (Rm : Matrix dh dh ℝ) (R : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ)
    (W : Matrix (H × dh) d ℝ)
    (hQ : ∀ i : H, (R.submatrix id fun k : dh => (i, Sum.inl k)).rank = Fintype.card dh)
    (hV : ∀ i : H, (R.submatrix id fun k : dh => (i, Sum.inr (Sum.inr k))).rank
      = Fintype.card dh) :
    Nonempty ((PosBlockSpec.attention sees H dh K b Rm).Orbit R W) := by
  obtain ⟨D, hD, hDv⟩ := hasStrictFDerivAt_readExp_mxo Rm R
  obtain ⟨D', hD'⟩ := hasStrictFDerivAt_writeExp_mxo Rm W
  refine nonempty_orbit_of_mxo (s := PosBlockSpec.attention sees H dh K b Rm)
    (E := (H → commutant Rm) × (H → Matrix dh dh ℝ)) ?_
    (fun p => (readExp_mxo R p, writeExp_mxo W p)) (D.prod D') ?_ (hD.prodMk hD') ?_ ?_
  · -- the dimension
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_matrix, Module.finrank_self, mul_one, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    show _ = Fintype.card H * (Module.finrank ℝ (commutant Rm) + Fintype.card dh ^ 2)
    ring
  · -- `exp 0 = 1`
    refine Prod.ext ?_ ?_
    · ext a ⟨i, k | k | k⟩
      · show ∑ k', R a (i, Sum.inl k') * NormedSpace.exp (0 : Matrix dh dh ℝ) k' k = _
        simp [Matrix.one_apply]
      · show ∑ k', R a (i, Sum.inr (Sum.inl k')) * NormedSpace.exp (-(0 : Matrix dh dh ℝ)) k k' = _
        simp [Matrix.one_apply]
      · show ∑ k', R a (i, Sum.inr (Sum.inr k')) * NormedSpace.exp (0 : Matrix dh dh ℝ) k' k = _
        simp [Matrix.one_apply]
    · ext ⟨i, k⟩ a
      show ∑ k', NormedSpace.exp (-(0 : Matrix dh dh ℝ)) k k' * W (i, k') a = _
      simp [Matrix.one_apply]
  · -- `W_Q X_i = 0` and `W_V Y_i = 0` give `X_i = 0` and `Y_i = 0`
    intro v hv
    have hv' : D v = 0 := hv
    obtain ⟨h1, h2⟩ := hDv v
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun i => ?_)
    · refine mul_left_cancel_mxo (X := (v.1 i : Matrix dh dh ℝ)) (Y := 0) _ (hQ i) ?_
      rw [Matrix.mul_zero]
      ext a k
      exact (h1 a i k).symm.trans (congrFun (congrFun hv' a) _)
    · refine mul_left_cancel_mxo (X := v.2 i) (Y := 0) _ (hV i) ?_
      rw [Matrix.mul_zero]
      ext a k
      exact (h2 a i k).symm.trans (congrFun (congrFun hv' a) _)
  · -- the matrices `exp X_i`, `exp Y_i` are close to `1`, and `exp X_i` commutes with `R`
    intro ρ hρ
    have h1 := eventually_all.2 fun i : H => eventually_exp_near_mxo (projX_mxo Rm i) hρ
    have h2 := eventually_all.2 fun i : H => eventually_exp_near_mxo (projY_mxo Rm i) hρ
    filter_upwards [h1, h2] with p h1 h2
    refine ⟨fun i => expGL (p.1 i : Matrix dh dh ℝ), fun i => expGL (p.2 i), fun i => ?_, h1, h2,
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    exact ((show Commute (p.1 i : Matrix dh dh ℝ) Rm from (p.1 i).2).exp_left).eq

omit [Fintype T] [DecidableEq d] in
/-- Helper: a block whose read has the ranks of `GoodRead_mxo` has a family of symmetries. -/
private theorem nonempty_orbit_mxo (s : PosBlockSpec T) (R : Matrix d s.r ℝ) (W : Matrix s.w d ℝ)
    (h : GoodRead_mxo s R) : Nonempty (s.Orbit R W) := by
  cases s with
  | attention sees H dh K b Rm => exact nonempty_orbit_attention_mxo sees K b Rm R W h.1 h.2
  | tanh hid =>
    -- the constant family
    exact ⟨{
      φ := fun _ => (R, W)
      φ' := 0
      zero := rfl
      deriv := hasStrictFDerivAt_const _ _
      injective := fun y _ => funext fun j => Fin.elim0 (j : Fin 0)
      near := fun _ _ => Eventually.of_forall fun _ => ⟨rfl, rfl⟩ }⟩
  | gelu hid =>
    exact ⟨{
      φ := fun _ => (R, W)
      φ' := 0
      zero := rfl
      deriv := hasStrictFDerivAt_const _ _
      injective := fun y _ => funext fun j => Fin.elim0 (j : Fin 0)
      near := fun _ _ => Eventually.of_forall fun _ => ⟨rfl, rfl⟩ }⟩
  | swiglu hid =>
    obtain ⟨h0, D, hD, hinj⟩ := gate_family_mxo (hid := hid) R W h
    refine nonempty_orbit_of_mxo (s := PosBlockSpec.swiglu hid) (E := hid → ℝ)
      (Module.finrank_fintype_fun_eq_card ℝ) _ D h0 hD hinj fun ρ hρ => ?_
    filter_upwards [eventually_gate_near_mxo hρ] with y hy
    exact ⟨fun j => Real.exp (y j), fun j => Real.exp_pos _, hy, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩
  | geglu hid =>
    obtain ⟨h0, D, hD, hinj⟩ := gate_family_mxo (hid := hid) R W h
    refine nonempty_orbit_of_mxo (s := PosBlockSpec.geglu hid) (E := hid → ℝ)
      (Module.finrank_fintype_fun_eq_card ℝ) _ D h0 hD hinj fun ρ hρ => ?_
    filter_upwards [eventually_gate_near_mxo hρ] with y hy
    exact ⟨fun j => Real.exp (y j), fun j => Real.exp_pos _, hy, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩

variable {dIn dOut : Type*} {L : ℕ} [Fintype dIn] [Fintype dOut] {κ : Fin L → PosBlockSpec T}

omit [DecidableEq d] in
/-- **At almost all weights every block has such a family,** of the dimension `sym` of the
symmetries inside the block: this needs query and value matrices of rank `d_h` and value columns
that are not zero. -/
theorem ae_nonempty_orbit {χ : Matrix T d ℝ → Matrix T d ℝ} (hd : 1 ≤ Fintype.card d)
    (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (Params (Arch.ofPosBlocks (d := d) χ κ) dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ ℓ, Nonempty ((κ ℓ).Orbit (θ.read ℓ) (θ.write ℓ)) := by
  have : Nonempty d := Fintype.card_pos_iff.1 hd
  have h : ∀ᵐ θ ∂μ, ∀ ℓ, GoodRead_mxo (κ ℓ) (θ.read ℓ) :=
    ae_all_iff.2 fun ℓ => ae_goodRead_mxo μ ℓ (κ ℓ) (Equiv.refl _) (hκ ℓ)
  filter_upwards [h] with θ hθ ℓ
  exact nonempty_orbit_mxo (κ ℓ) _ _ (hθ ℓ)

end Skips
