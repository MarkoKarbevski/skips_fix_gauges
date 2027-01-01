import GraphNets.General.Graphs
import GraphNets.General.Blocks
import GraphNets.General.Fold
import GraphNets.General.Volume

/-!
# Theorem 1 for EGNN

Paper, Appendix A: "The data have `E` elements. The features `c_v` of an atom are its element, as a
row with a single `1`, times the powers `0, …, p - 1` of its charge. These are `E p` numbers. The
network computes `h_v = c_v M + μ`, then `T` layers with the activation `s = SiLU`,
`m_vw = s(s([h_v, h_w, r²_vw] A_t + a_t) A'_t + a'_t)`, `g_v = ∑_{w ≠ v} m_vw σ(m_vw e_t + ε_t)`,
`h_v ← h_v + s([h_v, g_v] B_t + b_t) B'_t + b'_t`, and at last
`s(∑_v (s(h_v D + δ) D' + δ') R + ϱ) R' + ϱ'`."

There are `m + 2` layers.

* `egnn`: this network.
* `ae_funDim_egnn`: for almost all weights at least `2 d² + 3 (d - E + 1) d + (T + 2 + E p - E) d`
  parameters are redundant, which is `5 d² + (T + 5 + (p - 4) E) d`.
* `egnn_qm9`: the numbers for QM9, `82,816` of `745,224`.
-/

-- the spaces of the parameters are products of many parts
set_option synthInstance.maxSize 2000

namespace GraphNets

open Matrix MeasureTheory

variable {ε d : Type} {p m : ℕ} [Fintype ε] [Fintype d]

/-- **A molecule:** the elements of its atoms, and a number for every pair of atoms, the square of
their distance. -/
structure PairMolecule (ε : Type) where
  n : ℕ
  element : Fin n → ε
  sq : Fin n → Fin n → ℝ

/-- The activation SiLU. -/
noncomputable def silu (z : ℝ) : ℝ := z * Real.sigmoid z

/-- The map `x ↦ s(x A + a)`. -/
noncomputable def siluMap {a b : Type} [Fintype a] (A : a → b → ℝ) (c : b → ℝ) (x : a → ℝ) :
    b → ℝ := fun i => silu ((x ᵥ* of A + c) i)

/-- The parameters `((A, a, A', a'), (e, ε), (B, b, B', b'))` of a layer. The input of `A` is
`[h_v, h_w, r²]`, and the input of `B` is `[h_v, g_v]`. -/
abbrev EgnnLayer (d : Type) : Type :=
  ((d ⊕ d ⊕ Unit → d → ℝ) × (d → ℝ) × (d → d → ℝ) × (d → ℝ)) × ((d → ℝ) × ℝ) ×
    ((d ⊕ d → d → ℝ) × (d → ℝ) × (d → d → ℝ) × (d → ℝ))

/-- The parameters of EGNN: `(M, μ)`, the layers, and the readout. -/
abbrev EgnnParams (ε d : Type) (p m : ℕ) : Type :=
  ((ε × Fin p → d → ℝ) × (d → ℝ)) × (Fin (m + 2) → EgnnLayer d) ×
    ((d → d → ℝ) × (d → ℝ) × (d → d → ℝ) × (d → ℝ)) ×
    ((d → d → ℝ) × (d → ℝ) × (d → ℝ) × ℝ)

/-- **A layer of EGNN.** -/
noncomputable def egnnLayer (θ : EgnnLayer d) (G : PairMolecule ε) (h : Fin G.n → d → ℝ) :
    Fin G.n → d → ℝ :=
  let ((A, a, A', a'), (e, e₀), (B, b, B', b')) := θ
  let msg : Fin G.n → Fin G.n → d → ℝ := fun v w =>
    siluMap A' a' (siluMap A a (Sum.elim (h v) (Sum.elim (h w) fun _ => G.sq v w)))
  let g : Fin G.n → d → ℝ := fun v =>
    ∑ w ∈ Finset.univ.erase v, Real.sigmoid (msg v w ⬝ᵥ e + e₀) • msg v w
  fun v => h v + (siluMap B b (Sum.elim (h v) (g v)) ᵥ* of B' + b')

/-- The first states: `c_v M + μ`, where `c_v` has the powers of the charge `q z` at the element `z`
of the atom, and zeros elsewhere. -/
noncomputable def egnnStart [DecidableEq ε] (q : ε → ℝ) (M : ε × Fin p → d → ℝ) (μ : d → ℝ)
    (z : ε) : d → ℝ :=
  (fun i : ε × Fin p => if i.1 = z then q z ^ (i.2 : ℕ) else 0) ᵥ* of M + μ

/-- **EGNN,** the energy of a molecule. The numbers `q` are the charges of the elements. -/
noncomputable def egnn [DecidableEq ε] (q : ε → ℝ) (θ : EgnnParams ε d p m) (G : PairMolecule ε) :
    ℝ :=
  let ((M, μ), L, (D, δ, D', δ'), (R, r, R', r')) := θ
  let h := Fin.foldl (m + 2) (fun h t => egnnLayer (L t) G h) fun v =>
    egnnStart q M μ (G.element v)
  siluMap R r (∑ v, (siluMap D δ (h v) ᵥ* of D' + δ')) ⬝ᵥ R' + r'

/-! ### One layer -/

/-- What `x ↦ s(x A + a)` gives depends only on `x A + a`. -/
private theorem siluMap_congr {a a' b : Type} [Fintype a] [Fintype a'] {A : a → b → ℝ}
    {A' : a' → b → ℝ} {c c' : b → ℝ} {x : a → ℝ} {x' : a' → ℝ}
    (h : x ᵥ* of A + c = x' ᵥ* of A' + c') : siluMap A c x = siluMap A' c' x' := by
  unfold siluMap
  rw [h]

omit [Fintype ε] in
/-- **Two layers with the same inner numbers:** let the first matrices `A` and `B` of two layers
read the same numbers from their states `h` and `h'`. Then the layers differ only in the states and
in the last matrix `B'` and its bias `b'`. -/
private theorem exists_egnnLayer_eq {p p' : EgnnLayer d} (G : PairMolecule ε)
    {h h' : Fin G.n → d → ℝ} (h₁ : p.1.2.2 = p'.1.2.2) (h₂ : p.2.1 = p'.2.1)
    (hA : ∀ v w (r : Unit → ℝ), Sum.elim (h v) (Sum.elim (h w) r) ᵥ* of p.1.1 + p.1.2.1
      = Sum.elim (h' v) (Sum.elim (h' w) r) ᵥ* of p'.1.1 + p'.1.2.1)
    (hB : ∀ v (g : d → ℝ), Sum.elim (h v) g ᵥ* of p.2.2.1 + p.2.2.2.1
      = Sum.elim (h' v) g ᵥ* of p'.2.2.1 + p'.2.2.2.1) :
    ∃ u : Fin G.n → d → ℝ,
      egnnLayer p G h = (fun v => h v + (u v ᵥ* of p.2.2.2.2.1 + p.2.2.2.2.2)) ∧
      egnnLayer p' G h' = fun v => h' v + (u v ᵥ* of p'.2.2.2.2.1 + p'.2.2.2.2.2) := by
  obtain ⟨⟨A, a, A₁, a₁⟩, e, B, b, B₁, b₁⟩ := p
  obtain ⟨⟨A', a', A₁', a₁'⟩, e', B', b', B₁', b₁'⟩ := p'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
  obtain rfl : e = e' := h₂
  refine ⟨_, rfl, funext fun v => ?_⟩
  simp only [egnnLayer]
  simp only [fun v w => siluMap_congr (hA v w fun _ => G.sq v w), fun g => siluMap_congr (hB v g)]

/-! ### The bases -/

/-- A change of basis `K` of the states in the input `[h_v, h_w, r²]` of `A`. -/
private abbrev inA (K : Matrix d d ℝ) (c : Matrix Unit Unit ℝ) :
    Matrix (d ⊕ d ⊕ Unit) (d ⊕ d ⊕ Unit) ℝ := fromBlocks K 0 0 (fromBlocks K 0 0 c)

/-- A change of basis `K` of the state in the input `[h_v, g_v]` of `B`. -/
private abbrev inB (K c : Matrix d d ℝ) : Matrix (d ⊕ d) (d ⊕ d) ℝ := fromBlocks K 0 0 c

/-- A layer, if its states are multiplied by `G` from the right. `H` is the inverse of `G`. -/
private def layerBasis [DecidableEq d] (p : EgnnLayer d) (G H : Matrix d d ℝ) : EgnnLayer d :=
  ((fun i j => (inA H 1 * of p.1.1) i j, p.1.2), p.2.1,
    fun i j => (inB H 1 * of p.2.2.1) i j, p.2.2.2.1,
    fun i j => (of p.2.2.2.2.1 * G) i j, p.2.2.2.2.2 ᵥ* G)

/-- The velocity of this move. -/
private def layerBasisVel (p : EgnnLayer d) : Matrix d d ℝ →ₗ[ℝ] EgnnLayer d where
  toFun K := ((fun i j => (-inA K 0 * of p.1.1) i j, 0), 0,
    fun i j => (-inB K 0 * of p.2.2.1) i j, 0,
    fun i j => (of p.2.2.2.2.1 * K) i j, p.2.2.2.2.2 ᵥ* K)
  map_add' K K' := by
    have h₁ : inA (K + K') 0 = inA K 0 + inA K' 0 := by simp [inA, fromBlocks_add]
    have h₂ : inB (K + K') 0 = inB K 0 + inB K' 0 := by simp [inB, fromBlocks_add]
    simp only [h₁, h₂, neg_add, Matrix.add_mul, Matrix.mul_add, vecMul_add]
    ext <;> simp
  map_smul' c K := by
    have h₁ : inA (c • K) 0 = c • inA K 0 := by simp [inA, fromBlocks_smul]
    have h₂ : inB (c • K) 0 = c • inB K 0 := by simp [inB, fromBlocks_smul]
    simp only [h₁, h₂, ← smul_neg, Matrix.smul_mul, Matrix.mul_smul, vecMul_smul]
    ext <;> simp

/-- This is the velocity of the change of basis. -/
private theorem hasDerivAt_layerBasis [DecidableEq d] (p : EgnnLayer d) {G H : ℝ → Matrix d d ℝ}
    {K : Matrix d d ℝ} (h : BasisCurve G H K) :
    HasDerivAt (fun t => layerBasis p (G t) (H t)) (layerBasisVel p K) 0 :=
  (((h.blocks (h.blocks .one)).hasDerivAt_read _).prodMk (hasDerivAt_const _ _)).prodMk
    ((hasDerivAt_const _ _).prodMk (((h.blocks .one).hasDerivAt_read _).prodMk
      ((hasDerivAt_const _ _).prodMk ((h.hasDerivAt_write _).prodMk (h.hasDerivAt_bias _)))))

omit [Fintype ε] in
/-- The states after the layer are multiplied by `G` as well. -/
private theorem egnnLayer_layerBasis [DecidableEq d] (p : EgnnLayer d) {G H : ℝ → Matrix d d ℝ}
    {K : Matrix d d ℝ} (h : BasisCurve G H K) (t : ℝ) (X : PairMolecule ε)
    (s : Fin X.n → d → ℝ) : egnnLayer (layerBasis p (G t) (H t)) X (fun v => s v ᵥ* G t)
      = fun v => egnnLayer p X s v ᵥ* G t := by
  have hA : ∀ v w (r : Unit → ℝ), _ := fun v w r => (h.blocks (h.blocks .one)).vecMul_vecMul t
    (Sum.elim (s v) (Sum.elim (s w) r)) (of p.1.1)
  have hB : ∀ v (g : d → ℝ), _ := fun v g =>
    (h.blocks .one).vecMul_vecMul t (Sum.elim (s v) g) (of p.2.2.1)
  simp only [vecMul_fromBlocks, Sum.elim_comp_inl, Sum.elim_comp_inr, vecMul_zero, add_zero,
    zero_add, vecMul_one] at hA hB
  obtain ⟨u, h₁, h₂⟩ := exists_egnnLayer_eq (p := layerBasis p (G t) (H t)) (p' := p) X
    (h := fun v => s v ᵥ* G t) (h' := s) rfl rfl
    (fun v w r => congrArg (· + p.1.2.1) (hA v w r)) fun v g => congrArg (· + p.2.2.2.1) (hB v g)
  rw [h₁, h₂]
  funext v
  simp only [layerBasis, add_vecMul]
  rw [Matrix.vecMul_vecMul]
  rfl

/-- The network, if the states are multiplied by `G` from the right, and the sum over the atoms by
`G'`. `H` and `H'` are the inverses. -/
private def basisMove [DecidableEq d] (θ : EgnnParams ε d p m) (G H G' H' : Matrix d d ℝ) :
    EgnnParams ε d p m :=
  ((fun i j => (of θ.1.1 * G) i j, θ.1.2 ᵥ* G), fun l => layerBasis (θ.2.1 l) G H,
    (fun i j => (H * of θ.2.2.1.1) i j, θ.2.2.1.2.1, fun i j => (of θ.2.2.1.2.2.1 * G') i j,
      θ.2.2.1.2.2.2 ᵥ* G'), fun i j => (H' * of θ.2.2.2.1) i j, θ.2.2.2.2)

/-- The velocity of this move. -/
private def basisVel (θ : EgnnParams ε d p m) :
    Matrix d d ℝ × Matrix d d ℝ →ₗ[ℝ] EgnnParams ε d p m where
  toFun K := ((fun i j => (of θ.1.1 * K.1) i j, θ.1.2 ᵥ* K.1),
    fun l => layerBasisVel (θ.2.1 l) K.1,
    (fun i j => (-K.1 * of θ.2.2.1.1) i j, 0, fun i j => (of θ.2.2.1.2.2.1 * K.2) i j,
      θ.2.2.1.2.2.2 ᵥ* K.2), fun i j => (-K.2 * of θ.2.2.2.1) i j, 0)
  map_add' K K' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, Matrix.add_mul, Matrix.mul_add,
      vecMul_add]
    ext <;> simp
  map_smul' c K := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ← smul_neg, Matrix.smul_mul,
      Matrix.mul_smul, vecMul_smul]
    ext <;> simp

/-- The readout of EGNN. -/
private noncomputable def egnnOut (D : (d → d → ℝ) × (d → ℝ) × (d → d → ℝ) × (d → ℝ))
    (R : (d → d → ℝ) × (d → ℝ) × (d → ℝ) × ℝ) {n : ℕ} (h : Fin n → d → ℝ) : ℝ :=
  siluMap R.1 R.2.1 (∑ v, (siluMap D.1 D.2.1 (h v) ᵥ* of D.2.2.1 + D.2.2.2)) ⬝ᵥ R.2.2.1 + R.2.2.2

/-- The readout depends only on the numbers `h_v D + δ` and on the later weights. -/
private theorem egnnOut_congr {D D' : (d → d → ℝ) × (d → ℝ) × (d → d → ℝ) × (d → ℝ)}
    {R R' : (d → d → ℝ) × (d → ℝ) × (d → ℝ) × ℝ} {n : ℕ} {h h' : Fin n → d → ℝ}
    (h₁ : D.2.2 = D'.2.2) (h₂ : R = R')
    (h₃ : ∀ v, h v ᵥ* of D.1 + D.2.1 = h' v ᵥ* of D'.1 + D'.2.1) :
    egnnOut D R h = egnnOut D' R' h' := by
  simp only [egnnOut, h₁, h₂, fun v => siluMap_congr (h₃ v)]

/-- **A move keeps the outputs,** if there is a relation between the states that holds after every
layer, and the readout gives the same for related states. -/
private theorem egnn_eq_of_rel [DecidableEq ε] (q : ε → ℝ) (θ θ' : EgnnParams ε d p m)
    (G : PairMolecule ε) (S : Fin (m + 3) → (Fin G.n → d → ℝ) → (Fin G.n → d → ℝ) → Prop)
    (h₀ : S 0 (fun v => egnnStart q θ.1.1 θ.1.2 (G.element v))
      fun v => egnnStart q θ'.1.1 θ'.1.2 (G.element v))
    (h₁ : ∀ l s s', S l.castSucc s s' →
      S l.succ (egnnLayer (θ.2.1 l) G s) (egnnLayer (θ'.2.1 l) G s'))
    (h₂ : ∀ s s', S (Fin.last _) s s' →
      egnnOut θ.2.2.1 θ.2.2.2 s = egnnOut θ'.2.2.1 θ'.2.2.2 s') : egnn q θ G = egnn q θ' G :=
  h₂ _ _ (foldl_rel S h₀ h₁)

/-- The velocities of the changes of basis are invisible. -/
private theorem basisVel_mem [DecidableEq ε] [DecidableEq d] (q : ε → ℝ) (θ : EgnnParams ε d p m)
    (K : Matrix d d ℝ × Matrix d d ℝ) : basisVel θ K ∈ invisible (egnn q) θ := by
  obtain ⟨G, H, h⟩ := exists_basisCurve K.1
  obtain ⟨G', H', h'⟩ := exists_basisCurve K.2
  refine mem_invisible_of_curve (fun t => basisMove θ (G t) (H t) (G' t) (H' t)) ?_ ?_
    (.of_forall fun t X => ?_)
  · have h1 : inA (1 : Matrix d d ℝ) 1 = 1 := by simp [inA]
    simp [basisMove, layerBasis, h.zero, h.zero', h'.zero, h'.zero', h1]
  · have h1 := (h.hasDerivAt_write (of θ.1.1)).prodMk (h.hasDerivAt_bias θ.1.2)
    have h2 := hasDerivAt_pi.2 fun l => hasDerivAt_layerBasis (θ.2.1 l) h
    have h3 := (h.hasDerivAt_read (of θ.2.2.1.1)).prodMk ((hasDerivAt_const 0 θ.2.2.1.2.1).prodMk
      ((h'.hasDerivAt_write (of θ.2.2.1.2.2.1)).prodMk (h'.hasDerivAt_bias θ.2.2.1.2.2.2)))
    have h4 := (h'.hasDerivAt_read (of θ.2.2.2.1)).prodMk (hasDerivAt_const 0 θ.2.2.2.2)
    exact h1.prodMk (h2.prodMk (h3.prodMk h4))
  · refine egnn_eq_of_rel q _ θ X (fun _ s s' => s = fun v => s' v ᵥ* G t) ?_ ?_ ?_
    · funext v
      simp only [egnnStart, basisMove, add_vecMul, Matrix.vecMul_vecMul]
      rfl
    · rintro l _ s rfl
      exact egnnLayer_layerBasis (θ.2.1 l) h t X s
    · rintro _ s rfl
      have h1 : ∀ v, siluMap (basisMove θ (G t) (H t) (G' t) (H' t)).2.2.1.1 θ.2.2.1.2.1
          (s v ᵥ* G t) = siluMap θ.2.2.1.1 θ.2.2.1.2.1 (s v) := fun v =>
        siluMap_congr (congrArg (· + _) (h.vecMul_vecMul t (s v) (of θ.2.2.1.1)))
      have h2 : ∀ y, siluMap (basisMove θ (G t) (H t) (G' t) (H' t)).2.2.2.1 θ.2.2.2.2.1
          (y ᵥ* G' t) = siluMap θ.2.2.2.1 θ.2.2.2.2.1 y := fun y =>
        siluMap_congr (congrArg (· + _) (h'.vecMul_vecMul t y (of θ.2.2.2.1)))
      refine congrArg (· ⬝ᵥ θ.2.2.2.2.2.1 + θ.2.2.2.2.2.2) (Eq.trans (congrArg _ ?_) (h2 _))
      rw [sum_vecMul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [add_vecMul, Matrix.vecMul_vecMul, ← h1]
      rfl

/-! ### The shifts -/

/-- The change of a layer, if `s` is added to the states that it reads, and `s'` to those that it
writes. -/
private def layerShift (p : EgnnLayer d) : (d → ℝ) × (d → ℝ) →ₗ[ℝ] EgnnLayer d where
  toFun s := ((0, -(Sum.elim s.1 (Sum.elim s.1 0) ᵥ* of p.1.1), 0), 0,
    0, -(Sum.elim s.1 0 ᵥ* of p.2.2.1), 0, s.2 - s.1)
  map_add' s s' := by
    ext <;> simp [vecMul, dotProduct, add_mul, Finset.sum_add_distrib] <;> ring
  map_smul' c s := by
    ext <;> simp [vecMul, dotProduct, mul_assoc, ← Finset.mul_sum] <;> ring

omit [Fintype ε] in
/-- The states after the layer are shifted by `s'`. -/
private theorem egnnLayer_layerShift (p : EgnnLayer d) (s s' : d → ℝ) (t : ℝ) (X : PairMolecule ε)
    (h : Fin X.n → d → ℝ) : egnnLayer (p + t • layerShift p (s, s')) X (fun v => h v + t • s)
      = fun v => egnnLayer p X h v + t • s' := by
  have hA : ∀ v w (r : Unit → ℝ), Sum.elim (h v + t • s) (Sum.elim (h w + t • s) r)
      = Sum.elim (h v) (Sum.elim (h w) r) + t • Sum.elim s (Sum.elim s 0) := fun v w r => by
    ext (i | i | i) <;> simp
  have hB : ∀ v (g : d → ℝ), Sum.elim (h v + t • s) g = Sum.elim (h v) g + t • Sum.elim s 0 :=
    fun v g => by ext (i | i) <;> simp
  obtain ⟨u, h₁, h₂⟩ := exists_egnnLayer_eq (p := p + t • layerShift p (s, s')) (p' := p) X
    (h := fun v => h v + t • s) (h' := h) (by simp [layerShift]) (by simp [layerShift])
    (fun v w r => by simp [hA, layerShift, add_vecMul, smul_vecMul]; abel)
    fun v g => by simp [hB, layerShift, add_vecMul, smul_vecMul]; abel
  rw [h₁, h₂]
  funext v
  simp [layerShift]
  module

/-- The velocity of the shifts `s l` of the states after `l` of the layers. -/
private def shiftVel (θ : EgnnParams ε d p m) : (Fin (m + 3) → d → ℝ) →ₗ[ℝ] EgnnParams ε d p m where
  toFun s := ((0, s 0), fun l => layerShift (θ.2.1 l) (s l.castSucc, s l.succ),
    (0, -(s (Fin.last _) ᵥ* of θ.2.2.1.1), 0), 0)
  map_add' s s' := by
    refine Prod.ext ?_ (Prod.ext (funext fun l => map_add (layerShift _) (_, _) (_, _)) ?_)
    · simp
    · simp [add_vecMul, add_comm]
  map_smul' c s := by
    refine Prod.ext ?_ (Prod.ext (funext fun l => map_smul (layerShift _) _ (_, _)) ?_)
    · simp
    · simp [smul_vecMul]

/-- The velocities of the shifts are invisible. -/
private theorem shiftVel_mem [DecidableEq ε] (q : ε → ℝ) (θ : EgnnParams ε d p m)
    (s : Fin (m + 3) → d → ℝ) : shiftVel θ s ∈ invisible (egnn q) θ := by
  refine mem_invisible_of_line fun t X => ?_
  refine egnn_eq_of_rel q _ θ X (fun l h h' => h = fun v => h' v + t • s l) ?_ ?_ ?_
  · funext v
    simp [egnnStart, shiftVel, add_assoc]
  · rintro l _ h rfl
    exact egnnLayer_layerShift (θ.2.1 l) (s l.castSucc) (s l.succ) t X h
  · rintro _ h rfl
    refine egnnOut_congr (by simp [shiftVel]) (by simp [shiftVel]) fun v => ?_
    simp [shiftVel, add_vecMul, smul_vecMul]
    abel

/-! ### The first states and the first layer -/

/-- The first states of all elements, as a linear map of `(M, μ)`. -/
private noncomputable def startMap [DecidableEq ε] (q : ε → ℝ) :
    (ε × Fin p → d → ℝ) × (d → ℝ) →ₗ[ℝ] ε → d → ℝ where
  toFun N := fun z => egnnStart q N.1 N.2 z
  map_add' N N' := by
    funext z
    simp only [egnnStart, Prod.fst_add, Prod.snd_add, ← of_add_of, vecMul_add, Pi.add_apply]
    abel
  map_smul' c N := by
    funext z
    simp only [egnnStart, Prod.smul_fst, Prod.smul_snd, ← smul_of, vecMul_smul, Pi.smul_apply,
      smul_add, RingHom.id_apply]

/-- The products of the differences `h z - h z₀` of states with a matrix. -/
private def rowMap (h : ε → d → ℝ) (z₀ : ε) : (d → d → ℝ) →ₗ[ℝ] {z // z ≠ z₀} → d → ℝ where
  toFun N := fun z => (h z - h z₀) ᵥ* of N
  map_add' N N' := by
    funext z
    simp only [← of_add_of, vecMul_add, Pi.add_apply]
  map_smul' c N := by
    funext z
    simp only [← smul_of, vecMul_smul, Pi.smul_apply, RingHom.id_apply]

omit [Fintype ε] in
/-- If all these products are zero, all states have the same product with the matrix. -/
private theorem vecMul_eq_of_mem_ker {h : ε → d → ℝ} {z₀ : ε} {N : d → d → ℝ}
    (hN : N ∈ LinearMap.ker (rowMap h z₀)) (z : ε) : h z ᵥ* of N = h z₀ ᵥ* of N := by
  by_cases hz : z = z₀
  · rw [hz]
  · have h1 : (h z - h z₀) ᵥ* of N = 0 := congrFun (LinearMap.mem_ker.1 hN) ⟨z, hz⟩
    rwa [sub_vecMul, sub_eq_zero] at h1

/-- The changes `N` of the three blocks of the first layer that read a state. The biases balance
them for the state `h₀`. -/
private def layerStart (h₀ : d → ℝ) :
    (d → d → ℝ) × (d → d → ℝ) × (d → d → ℝ) →ₗ[ℝ] EgnnLayer d where
  toFun N := ((Sum.elim N.1 (Sum.elim N.2.1 0), -(h₀ ᵥ* of N.1 + h₀ ᵥ* of N.2.1), 0), 0,
    Sum.elim N.2.2 0, -(h₀ ᵥ* of N.2.2), 0)
  map_add' N N' := by
    ext i <;> (try rcases i with i | i) <;> (try rcases i with i | i) <;>
      simp [← of_add_of, vecMul_add] <;> ring
  map_smul' c N := by
    ext i <;> (try rcases i with i | i) <;> (try rcases i with i | i) <;>
      simp [← smul_of, vecMul_smul]

omit [Fintype ε] in
/-- The first layer gives the same for the first states `h z`. -/
private theorem egnnLayer_layerStart {h : ε → d → ℝ} {z₀ : ε} (p : EgnnLayer d)
    {N : (d → d → ℝ) × (d → d → ℝ) × (d → d → ℝ)} (h₁ : N.1 ∈ LinearMap.ker (rowMap h z₀))
    (h₂ : N.2.1 ∈ LinearMap.ker (rowMap h z₀)) (h₃ : N.2.2 ∈ LinearMap.ker (rowMap h z₀)) (t : ℝ)
    (X : PairMolecule ε) : egnnLayer (p + t • layerStart (h z₀) N) X (fun v => h (X.element v))
      = egnnLayer p X fun v => h (X.element v) := by
  have hA : ∀ v w (r : Unit → ℝ), Sum.elim (h v) (Sum.elim (h w) r)
      ᵥ* of (Sum.elim N.1 (Sum.elim N.2.1 0)) = h z₀ ᵥ* of N.1 + h z₀ ᵥ* of N.2.1 := by
    intro v w r
    rw [← vecMul_eq_of_mem_ker h₁ v, ← vecMul_eq_of_mem_ker h₂ w]
    ext i
    simp [vecMul, dotProduct]
  have hB : ∀ v (g : d → ℝ), Sum.elim (h v) g ᵥ* of (Sum.elim N.2.2 0) = h z₀ ᵥ* of N.2.2 := by
    intro v g
    rw [← vecMul_eq_of_mem_ker h₃ v]
    ext i
    simp [vecMul, dotProduct]
  obtain ⟨u, e₁, e₂⟩ := exists_egnnLayer_eq (p := p + t • layerStart (h z₀) N) (p' := p) X
    (h := fun v => h (X.element v)) (h' := fun v => h (X.element v)) (by simp [layerStart])
    (by simp [layerStart])
    (fun v w r => by
      simp [layerStart, ← of_add_of, ← smul_of, vecMul_add, vecMul_smul, hA]
      module)
    fun v g => by
      simp [layerStart, ← of_add_of, ← smul_of, vecMul_add, vecMul_smul, hB]
      module
  rw [e₁, e₂]
  simp [layerStart]

/-- The moves that keep the first states, or change only what the first layer reads from them. -/
private abbrev StartMoves [DecidableEq ε] (q : ε → ℝ) (θ : EgnnParams ε d p m) (z₀ : ε) : Type :=
  LinearMap.ker (startMap (d := d) (p := p) q) × LinearMap.ker (rowMap (startMap q θ.1) z₀) ×
    LinearMap.ker (rowMap (startMap q θ.1) z₀) × LinearMap.ker (rowMap (startMap q θ.1) z₀)

/-- The velocity of these moves. -/
private noncomputable def startVel [DecidableEq ε] (q : ε → ℝ) (θ : EgnnParams ε d p m) (z₀ : ε) :
    StartMoves q θ z₀ →ₗ[ℝ] EgnnParams ε d p m where
  toFun N := (N.1, Pi.single 0 (layerStart (startMap q θ.1 z₀) (N.2.1, N.2.2.1, N.2.2.2)), 0)
  map_add' N N' := by
    refine Prod.ext rfl (Prod.ext ?_ (add_zero 0).symm)
    change _ = Pi.single 0 _ + Pi.single 0 _
    rw [← Pi.single_add, ← map_add]
    rfl
  map_smul' c N := by
    refine Prod.ext rfl (Prod.ext ?_ (smul_zero c).symm)
    change _ = c • Pi.single 0 _
    rw [← Pi.single_smul, ← map_smul]
    rfl

/-- The velocities of these moves are invisible. -/
private theorem startVel_mem [DecidableEq ε] (q : ε → ℝ) (θ : EgnnParams ε d p m) (z₀ : ε)
    (N : StartMoves q θ z₀) : startVel q θ z₀ N ∈ invisible (egnn q) θ := by
  refine mem_invisible_of_line fun t X => ?_
  let h : Fin X.n → d → ℝ := fun v => startMap q θ.1 (X.element v)
  refine egnn_eq_of_rel q _ θ X (fun l s s' => s = s' ∧ (l = 0 → s' = h)) ⟨?_, fun _ => rfl⟩ ?_ ?_
  · have h1 : startMap q (θ.1 + t • N.1.1) = startMap q θ.1 := by
      rw [map_add, map_smul, LinearMap.mem_ker.1 N.1.2, smul_zero, add_zero]
    exact funext fun v => congrFun h1 (X.element v)
  · rintro l s _ ⟨rfl, hs⟩
    refine ⟨?_, fun h => absurd h (Fin.succ_ne_zero l)⟩
    by_cases hl : l = 0
    · subst hl
      rw [hs rfl]
      have h1 := egnnLayer_layerStart (θ.2.1 0) (N := (N.2.1.1, N.2.2.1.1, N.2.2.2.1))
        N.2.1.2 N.2.2.1.2 N.2.2.2.2 t X
      simpa [startVel] using h1
    · simp [startVel, hl]
  · rintro s _ ⟨rfl, -⟩
    simp [startVel]

/-! ### All moves together -/

/-- The velocities of all moves. -/
private noncomputable def egnnVel [DecidableEq ε] (q : ε → ℝ) (θ : EgnnParams ε d p m) (z₀ : ε) :
    (Matrix d d ℝ × Matrix d d ℝ) × (Fin (m + 3) → d → ℝ) × StartMoves q θ z₀
      →ₗ[ℝ] EgnnParams ε d p m :=
  (basisVel θ).coprod ((shiftVel θ).coprod (startVel q θ z₀))

/-- Different moves have different velocities, if the first block of `A` in the second layer, `R`
and `D` are invertible. -/
private theorem egnnVel_injective [DecidableEq ε] [DecidableEq d] (q : ε → ℝ)
    {θ : EgnnParams ε d p m} (z₀ : ε) (h₁ : det (of fun i j => (θ.2.1 1).1.1 (.inl i) j) ≠ 0)
    (h₂ : det (of θ.2.2.2.1) ≠ 0) (h₃ : det (of θ.2.2.1.1) ≠ 0) :
    Function.Injective (egnnVel q θ z₀) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨⟨K, K'⟩, s, N, N₁, N₂, N₃⟩ hv => ?_
  simp only [egnnVel, LinearMap.coprod_apply] at hv
  have hK : K = 0 := eq_zero_of_mul_eq_zero h₁ <| by
    ext i j
    have h := congrFun (congrFun (congrArg (fun q => (q.2.1 1).1.1) hv) (.inl i)) j
    simpa [basisVel, layerBasisVel, shiftVel, layerShift, startVel, Matrix.mul_apply] using h
  have hK' : K' = 0 := eq_zero_of_mul_eq_zero h₂ <| by
    ext i j
    have h := congrFun (congrFun (congrArg (fun q => q.2.2.2.1) hv) i) j
    simpa [basisVel, shiftVel, startVel] using h
  obtain rfl := hK
  obtain rfl := hK'
  rw [← Prod.zero_eq_mk, map_zero, zero_add] at hv
  -- the biases `b'` of all layers and the bias of `D` show that there are no shifts
  have hs : ∀ l : Fin (m + 2), s l.succ = s l.castSucc := fun l => by
    have h := congrArg (fun q => (q.2.1 l).2.2.2.2.2) hv
    rcases eq_or_ne l 0 with rfl | hl
    · simpa [shiftVel, layerShift, startVel, layerStart, sub_eq_zero] using h
    · simpa [shiftVel, layerShift, startVel, hl, sub_eq_zero] using h
  have hs' : ∀ l, s l = 0 := fun l => by
    induction l using Fin.reverseInduction with
    | last =>
      have h := congrArg (fun q => q.2.2.1.2.1) hv
      exact eq_zero_of_vecMul_eq_zero h₃ (by simpa [shiftVel, startVel] using h)
    | cast l ih => rw [← hs, ih]
  obtain rfl : s = 0 := funext hs'
  rw [map_zero, zero_add] at hv
  have hN : N = 0 := Subtype.ext (congrArg (fun q => q.1) hv)
  have h : layerStart (startMap q θ.1 z₀) (N₁.1, N₂.1, N₃.1) = 0 := by
    simpa [startVel] using congrArg (fun q => q.2.1 0) hv
  have hN₁ : N₁ = 0 := Subtype.ext <| funext fun i => congrFun (congrArg (·.1.1) h) (.inl i)
  have hN₂ : N₂ = 0 := Subtype.ext <| funext fun i => congrFun (congrArg (·.1.1) h) (.inr (.inl i))
  have hN₃ : N₃ = 0 := Subtype.ext <| funext fun i => congrFun (congrArg (·.2.2.1) h) (.inl i)
  rw [hN, hN₁, hN₂, hN₃]
  rfl

/-- The dimension of the solutions of linear equations is at least the number of unknowns minus the
number of equations. -/
private theorem finrank_le_add_finrank_ker {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (f : V →ₗ[ℝ] W) : Module.finrank ℝ V ≤ Module.finrank ℝ W + Module.finrank ℝ f.ker := by
  rw [← f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_right (Submodule.finrank_le _) _

/-- **Theorem 1 for EGNN:** a lower bound for the number of redundant parameters, for almost all
weights. -/
theorem ae_funDim_egnn [DecidableEq ε] [Nonempty ε] (q : ε → ℝ) (hp : 1 ≤ p)
    (hε : Fintype.card ε ≤ Fintype.card d + 1) :
    ∀ᵐ θ : EgnnParams ε d p m, funDim (egnn q) θ + (2 * Fintype.card d ^ 2
      + 3 * (Fintype.card d + 1 - Fintype.card ε) * Fintype.card d
      + (m + 2 + 2 + Fintype.card ε * p - Fintype.card ε) * Fintype.card d)
        ≤ Module.finrank ℝ (EgnnParams ε d p m) := by
  classical
  obtain ⟨z₀⟩ := ‹Nonempty ε›
  let P := EgnnParams ε d p m
  -- at almost all weights three square blocks are invertible
  let L₁ : P →ₗ[ℝ] Matrix d d ℝ :=
    { toFun := fun θ => of fun i j => (θ.2.1 1).1.1 (.inl i) j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L₂ : P →ₗ[ℝ] Matrix d d ℝ :=
    { toFun := fun θ => of θ.2.2.2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L₃ : P →ₗ[ℝ] Matrix d d ℝ :=
    { toFun := fun θ => of θ.2.2.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have one : (1 : Matrix d d ℝ).det ≠ 0 := by simp
  have h₁ : ∀ᵐ θ : P, (L₁ θ).det ≠ 0 := ae_volume_det_ne_zero L₁
    (p₀ := (0, fun _ => ((Sum.elim (1 : Matrix d d ℝ) 0, 0), 0), 0)) one
  have h₂ : ∀ᵐ θ : P, (L₂ θ).det ≠ 0 := ae_volume_det_ne_zero L₂
    (p₀ := (0, 0, 0, (1 : Matrix d d ℝ), 0)) one
  have h₃ : ∀ᵐ θ : P, (L₃ θ).det ≠ 0 := ae_volume_det_ne_zero L₃
    (p₀ := (0, 0, ((1 : Matrix d d ℝ), 0), 0)) one
  filter_upwards [h₁, h₂, h₃] with θ h₁ h₂ h₃
  have h := funDim_add_le_of_injective (F := egnn q) _ (egnnVel_injective q z₀ h₁ h₂ h₃)
    fun v => add_mem (basisVel_mem q θ v.1)
      (add_mem (shiftVel_mem q θ v.2.1) (startVel_mem q θ z₀ v.2.2))
  refine le_trans (Nat.add_le_add_left ?_ _) h
  -- the numbers of unknowns and equations
  have h₄ := finrank_le_add_finrank_ker (startMap (d := d) (p := p) q)
  have h₅ := finrank_le_add_finrank_ker (rowMap (startMap q θ.1) z₀)
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Module.finrank_matrix, Fintype.card_fin] at h₄ h₅ ⊢
  -- `card d + 1 = card ε + k`, `card ε * p = card ε + j` and `card ε = e + 1`
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hε
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right (Fintype.card ε) hp)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt (Fintype.card_pos_iff.2 ⟨z₀⟩)
  have h₆ : Fintype.card d * Fintype.card d = e * Fintype.card d + k * Fintype.card d := by
    rw [← add_mul, show Fintype.card d = e + k by omega]
  rw [show Fintype.card ε - 1 = e by omega] at h₅
  rw [hj] at h₄
  rw [show Fintype.card d + 1 - Fintype.card ε = k by omega,
    show m + 2 + 2 + Fintype.card ε * p - Fintype.card ε = m + 4 + j by omega]
  linarith

/-- EGNN for QM9 has `745,224` parameters, and at least `82,816` of them are redundant: `5`
elements, `3` powers of the charge, `d = 128` and `7` layers. -/
theorem egnn_qm9 (q : Fin 5 → ℝ) :
    Module.finrank ℝ (EgnnParams (Fin 5) (Fin 128) 3 5) = 745224 ∧
      ∀ᵐ θ : EgnnParams (Fin 5) (Fin 128) 3 5, 82816 ≤ redundant (egnn q) θ := by
  have h0 : Module.finrank ℝ (EgnnParams (Fin 5) (Fin 128) 3 5) = 745224 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
  refine ⟨h0, (ae_funDim_egnn q (by norm_num) (by simp)).mono fun θ h => ?_⟩
  simp only [Fintype.card_fin] at h
  rw [redundant]
  omega

end GraphNets
