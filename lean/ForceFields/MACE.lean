import GraphNets.General.Coordinates
import GraphNets.General.Generic
import GraphNets.General.Graphs
import GraphNets.General.Moves
import GraphNets.General.Volume

/-!
# Theorem 1 of the paper on force fields: MACE-MP-0a

Paper, Sections 2 and 3 and Appendix A. The network has two layers. Layer `t` computes the messages
`A_i^l = ∑_p (∑_j [h_j^a U_t^a, Y^b(r_ij)]^l diag(ρ_t(|r_ij|) Q_t^p)) W_t^p` over the paths
`p = (a, b, l)`, and from them `B_i^l = ∑_η Π_η^l(A_i) diag(w_η^l(z))`. The states are
`h^(0) = e_z`, `h^(1),l = B^(1),l M₁^l`, with the skip `e_z S₁(z)` for `l = 0`, and
`h^(2) = B^(2) M₂ + h^(1),0 S₂(z)`. The energy of an atom is `h^(1),0 r + SiLU(h^(2) R) v`.

The statement does not use which functions of the directions and which couplings the code takes. So
the following is arbitrary here, and the structure `Design` collects it:
* the degrees `Λ` of the messages with their components, and the degrees `σ` of the states between
  the layers, with the degree `0`, which is `o` and has one component;
* the spherical harmonics, and the couplings of a state with them, one for every path `π` of layer
  2;
* the products `Π_η`. The only property is that they are products: if the features of degree `l` are
  multiplied by `s_l`, then `Π_η` is multiplied by `∏ s_l ^ (number of factors of degree l)`.

The elements are `ζ`, the channels `c`, the hidden units of the energy `q`, and the last hidden
layer of the networks of the distance `J`. The other parameters `Q` of these networks are not
reduced.

* `Design`, `mace`: the network, the energy of an atom.
* `ae_funDim_mace`: **Theorem 1,** a lower bound for the number of redundant parameters, for almost
  all weights. It takes an upper bound `rank a` for the dimension of the space of the products
  as a hypothesis. Lemma 3 of the paper gives `13`, `16` and `20`, with characters.
* `mace_small`, `mace_medium`, `mace_large`: the numbers of Table 1, for example `3,612,032` of
  `4,688,656` parameters for the medium model.
-/

-- the spaces of the parameters are products of many parts
set_option synthInstance.maxSize 8000

namespace ForceFields

open Matrix MeasureTheory GraphNets Topology

/-- **The fixed part of a MACE network:** degrees, components, spherical harmonics, couplings and
products. -/
structure Design (Λ σ π : Type) [Fintype Λ] where
  /-- the components of a message of degree `l` -/
  M : Λ → Type
  /-- the components of a state of degree `a` -/
  N : σ → Type
  /-- the degree `0` of the states -/
  o : σ
  /-- the component of the degree `0` -/
  i₀ : N o
  eq_i₀ : ∀ i : N o, i = i₀
  /-- the degree of the state that a path of layer 2 reads -/
  src : π → σ
  /-- the degree of the message that a path of layer 2 writes -/
  dst : π → Λ
  /-- the spherical harmonics of the direction `r` -/
  sph : (l : Λ) → (Fin 3 → ℝ) → M l → ℝ
  /-- the coupling of a state with the spherical harmonics, for a path of layer 2 -/
  couple : (p : π) → (Fin 3 → ℝ) → (N (src p) → ℝ) →ₗ[ℝ] (M (dst p) → ℝ)
  /-- the products with an output of degree `a` -/
  η : σ → Type
  /-- how many factors of degree `l` a product has -/
  factors : (a : σ) → η a → Λ → ℕ
  /-- the products -/
  product : (a : σ) → η a → ((l : Λ) → M l → ℝ) → N a → ℝ
  product_scale : ∀ (a : σ) (e : η a) (s : Λ → ℝ) (A : (l : Λ) → M l → ℝ),
    (product a e fun l i => s l * A l i) = (∏ l, s l ^ factors a e l) • product a e A

variable {ζ c q J Λ σ π Q : Type} [Fintype ζ] [Fintype c] [Fintype q] [Fintype J] [Fintype Λ]
  [Fintype σ] [Fintype π]

/-- **A group of atoms:** their elements, their positions, the neighbors of every atom, and the atom
whose energy is asked for. -/
structure Atoms (ζ : Type) where
  n : ℕ
  element : Fin n → ζ
  position : Fin n → Fin 3 → ℝ
  neighbors : Fin n → Finset (Fin n)
  atom : Fin n

/-- The parameters of layer 1: `U₁`, `(Q₁^l, W₁^l)`, the weights `w` of the products for every
element, the matrices `M₁^a`, and the skip `S₁(z)`. -/
abbrev Layer₁ (D : Design Λ σ π) (ζ c J : Type) : Type :=
  (c → c → ℝ) × (Λ → (J → c → ℝ) × (c → c → ℝ)) × ((a : σ) → D.η a → ζ → c → ℝ) ×
    (σ → c → c → ℝ) × (ζ → c → c → ℝ)

/-- The parameters of layer 2: `U₂^a`, `(Q₂^p, W₂^p)`, the weights `w`, the matrix `M₂`, and the
skip `S₂(z)`. -/
abbrev Layer₂ (D : Design Λ σ π) (ζ c J : Type) : Type :=
  (σ → c → c → ℝ) × (π → (J → c → ℝ) × (c → c → ℝ)) × (D.η D.o → ζ → c → ℝ) ×
    (c → c → ℝ) × (ζ → c → c → ℝ)

/-- The parameters of MACE: the embedding `E`, the two layers, `(r, R, v)`, and those of the
networks of the distance in front of their last matrices. -/
abbrev MaceParams (D : Design Λ σ π) (ζ c q J Q : Type) : Type :=
  (ζ → c → ℝ) × (Layer₁ D ζ c J × Layer₂ D ζ c J) × ((c → ℝ) × (c → q → ℝ) × (q → ℝ)) × Q

/-- The activation SiLU. -/
noncomputable def silu (z : ℝ) : ℝ := z * Real.sigmoid z

/-- The features `B` of an atom of element `z`: the sum of the products of its messages in every
channel, with their weights. -/
def products (D : Design Λ σ π) (a : σ) [Fintype (D.η a)] (w : D.η a → ζ → c → ℝ) (z : ζ)
    (A : (l : Λ) → D.M l → c → ℝ) : D.N a → c → ℝ :=
  fun i k => ∑ e, w e z k * D.product a e (fun l m => A l m k) i

/-- The messages of layer 1. The state of atom `j` is row `z_j` of `E`. -/
noncomputable def messages₁ (D : Design Λ σ π) (radial : Q → (Fin 3 → ℝ) → J → ℝ) (E : ζ → c → ℝ)
    (θ : Layer₁ D ζ c J) (u : Q) (G : Atoms ζ) (i : Fin G.n) : (l : Λ) → D.M l → c → ℝ :=
  fun l m => (∑ j ∈ G.neighbors i, fun k => (E (G.element j) ᵥ* of θ.1) k
    * D.sph l (G.position j - G.position i) m
    * (radial u (G.position j - G.position i) ᵥ* of (θ.2.1 l).1) k) ᵥ* of (θ.2.1 l).2

/-- The states between the layers. -/
noncomputable def states₁ (D : Design Λ σ π) [∀ a, Fintype (D.η a)] [DecidableEq σ]
    (radial : Q → (Fin 3 → ℝ) → J → ℝ) (E : ζ → c → ℝ) (θ : Layer₁ D ζ c J) (u : Q) (G : Atoms ζ)
    (i : Fin G.n) : (a : σ) → D.N a → c → ℝ :=
  fun a m => products D a (θ.2.2.1 a) (G.element i) (messages₁ D radial E θ u G i) m
      ᵥ* of (θ.2.2.2.1 a)
    + if a = D.o then E (G.element i) ᵥ* of (θ.2.2.2.2 (G.element i)) else 0

/-- The messages of layer 2, the sum over the paths to degree `l`. -/
noncomputable def messages₂ (D : Design Λ σ π) [DecidableEq Λ]
    (radial : Q → (Fin 3 → ℝ) → J → ℝ) (θ : Layer₂ D ζ c J) (u : Q) (G : Atoms ζ)
    (h : Fin G.n → (a : σ) → D.N a → c → ℝ) (i : Fin G.n) : (l : Λ) → D.M l → c → ℝ :=
  fun l m => ∑ p : {p : π // D.dst p = l}, (∑ j ∈ G.neighbors i, fun k =>
    D.couple p (G.position j - G.position i)
        (fun m' => (h j (D.src p) m' ᵥ* of (θ.1 (D.src p))) k) (cast (congrArg D.M p.2.symm) m)
      * (radial u (G.position j - G.position i) ᵥ* of (θ.2.1 p).1) k) ᵥ* of (θ.2.1 p).2

/-- **MACE,** the energy of an atom. The functions `radial₁` and `radial₂` are the last hidden
layers of the networks of the distance in the two layers. -/
noncomputable def mace (D : Design Λ σ π) [∀ a, Fintype (D.η a)] [DecidableEq σ] [DecidableEq Λ]
    (radial₁ radial₂ : Q → (Fin 3 → ℝ) → J → ℝ) (θ : MaceParams D ζ c q J Q) (G : Atoms ζ) : ℝ :=
  let (E, (L₁, L₂), (r, R, v), u) := θ
  let h := states₁ D radial₁ E L₁ u G
  let z := G.element G.atom
  let h₂ : c → ℝ :=
    products D D.o L₂.2.2.1 z (messages₂ D radial₂ L₂ u G h G.atom) D.i₀ ᵥ* of L₂.2.2.2.1
      + h G.atom D.o D.i₀ ᵥ* of (L₂.2.2.2.2 z)
  h G.atom D.o D.i₀ ⬝ᵥ r + (fun k => silu ((h₂ ᵥ* of R) k)) ⬝ᵥ v

/-! ### The numbers that determine the energies -/

omit [Fintype ζ] [Fintype σ] [Fintype π] in
/-- The messages of layer 1 only depend on `E U₁`, `Q₁`, `W₁` and the networks of the distance. -/
private theorem messages₁_congr (D : Design Λ σ π) (radial : Q → (Fin 3 → ℝ) → J → ℝ)
    {E E' : ζ → c → ℝ} {θ θ' : Layer₁ D ζ c J} (hE : ∀ z, E z ᵥ* of θ.1 = E' z ᵥ* of θ'.1)
    (hQ : θ.2.1 = θ'.2.1) (u : Q) (G : Atoms ζ) (i : Fin G.n) :
    messages₁ D radial E θ u G i = messages₁ D radial E' θ' u G i := by
  funext l m
  simp only [messages₁, hE, hQ]

omit [Fintype ζ] [Fintype c] [Fintype σ] [Fintype π] in
/-- The products with their weights only depend on the sums `∑ w e • Π e` of the products. -/
private theorem products_congr (D : Design Λ σ π) (a : σ) [Fintype (D.η a)]
    {w w' : D.η a → ζ → c → ℝ} {z : ζ}
    (h : ∀ k, ∑ e, w e z k • D.product a e = ∑ e, w' e z k • D.product a e)
    (A : (l : Λ) → D.M l → c → ℝ) : products D a w z A = products D a w' z A := by
  funext i k
  have h1 := congrFun (congrFun (h k) fun l m => A l m k) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
  exact h1

omit [Fintype ζ] [Fintype σ] [Fintype π] in
/-- The states between the layers, in the basis in which layer 2 reads them. -/
private theorem states₁_vecMul (D : Design Λ σ π) [∀ a, Fintype (D.η a)] [DecidableEq σ]
    (radial : Q → (Fin 3 → ℝ) → J → ℝ) (E : ζ → c → ℝ) (θ : Layer₁ D ζ c J) (U : σ → c → c → ℝ)
    (u : Q) (G : Atoms ζ) (i : Fin G.n) (a : σ) (m : D.N a) :
    states₁ D radial E θ u G i a m ᵥ* of (U a)
      = products D a (θ.2.2.1 a) (G.element i) (messages₁ D radial E θ u G i) m
          ᵥ* (of (θ.2.2.2.1 a) * of (U a))
        + if a = D.o then (E (G.element i) ᵥ* of (θ.2.2.2.2 (G.element i))) ᵥ* of (U D.o)
          else 0 := by
  rw [states₁, add_vecMul, vecMul_vecMul]
  congr 1
  split_ifs with h
  · rw [h]
  · rw [zero_vecMul]

omit [Fintype ζ] [Fintype σ] in
/-- The messages of layer 2 only depend on the states in the basis in which layer 2 reads them. -/
private theorem messages₂_congr (D : Design Λ σ π) [DecidableEq Λ]
    (radial : Q → (Fin 3 → ℝ) → J → ℝ) {θ θ' : Layer₂ D ζ c J} (hQ : θ.2.1 = θ'.2.1) (u : Q)
    (G : Atoms ζ) {h h' : Fin G.n → (a : σ) → D.N a → c → ℝ}
    (hh : ∀ j a m, h j a m ᵥ* of (θ.1 a) = h' j a m ᵥ* of (θ'.1 a)) (i : Fin G.n) :
    messages₂ D radial θ u G h i = messages₂ D radial θ' u G h' i := by
  funext l m
  simp only [messages₂, hh, hQ]

section
variable [DecidableEq c]

/-- The numbers that determine the energies: `E U₁`; the parts `Q`, `W` of both layers; for the
weights of the products with an output of degree `a` only `n a` combinations; `M₁^a U₂^a`,
`e_z S₁(z) U₂^o`, `M₂ R`, `(U₂^o)⁻¹ S₂(z) R`, `(U₂^o)⁻¹ r`, `v`, and the networks of the
distance. -/
private abbrev MaceNumbers (D : Design Λ σ π) (n : σ → ℕ) (ζ c q J Q : Type) : Type :=
  (ζ → c → ℝ) × ((Λ → (J → c → ℝ) × (c → c → ℝ)) × ((a : σ) → ζ → c → Fin (n a) → ℝ) ×
      (σ → c → c → ℝ) × (ζ → c → ℝ)) ×
    ((π → (J → c → ℝ) × (c → c → ℝ)) × (ζ → c → Fin (n D.o) → ℝ) × (c → q → ℝ) ×
      (ζ → c → q → ℝ)) × ((c → ℝ) × (q → ℝ)) × Q

/-- These numbers as functions of the parameters, with the combinations `g`. -/
private noncomputable def maceNumbers (D : Design Λ σ π) {n : σ → ℕ}
    (g : (a : σ) → (D.η a → ℝ) →ₗ[ℝ] (Fin (n a) → ℝ)) (θ : MaceParams D ζ c q J Q) :
    MaceNumbers D n ζ c q J Q :=
  let (E, ((U₁, P₁, w₁, M₁, S₁), (U₂, P₂, w₂, M₂, S₂)), (r, R, v), u) := θ
  (fun z => E z ᵥ* of U₁,
    (P₁, fun a z k => g a fun e => w₁ a e z k, fun a i j => (of (M₁ a) * of (U₂ a)) i j,
      fun z => (E z ᵥ* of (S₁ z)) ᵥ* of (U₂ D.o)),
    (P₂, fun z k => g D.o fun e => w₂ e z k, fun i j => (of M₂ * of R) i j,
      fun z i j => ((of (U₂ D.o))⁻¹ * (of (S₂ z) * of R)) i j),
    ((of (U₂ D.o))⁻¹ *ᵥ r, v), u)

/-- A state is read in the same way after a change of basis. -/
private theorem vecMul_eq_of_basis {m : Type*} {U U' : Matrix c c ℝ} (hU : U.det ≠ 0)
    (hU' : U'.det ≠ 0) {s s' : c → ℝ} (h : s ᵥ* U = s' ᵥ* U') {A A' : Matrix c m ℝ}
    (hA : U⁻¹ * A = U'⁻¹ * A') : s ᵥ* A = s' ᵥ* A' := by
  have h1 : ∀ {U : Matrix c c ℝ} (_ : U.det ≠ 0) (s : c → ℝ) (A : Matrix c m ℝ),
      s ᵥ* A = (s ᵥ* U) ᵥ* (U⁻¹ * A) := fun {U} hU s A => by
    rw [vecMul_vecMul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hU),
      Matrix.one_mul]
  rw [h1 hU s A, h1 hU' s' A', h, hA]

omit [Fintype ζ] [Fintype σ] in
/-- **The numbers determine the energies,** if `U₂^o` is invertible. -/
private theorem mace_eq_of_numbers (D : Design Λ σ π) [∀ a, Fintype (D.η a)] [DecidableEq σ]
    [DecidableEq Λ] (radial₁ radial₂ : Q → (Fin 3 → ℝ) → J → ℝ) {n : σ → ℕ}
    {g : (a : σ) → (D.η a → ℝ) →ₗ[ℝ] (Fin (n a) → ℝ)}
    (hg : ∀ a w, g a w = 0 ↔ ∑ e, w e • D.product a e = 0) {θ θ' : MaceParams D ζ c q J Q}
    (hU : (of (θ.2.1.2.1 D.o)).det ≠ 0) (hU' : (of (θ'.2.1.2.1 D.o)).det ≠ 0)
    (h : maceNumbers D g θ = maceNumbers D g θ') :
    mace D radial₁ radial₂ θ = mace D radial₁ radial₂ θ' := by
  have hg' : ∀ a (w w' : D.η a → ℝ), g a w = g a w' →
      ∑ e, w e • D.product a e = ∑ e, w' e • D.product a e := fun a w w' h => by
    have h1 := (hg a (w - w')).1 (by rw [map_sub, h, sub_self])
    simpa only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using h1
  obtain ⟨E, ⟨⟨U₁, P₁, w₁, M₁, S₁⟩, ⟨U₂, P₂, w₂, M₂, S₂⟩⟩, ⟨r, R, v⟩, u⟩ := θ
  obtain ⟨E', ⟨⟨U₁', P₁', w₁', M₁', S₁'⟩, ⟨U₂', P₂', w₂', M₂', S₂'⟩⟩, ⟨r', R', v'⟩, u'⟩ := θ'
  simp only [maceNumbers, Prod.mk.injEq] at h
  obtain ⟨hE, ⟨rfl, hw₁, hM₁, hS₁⟩, ⟨rfl, hw₂, hM₂, hS₂⟩, ⟨hr, rfl⟩, rfl⟩ := h
  funext G
  -- the states between the layers
  have h1 : ∀ i a m, states₁ D radial₁ E (U₁, P₁, w₁, M₁, S₁) u G i a m ᵥ* of (U₂ a)
      = states₁ D radial₁ E' (U₁', P₁, w₁', M₁', S₁') u G i a m ᵥ* of (U₂' a) := fun i a m => by
    have h2 : of (M₁ a) * of (U₂ a) = of (M₁' a) * of (U₂' a) := congrFun hM₁ a
    have h3 := congrFun hS₁ (G.element i)
    have h4 := messages₁_congr D radial₁ (θ := (U₁, P₁, w₁, M₁, S₁))
      (θ' := (U₁', P₁, w₁', M₁', S₁')) (fun z => congrFun hE z) rfl u G i
    rw [states₁_vecMul, states₁_vecMul, h3, h2, h4,
      products_congr D a fun k => hg' a _ _ (congrFun (congrFun (congrFun hw₁ a) _) k)]
  -- the first term of the energy, and the skip of layer 2
  have h3 : ∀ (s s' : c → ℝ), s ᵥ* of (U₂ D.o) = s' ᵥ* of (U₂' D.o) → s ⬝ᵥ r = s' ⬝ᵥ r' :=
    fun s s' h => by
      have h4 : (of (U₂ D.o))⁻¹ * replicateCol Unit r
          = (of (U₂' D.o))⁻¹ * replicateCol Unit r' := by
        rw [← replicateCol_mulVec, ← replicateCol_mulVec, hr]
      exact congrFun (vecMul_eq_of_basis hU hU' h h4) ()
  have h4 : ∀ (s s' : c → ℝ), s ᵥ* of (U₂ D.o) = s' ᵥ* of (U₂' D.o) → ∀ z,
      (s ᵥ* of (S₂ z)) ᵥ* of R = (s' ᵥ* of (S₂' z)) ᵥ* of R' := fun s s' h z => by
    rw [vecMul_vecMul, vecMul_vecMul]
    exact vecMul_eq_of_basis hU hU' h (congrFun hS₂ z)
  have h5 : of M₂ * of R = of M₂' * of R' := hM₂
  have h6 := messages₂_congr D radial₂ (θ := (U₂, P₂, w₂, M₂, S₂))
    (θ' := (U₂', P₂, w₂', M₂', S₂')) rfl u G h1 G.atom
  have h7 := congrFun (products_congr D D.o (z := G.element G.atom) (w := w₂) (w' := w₂')
    (fun k => hg' D.o _ _ (congrFun (congrFun hw₂ _) k)) (messages₂ D radial₂ (U₂, P₂, w₂, M₂, S₂)
      u G (states₁ D radial₁ E (U₁, P₁, w₁, M₁, S₁) u G) G.atom)) D.i₀
  rw [h6] at h7
  refine congrArg₂ (· + ·) (h3 _ _ (h1 G.atom D.o D.i₀))
    (congrArg (fun y : q → ℝ => (fun k => silu (y k)) ⬝ᵥ v) ?_)
  rw [add_vecMul, add_vecMul]
  refine congrArg₂ (· + ·) ?_ (h4 _ _ (h1 G.atom D.o D.i₀) (G.element G.atom))
  rw [vecMul_vecMul, vecMul_vecMul, h6]
  exact congrArg₂ (· ᵥ* ·) h7 h5

end

/-! ### The factors of the channels -/

/-- Layer 1 with the factors `exp x₀` of what `U₁` writes, `exp x₁` of the input of `W₁`, `exp x₂`
of the messages, and `exp x₃` of the input of `M₁`. Every factor is taken back by the weights that
read these channels. -/
private noncomputable def scale₁ (D : Design Λ σ π) (x₀ : c → ℝ) (x₁ x₂ : Λ → c → ℝ)
    (x₃ : σ → c → ℝ) (θ : Layer₁ D ζ c J) : Layer₁ D ζ c J :=
  (fun i k => Real.exp (x₀ k) * θ.1 i k,
    fun l => (fun j k => Real.exp (x₁ l k - x₀ k) * (θ.2.1 l).1 j k,
      fun i k => Real.exp (x₂ l k) * ((Real.exp (x₁ l i))⁻¹ * (θ.2.1 l).2 i k)),
    fun a e z k => Real.exp (x₃ a k - ∑ l, D.factors a e l * x₂ l k) * θ.2.2.1 a e z k,
    fun a i k => (Real.exp (x₃ a i))⁻¹ * θ.2.2.2.1 a i k, θ.2.2.2.2)

/-- Layer 2 with the factors `exp x₄` of what `U₂` writes, `exp x₅` of the input of `W₂`, `exp x₆`
of the messages, and `exp x₇` of the input of `M₂`. -/
private noncomputable def scale₂ (D : Design Λ σ π) (x₄ : σ → c → ℝ) (x₅ : π → c → ℝ)
    (x₆ : Λ → c → ℝ) (x₇ : c → ℝ) (θ : Layer₂ D ζ c J) : Layer₂ D ζ c J :=
  (fun a i k => Real.exp (x₄ a k) * θ.1 a i k,
    fun p => (fun j k => Real.exp (x₅ p k - x₄ (D.src p) k) * (θ.2.1 p).1 j k,
      fun i k => Real.exp (x₆ (D.dst p) k) * ((Real.exp (x₅ p i))⁻¹ * (θ.2.1 p).2 i k)),
    fun e z k => Real.exp (x₇ k - ∑ l, D.factors D.o e l * x₆ l k) * θ.2.2.1 e z k,
    fun i k => (Real.exp (x₇ i))⁻¹ * θ.2.2.2.1 i k, θ.2.2.2.2)

/-- The matrix `W` of a path takes up the factors `exp x` of its input and writes with the factors
`exp y`. -/
private theorem vecMul_scale (x y s : c → ℝ) (W : c → c → ℝ) :
    (fun k => Real.exp (x k) * s k) ᵥ* of (fun i k => Real.exp (y k) * ((Real.exp (x i))⁻¹ * W i k))
      = fun k => Real.exp (y k) * (s ᵥ* of W) k := by
  rw [vecMul_mul_col, vecMul_inv_mul_row fun i => Real.exp_pos (x i)]

omit [Fintype ζ] [Fintype c] [Fintype σ] [Fintype π] in
/-- The products take up the factors `exp x` of the messages. -/
private theorem products_scale (D : Design Λ σ π) (a : σ) [Fintype (D.η a)] (x : Λ → c → ℝ)
    (y : c → ℝ) (w : D.η a → ζ → c → ℝ) (z : ζ) (A : (l : Λ) → D.M l → c → ℝ) :
    products D a (fun e z k => Real.exp (y k - ∑ l, D.factors a e l * x l k) * w e z k) z
        (fun l m k => Real.exp (x l k) * A l m k)
      = fun i k => Real.exp (y k) * products D a w z A i k := by
  funext i k
  simp only [products, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := congrFun (D.product_scale a e (fun l => Real.exp (x l k)) fun l m => A l m k) i
  have h1 : ∏ l, Real.exp (x l k) ^ D.factors a e l
      = Real.exp (∑ l, D.factors a e l * x l k) := by
    simp only [Real.exp_sum, Real.exp_nat_mul]
  rw [h, h1, Pi.smul_apply, smul_eq_mul, Real.exp_sub]
  have := (Real.exp_pos (∑ l, D.factors a e l * x l k)).ne'
  field_simp

omit [Fintype ζ] [Fintype σ] [Fintype π] in
/-- The messages of layer 1 get the factors `exp x₂`. -/
private theorem messages₁_scale (D : Design Λ σ π) (radial : Q → (Fin 3 → ℝ) → J → ℝ)
    (E : ζ → c → ℝ) (x₀ : c → ℝ) (x₁ x₂ : Λ → c → ℝ) (x₃ : σ → c → ℝ) (θ : Layer₁ D ζ c J) (u : Q)
    (G : Atoms ζ) (i : Fin G.n) : messages₁ D radial E (scale₁ D x₀ x₁ x₂ x₃ θ) u G i
      = fun l m k => Real.exp (x₂ l k) * messages₁ D radial E θ u G i l m k := by
  funext l m
  refine Eq.trans ?_ (vecMul_scale (x₁ l) (x₂ l) _ (θ.2.1 l).2)
  refine congrArg (· ᵥ* _) (funext fun k => ?_)
  simp only [scale₁, vecMul_mul_col, Finset.sum_apply, Finset.mul_sum, Real.exp_sub]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := (Real.exp_pos (x₀ k)).ne'
  field_simp

omit [Fintype ζ] [Fintype σ] [Fintype π] in
/-- The states between the layers stay the same. -/
private theorem states₁_scale (D : Design Λ σ π) [∀ a, Fintype (D.η a)] [DecidableEq σ]
    (radial : Q → (Fin 3 → ℝ) → J → ℝ) (E : ζ → c → ℝ) (x₀ : c → ℝ) (x₁ x₂ : Λ → c → ℝ)
    (x₃ : σ → c → ℝ) (θ : Layer₁ D ζ c J) (u : Q) (G : Atoms ζ) :
    states₁ D radial E (scale₁ D x₀ x₁ x₂ x₃ θ) u G = states₁ D radial E θ u G := by
  funext i a m
  refine congrArg (· + _) ?_
  rw [messages₁_scale]
  refine (congrArg (· ᵥ* _)
    (congrFun (products_scale D a x₂ (x₃ a) (θ.2.2.1 a) (G.element i) _) m)).trans ?_
  exact vecMul_inv_mul_row (fun k => Real.exp_pos (x₃ a k)) _ _

omit [Fintype ζ] [Fintype σ] in
/-- The messages of layer 2 get the factors `exp x₆`. -/
private theorem messages₂_scale (D : Design Λ σ π) [DecidableEq Λ]
    (radial : Q → (Fin 3 → ℝ) → J → ℝ) (x₄ : σ → c → ℝ) (x₅ : π → c → ℝ) (x₆ : Λ → c → ℝ)
    (x₇ : c → ℝ) (θ : Layer₂ D ζ c J) (u : Q) (G : Atoms ζ)
    (h : Fin G.n → (a : σ) → D.N a → c → ℝ) (i : Fin G.n) :
    messages₂ D radial (scale₂ D x₄ x₅ x₆ x₇ θ) u G h i
      = fun l m k => Real.exp (x₆ l k) * messages₂ D radial θ u G h i l m k := by
  funext l m
  have h1 : ∀ y : {p // D.dst p = l} → c → ℝ, (fun k => Real.exp (x₆ l k) * (∑ p, y p) k)
      = ∑ p, fun k => Real.exp (x₆ l k) * y p k := fun y => by
    funext k
    simp only [Finset.sum_apply, Finset.mul_sum]
  refine Eq.trans ?_ (h1 _).symm
  refine Finset.sum_congr rfl fun ⟨p, hp⟩ _ => ?_
  subst hp
  refine Eq.trans ?_ (vecMul_scale (x₅ p) (x₆ (D.dst p)) _ (θ.2.1 p).2)
  refine congrArg (· ᵥ* _) (funext fun k => ?_)
  simp only [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : (fun m' => (h j (D.src p) m' ᵥ* of ((scale₂ D x₄ x₅ x₆ x₇ θ).1 (D.src p))) k)
      = Real.exp (x₄ (D.src p) k) • fun m' => (h j (D.src p) m' ᵥ* of (θ.1 (D.src p))) k := by
    funext m'
    simp only [scale₂, vecMul_mul_col, Pi.smul_apply, smul_eq_mul]
  rw [h2, map_smul]
  simp only [scale₂, vecMul_mul_col, Real.exp_sub, Pi.smul_apply, smul_eq_mul, cast_eq]
  have := (Real.exp_pos (x₄ (D.src p) k)).ne'
  field_simp

/-- The factors of the channels, in the order of the network. -/
private abbrev MaceFactors (Λ σ π c : Type) : Type :=
  (c → ℝ) × (Λ → c → ℝ) × (Λ → c → ℝ) × (σ → c → ℝ) × (σ → c → ℝ) × (π → c → ℝ) × (Λ → c → ℝ) ×
    (c → ℝ)

/-- The parameters with these factors. -/
private noncomputable def maceScale (D : Design Λ σ π) (θ : MaceParams D ζ c q J Q)
    (x : MaceFactors Λ σ π c) : MaceParams D ζ c q J Q :=
  (θ.1, (scale₁ D x.1 x.2.1 x.2.2.1 x.2.2.2.1 θ.2.1.1,
    scale₂ D x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 θ.2.1.2), θ.2.2)

omit [Fintype ζ] [Fintype σ] in
/-- **The factors keep the energies.** -/
private theorem mace_maceScale (D : Design Λ σ π) [∀ a, Fintype (D.η a)] [DecidableEq σ]
    [DecidableEq Λ] (radial₁ radial₂ : Q → (Fin 3 → ℝ) → J → ℝ) (θ : MaceParams D ζ c q J Q)
    (x : MaceFactors Λ σ π c) :
    mace D radial₁ radial₂ (maceScale D θ x) = mace D radial₁ radial₂ θ := by
  obtain ⟨E, ⟨L₁, L₂⟩, ⟨r, R, v⟩, u⟩ := θ
  obtain ⟨x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ := x
  funext G
  have h1 : products D D.o (scale₂ D x₄ x₅ x₆ x₇ L₂).2.2.1 (G.element G.atom)
      (messages₂ D radial₂ (scale₂ D x₄ x₅ x₆ x₇ L₂) u G (states₁ D radial₁ E L₁ u G) G.atom) D.i₀
        ᵥ* of (scale₂ D x₄ x₅ x₆ x₇ L₂).2.2.2.1
      = products D D.o L₂.2.2.1 (G.element G.atom)
        (messages₂ D radial₂ L₂ u G (states₁ D radial₁ E L₁ u G) G.atom) D.i₀ ᵥ* of L₂.2.2.2.1 := by
    rw [messages₂_scale]
    refine (congrArg (· ᵥ* _)
      (congrFun (products_scale D D.o x₆ x₇ L₂.2.2.1 (G.element G.atom) _) D.i₀)).trans ?_
    exact vecMul_inv_mul_row (fun k => Real.exp_pos (x₇ k)) _ _
  simp only [mace, maceScale, states₁_scale]
  rw [h1]
  rfl

section
variable [DecidableEq c]

/-- What the proof needs of the weights. It holds for almost all weights. -/
private structure Generic [DecidableEq q] (D : Design Λ σ π) {n : σ → ℕ}
    (g : (a : σ) → (D.η a → ℝ) →ₗ[ℝ] (Fin (n a) → ℝ)) (θ : MaceParams D ζ c q J Q) : Prop where
  E : ∀ z, ∃ x, θ.1 z ⬝ᵥ x = 1
  U₁ : (of θ.2.1.1.1).det ≠ 0
  U₂ : ∀ a, (of (θ.2.1.2.1 a)).det ≠ 0
  EU₁ : ∀ k, ∃ z, (of θ.1 * of θ.2.1.1.1) z k ≠ 0
  Q₁ : ∀ l k, ∃ j, (θ.2.1.1.2.1 l).1 j k ≠ 0
  W₁ : ∀ l k, ∃ i, (θ.2.1.1.2.1 l).2 i k ≠ 0
  w₁ : ∀ a k, ∃ z i, g a (fun e => θ.2.1.1.2.2.1 a e z k) i ≠ 0
  M₁ : ∀ a k, ∃ i, (of (θ.2.1.1.2.2.2.1 a) * of (θ.2.1.2.1 a)) i k ≠ 0
  Q₂ : ∀ p k, ∃ j, (θ.2.1.2.2.1 p).1 j k ≠ 0
  W₂ : ∀ p k, ∃ i, (θ.2.1.2.2.1 p).2 i k ≠ 0
  w₂ : ∀ k, ∃ z i, g D.o (fun e => θ.2.1.2.2.2.1 e z k) i ≠ 0
  R : ∃ N : Matrix q c ℝ, N * of θ.2.2.1.2.1 = 1

/-- If the numbers stay the same to first order, the factor `exp (t x)` of a number that is not
zero has the rate `x = 0`. -/
private theorem rate_eq_zero {f : ℝ → ℝ} {x y : ℝ} (hf : HasDerivAt f 0 0)
    (h : ∀ t, f t = Real.exp (t * x) * y) (hy : y ≠ 0) : x = 0 := by
  rw [funext h] at hf
  exact (mul_eq_zero.1 (((hasDerivAt_exp_mul x).mul_const y).unique hf)).resolve_right hy

omit [DecidableEq c] in
/-- The parameters are differentiable in the factors. -/
private theorem differentiable_maceScale [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (D : Design Λ σ π) [∀ a, Fintype (D.η a)] (θ : MaceParams D ζ c q J Q) :
    Differentiable ℝ (maceScale D θ) := by
  have h1 : Differentiable ℝ fun x : MaceFactors Λ σ π c =>
      scale₁ D x.1 x.2.1 x.2.2.1 x.2.2.2.1 θ.2.1.1 := by
    simp only [scale₁, ← Real.exp_neg]
    fun_prop
  have h2 : Differentiable ℝ fun x : MaceFactors Λ σ π c =>
      scale₂ D x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 θ.2.1.2 := by
    simp only [scale₂, ← Real.exp_neg]
    fun_prop
  exact (differentiable_const _).prodMk ((h1.prodMk h2).prodMk (differentiable_const _))

/-- **The factors change the numbers:** one after the other, in the order of the network, all rates
are zero if the numbers stay the same to first order. -/
private theorem eq_zero_of_hasDerivAt [DecidableEq q] (D : Design Λ σ π)
    (hdst : ∀ l, ∃ p, D.dst p = l) {n : σ → ℕ}
    {g : (a : σ) → (D.η a → ℝ) →ₗ[ℝ] (Fin (n a) → ℝ)} {θ : MaceParams D ζ c q J Q}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (hθ : Generic D g θ) (x : MaceFactors Λ σ π c)
    (h : HasDerivAt (fun t : ℝ => maceNumbers D g (maceScale D θ (t • x))) 0 0) : x = 0 := by
  have hfst : ∀ {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
      [NormedSpace ℝ W] {f : ℝ → V × W}, HasDerivAt f 0 0 → HasDerivAt (fun t => (f t).1) 0 0 :=
    fun {V W} _ _ _ _ {f} h =>
      ((ContinuousLinearMap.fst ℝ V W).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).congr_deriv rfl
  have hsnd : ∀ {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
      [NormedSpace ℝ W] {f : ℝ → V × W}, HasDerivAt f 0 0 → HasDerivAt (fun t => (f t).2) 0 0 :=
    fun {V W} _ _ _ _ {f} h =>
      ((ContinuousLinearMap.snd ℝ V W).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).congr_deriv rfl
  have hg : ∀ (a : σ) (w : D.η a → ℝ) (s : ℝ) i, g a (fun e => s * w e) i = s * g a w i :=
    fun a w s i => congrFun ((g a).map_smul s w) i
  obtain ⟨x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇⟩ := x
  have hL₁ := hfst (hsnd h)
  have hL₂ := hfst (hsnd (hsnd h))
  have h0 : x₀ = 0 := funext fun k => by
    obtain ⟨z, hz⟩ := hθ.EU₁ k
    exact rate_eq_zero (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hfst h) z) k)
      (fun t => congrFun (vecMul_mul_col (θ.1 z) _ θ.2.1.1.1) k) hz
  subst h0
  have h1 : x₁ = 0 := funext fun l => funext fun k => by
    obtain ⟨j, hj⟩ := hθ.Q₁ l k
    refine rate_eq_zero (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hfst (hasDerivAt_pi.1 (hfst hL₁) l)) j)
      k) (fun t => ?_) hj
    simp [maceNumbers, maceScale, scale₁]
  subst h1
  have h2 : x₂ = 0 := funext fun l => funext fun k => by
    obtain ⟨i, hi⟩ := hθ.W₁ l k
    refine rate_eq_zero (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hsnd (hasDerivAt_pi.1 (hfst hL₁) l)) i)
      k) (fun t => ?_) hi
    simp [maceNumbers, maceScale, scale₁]
  subst h2
  have h3 : x₃ = 0 := funext fun a => funext fun k => by
    obtain ⟨z, i, hi⟩ := hθ.w₁ a k
    refine rate_eq_zero (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1
      (hfst (hsnd hL₁)) a) z) k) i) (fun t => ?_) hi
    simp [maceNumbers, maceScale, scale₁, hg]
  subst h3
  have h4 : x₄ = 0 := funext fun a => funext fun k => by
    obtain ⟨i, hi⟩ := hθ.M₁ a k
    refine rate_eq_zero (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1
      (hfst (hsnd (hsnd hL₁))) a) i) k) (fun t => ?_) hi
    simp [maceNumbers, maceScale, scale₁, scale₂, Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
  subst h4
  have h5 : x₅ = 0 := funext fun p => funext fun k => by
    obtain ⟨j, hj⟩ := hθ.Q₂ p k
    refine rate_eq_zero (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hfst (hasDerivAt_pi.1 (hfst hL₂) p)) j)
      k) (fun t => ?_) hj
    simp [maceNumbers, maceScale, scale₂]
  subst h5
  have h6 : x₆ = 0 := funext fun l => funext fun k => by
    obtain ⟨p, rfl⟩ := hdst l
    obtain ⟨i, hi⟩ := hθ.W₂ p k
    refine rate_eq_zero (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hsnd (hasDerivAt_pi.1 (hfst hL₂) p)) i)
      k) (fun t => ?_) hi
    simp [maceNumbers, maceScale, scale₂]
  subst h6
  have h7 : x₇ = 0 := funext fun k => by
    obtain ⟨z, i, hi⟩ := hθ.w₂ k
    refine rate_eq_zero (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1
      (hfst (hsnd hL₂)) z) k) i) (fun t => ?_) hi
    simp [maceNumbers, maceScale, scale₂, hg]
  subst h7
  rfl

/-- The numbers are smooth near weights with an invertible `U₂^o`. -/
private theorem contDiffAt_maceNumbers [NormedAddCommGroup Q] [NormedSpace ℝ Q] (D : Design Λ σ π)
    [∀ a, Fintype (D.η a)] {n : σ → ℕ} (g : (a : σ) → (D.η a → ℝ) →ₗ[ℝ] (Fin (n a) → ℝ))
    {θ : MaceParams D ζ c q J Q} (hU : (of (θ.2.1.2.1 D.o)).det ≠ 0) :
    ContDiffAt ℝ 1 (maceNumbers D g) θ := by
  have hU' : ∀ i j, ContDiffAt ℝ 1
      (fun θ : MaceParams D ζ c q J Q => (of (θ.2.1.2.1 D.o))⁻¹ i j) θ :=
    contDiffAt_inv_apply (fun i j => by simp only [of_apply]; fun_prop) hU
  have hg : ∀ a, ContDiff ℝ 1 (g a) := fun a => (LinearMap.toContinuousLinearMap (g a)).contDiff
  have h1 : ∀ a i j, ContDiffAt ℝ 1
    (fun θ : MaceParams D ζ c q J Q => of (θ.2.1.2.1 a) i j) θ := by simp only [of_apply]; fun_prop
  have h2 : ∀ i j, ContDiffAt ℝ 1
    (fun θ : MaceParams D ζ c q J Q => of θ.2.2.1.2.1 i j) θ := by simp only [of_apply]; fun_prop
  have h3 : ∀ z k, ContDiffAt ℝ 1
      (fun θ : MaceParams D ζ c q J Q => (θ.1 z ᵥ* of θ.2.1.1.1) k) θ := fun z =>
    contDiffAt_vecMul_apply (by fun_prop) (by simp only [of_apply]; fun_prop)
  have h4 : ∀ a i j, ContDiffAt ℝ 1 (fun θ : MaceParams D ζ c q J Q =>
      (of (θ.2.1.1.2.2.2.1 a) * of (θ.2.1.2.1 a)) i j) θ := fun a =>
    contDiffAt_mul_apply (by simp only [of_apply]; fun_prop) (h1 a)
  have h5 : ∀ z k, ContDiffAt ℝ 1 (fun θ : MaceParams D ζ c q J Q =>
      ((θ.1 z ᵥ* of (θ.2.1.1.2.2.2.2 z)) ᵥ* of (θ.2.1.2.1 D.o)) k) θ := fun z =>
    contDiffAt_vecMul_apply (contDiffAt_vecMul_apply (by fun_prop)
      (by simp only [of_apply]; fun_prop)) (h1 D.o)
  have h6 : ∀ i j, ContDiffAt ℝ 1 (fun θ : MaceParams D ζ c q J Q =>
      (of θ.2.1.2.2.2.2.1 * of θ.2.2.1.2.1) i j) θ :=
    contDiffAt_mul_apply (by simp only [of_apply]; fun_prop) h2
  have h7 : ∀ z i j, ContDiffAt ℝ 1 (fun θ : MaceParams D ζ c q J Q => ((of (θ.2.1.2.1 D.o))⁻¹
      * (of (θ.2.1.2.2.2.2.2 z) * of θ.2.2.1.2.1)) i j) θ := fun z =>
    contDiffAt_mul_apply hU' (contDiffAt_mul_apply (by simp only [of_apply]; fun_prop) h2)
  have h8 : ∀ i, ContDiffAt ℝ 1 (fun θ : MaceParams D ζ c q J Q =>
      ((of (θ.2.1.2.1 D.o))⁻¹ *ᵥ θ.2.2.1.1) i) θ := fun i => by
    simp only [mulVec, dotProduct]
    exact .sum fun k _ => (hU' i k).mul (by fun_prop)
  have h9 : ∀ a z k, ContDiffAt ℝ 1 (fun θ : MaceParams D ζ c q J Q =>
      g a fun e => θ.2.1.1.2.2.1 a e z k) θ := fun a z k =>
    (hg a).contDiffAt.comp θ (by fun_prop)
  have h10 : ∀ z k, ContDiffAt ℝ 1 (fun θ : MaceParams D ζ c q J Q =>
      g D.o fun e => θ.2.1.2.2.2.1 e z k) θ := fun z k =>
    (hg D.o).contDiffAt.comp θ (by fun_prop)
  have h11 : ContDiffAt ℝ 1 (fun θ : MaceParams D ζ c q J Q => θ.2.1.1.2.1) θ := by fun_prop
  have h12 : ContDiffAt ℝ 1 (fun θ : MaceParams D ζ c q J Q => θ.2.1.2.2.1) θ := by fun_prop
  have h13 : ContDiffAt ℝ 1 (fun θ : MaceParams D ζ c q J Q => θ.2.2.1.2.2) θ := by fun_prop
  have h14 : ContDiffAt ℝ 1 (fun θ : MaceParams D ζ c q J Q => θ.2.2.2) θ := by fun_prop
  exact .prodMk (contDiffAt_pi.2 fun z => contDiffAt_pi.2 (h3 z))
    (.prodMk (.prodMk h11 (.prodMk (contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun z =>
        contDiffAt_pi.2 (h9 a z)) (.prodMk (contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun i =>
          contDiffAt_pi.2 (h4 a i)) (contDiffAt_pi.2 fun z => contDiffAt_pi.2 (h5 z)))))
      (.prodMk (.prodMk h12 (.prodMk (contDiffAt_pi.2 fun z => contDiffAt_pi.2 (h10 z))
        (.prodMk (contDiffAt_pi.2 fun i => contDiffAt_pi.2 (h6 i)) (contDiffAt_pi.2 fun z =>
          contDiffAt_pi.2 fun i => contDiffAt_pi.2 (h7 z i)))))
        (.prodMk (.prodMk (contDiffAt_pi.2 h8) h13) h14)))

omit [Fintype ζ] [Fintype J] [Fintype σ] [Fintype π] in
/-- **The numbers can be changed freely:** for every `β` there is a direction in which they change
at the rate `β`. -/
private theorem exists_direction [DecidableEq q] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (D : Design Λ σ π) {n : σ → ℕ} {g : (a : σ) → (D.η a → ℝ) →ₗ[ℝ] (Fin (n a) → ℝ)}
    (hg : ∀ a, Function.Surjective (g a)) {θ : MaceParams D ζ c q J Q} (hθ : Generic D g θ)
    (β : MaceNumbers D n ζ c q J Q) :
    ∃ η κ, ∀ t : ℝ, maceNumbers D g (θ + t • η) = maceNumbers D g θ + t • β + t ^ 2 • κ := by
  obtain ⟨βE, ⟨βP₁, βw₁, βM₁, βS₁⟩, ⟨βP₂, βw₂, βM₂, βS₂⟩, ⟨βr, βv⟩, βu⟩ := β
  choose x hx using hθ.E
  obtain ⟨N, hN⟩ := hθ.R
  have hU₁ := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hθ.U₁)
  have hU₂ := fun a => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hθ.U₂ a))
  choose w₁' hw₁' using fun a z k => hg a (βw₁ a z k)
  choose w₂' hw₂' using fun z k => hg D.o (βw₂ z k)
  obtain ⟨E, ⟨⟨U₁, P₁, w₁, M₁, S₁⟩, ⟨U₂, P₂, w₂, M₂, S₂⟩⟩, ⟨r, R, v⟩, u⟩ := θ
  let E' : ζ → c → ℝ := fun z => βE z ᵥ* (of U₁)⁻¹
  let S₁' : ζ → c → c → ℝ := fun z i j =>
    vecMulVec (x z) (βS₁ z ᵥ* (of (U₂ D.o))⁻¹ - E' z ᵥ* of (S₁ z)) i j
  refine ⟨(E', ((0, βP₁, fun a e z k => w₁' a z k e, fun a i j => (of (βM₁ a) * (of (U₂ a))⁻¹) i j,
      S₁'), (0, βP₂, fun e z k => w₂' z k e, fun i j => (of βM₂ * N) i j,
      fun z i j => (of (U₂ D.o) * of (βS₂ z) * N) i j)), (of (U₂ D.o) *ᵥ βr, 0, βv), βu),
    (0, (0, 0, 0, fun z => (E' z ᵥ* of (S₁' z)) ᵥ* of (U₂ D.o)), 0, 0, 0), fun t => ?_⟩
  have h1 : ∀ z, (E z + t • E' z) ᵥ* of U₁ = E z ᵥ* of U₁ + t • βE z := fun z => by
    rw [add_vecMul, smul_vecMul, vecMul_vecMul, hU₁, vecMul_one]
  have h3 : ∀ a z k, g a (fun e => w₁ a e z k + t * w₁' a z k e)
      = g a (fun e => w₁ a e z k) + t • βw₁ a z k := fun a z k => by
    rw [← hw₁', ← map_smul, ← map_add]
    rfl
  have h4 : ∀ a, (of (M₁ a) + t • (of (βM₁ a) * (of (U₂ a))⁻¹)) * of (U₂ a)
      = of (M₁ a) * of (U₂ a) + t • of (βM₁ a) := fun a => by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hU₂, Matrix.mul_one]
  have h5 : ∀ z, ((E z + t • E' z) ᵥ* (of (S₁ z) + t • of (S₁' z))) ᵥ* of (U₂ D.o)
      = (E z ᵥ* of (S₁ z)) ᵥ* of (U₂ D.o) + t • βS₁ z
        + t ^ 2 • ((E' z ᵥ* of (S₁' z)) ᵥ* of (U₂ D.o)) := fun z => by
    have h6 : E z ᵥ* of (S₁' z) = βS₁ z ᵥ* (of (U₂ D.o))⁻¹ - E' z ᵥ* of (S₁ z) := by
      have h7 : (of (S₁' z) : Matrix c c ℝ)
        = vecMulVec (x z) (βS₁ z ᵥ* (of (U₂ D.o))⁻¹ - E' z ᵥ* of (S₁ z)) := rfl
      rw [h7, vecMul_vecMulVec, hx, one_smul]
    have h8 : (βS₁ z ᵥ* (of (U₂ D.o))⁻¹) ᵥ* of (U₂ D.o) = βS₁ z := by
      rw [vecMul_vecMul, hU₂, vecMul_one]
    simp only [vecMul_add, add_vecMul, vecMul_smul, smul_vecMul, h6, sub_vecMul, h8]
    module
  have h7 : ∀ z k, g D.o (fun e => w₂ e z k + t * w₂' z k e)
      = g D.o (fun e => w₂ e z k) + t • βw₂ z k := fun z k => by
    rw [← hw₂', ← map_smul, ← map_add]
    rfl
  have h8 : (of M₂ + t • (of βM₂ * N)) * of R = of M₂ * of R + t • of βM₂ := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hN, Matrix.mul_one]
  have h9 : ∀ z, (of (U₂ D.o))⁻¹ * ((of (S₂ z) + t • (of (U₂ D.o) * of (βS₂ z) * N)) * of R)
      = (of (U₂ D.o))⁻¹ * (of (S₂ z) * of R) + t • of (βS₂ z) := fun z => by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc _ N, hN, Matrix.mul_one, Matrix.mul_add,
      Matrix.mul_smul, ← Matrix.mul_assoc _ (of (U₂ D.o)), hU₂, Matrix.one_mul]
  have h10 : (of (U₂ D.o))⁻¹ *ᵥ (r + t • (of (U₂ D.o) *ᵥ βr)) = (of (U₂ D.o))⁻¹ *ᵥ r + t • βr := by
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, hU₂, one_mulVec]
  have h0 : ∀ {V : Type} [AddCommGroup V] {y z : V} (_ : y = z), y = z + 0 := fun h => by
    rw [h, add_zero]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
  exact congrArg₂ Prod.mk (h0 (funext h1)) (congrArg₂ Prod.mk
    (congrArg₂ Prod.mk (h0 rfl) (congrArg₂ Prod.mk
      (h0 (funext fun a => funext fun z => funext (h3 a z)))
      (congrArg₂ Prod.mk (h0 (funext h4)) (funext h5))))
    (congrArg₂ Prod.mk (congrArg₂ Prod.mk (h0 rfl) (congrArg₂ Prod.mk
      (h0 (funext fun z => funext (h7 z))) (congrArg₂ Prod.mk (h0 h8) (h0 (funext h9)))))
      (congrArg₂ Prod.mk (congrArg₂ Prod.mk (h0 h10) (h0 rfl)) (h0 rfl))))

end

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [MeasureSpace Q]
  [HaarVolume Q]

omit [MeasureSpace Q] [HaarVolume Q] in
/-- The number of parameters. -/
private theorem finrank_maceParams (D : Design Λ σ π) [∀ a, Fintype (D.η a)] :
    Module.finrank ℝ (MaceParams D ζ c q J Q)
      = Fintype.card ζ * Fintype.card c + ((Fintype.card c ^ 2
        + (Fintype.card Λ * (Fintype.card J * Fintype.card c + Fintype.card c ^ 2)
          + ((∑ a, Fintype.card (D.η a)) * (Fintype.card ζ * Fintype.card c)
            + (Fintype.card σ * Fintype.card c ^ 2 + Fintype.card ζ * Fintype.card c ^ 2)))
        + (Fintype.card σ * Fintype.card c ^ 2
          + (Fintype.card π * (Fintype.card J * Fintype.card c + Fintype.card c ^ 2)
            + (Fintype.card (D.η D.o) * (Fintype.card ζ * Fintype.card c)
              + (Fintype.card c ^ 2 + Fintype.card ζ * Fintype.card c ^ 2)))))
        + (Fintype.card c + (Fintype.card c * Fintype.card q + Fintype.card q)
          + Module.finrank ℝ Q)) := by
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, ← Finset.sum_mul, pow_two]

/-- **Almost all weights are generic.** -/
private theorem ae_generic [DecidableEq c] [DecidableEq q] (D : Design Λ σ π)
    [∀ a, Fintype (D.η a)] [Nonempty c] [Nonempty J] [Nonempty ζ]
    (hq : Fintype.card q ≤ Fintype.card c)
    (hne : ∀ a, ∃ e, D.product a e ≠ 0) {n : σ → ℕ}
    (g : (a : σ) → (D.η a → ℝ) →ₗ[ℝ] (Fin (n a) → ℝ))
    (hg : ∀ a w, g a w = 0 ↔ ∑ e, w e • D.product a e = 0) :
    ∀ᵐ θ : MaceParams D ζ c q J Q, Generic D g θ := by
  have := fun a => Classical.decEq (D.η a)
  obtain ⟨z₀⟩ := ‹Nonempty ζ›
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨k₀⟩ := ‹Nonempty c›
  obtain ⟨f⟩ : Nonempty (q ↪ c) := Function.Embedding.nonempty_of_card_le hq
  choose e₀ he₀ using hne
  -- a product that is not zero gives a combination that is not zero
  have hw : ∀ a, ∃ i, g a (Pi.single (e₀ a) 1) i ≠ 0 := fun a => by
    refine Function.ne_iff.1 fun h => he₀ a ?_
    have h1 := (hg a _).1 h
    rwa [Fintype.sum_eq_single (e₀ a) fun e he => by rw [Pi.single_eq_of_ne he, zero_smul],
      Pi.single_eq_same, one_smul] at h1
  choose i₀ hi₀ using hw
  -- weights for which everything holds
  let p₀ : MaceParams D ζ c q J Q :=
    (fun _ _ => 1, (((1 : Matrix c c ℝ), fun _ => (fun _ _ => 1, fun _ _ => 1),
        fun a e _ _ => (Pi.single (e₀ a) 1 : D.η a → ℝ) e, fun _ _ _ => 1, 0),
      (fun _ => (1 : Matrix c c ℝ), fun _ => (fun _ _ => 1, fun _ _ => 1),
        fun e _ _ => (Pi.single (e₀ D.o) 1 : D.η D.o → ℝ) e, 0, 0)),
      (0, fun i j => if i = f j then 1 else 0, 0), 0)
  have h1 : ∀ᵐ θ : MaceParams D ζ c q J Q, ∀ z, θ.1 z k₀ ≠ 0 := ae_all_iff.2 fun z =>
    ae_volume_apply_ne_zero (p₀ := p₀)
      { toFun := fun θ : MaceParams D ζ c q J Q => θ.1 z k₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } one_ne_zero
  have h2 : ∀ᵐ θ : MaceParams D ζ c q J Q, (of θ.2.1.1.1).det ≠ 0 :=
    ae_volume_det_ne_zero (p₀ := p₀)
      { toFun := fun θ : MaceParams D ζ c q J Q => of θ.2.1.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } (det_one.trans_ne one_ne_zero)
  have h3 : ∀ᵐ θ : MaceParams D ζ c q J Q, ∀ a, (of (θ.2.1.2.1 a)).det ≠ 0 :=
    ae_all_iff.2 fun a => ae_volume_det_ne_zero (p₀ := p₀)
      { toFun := fun θ : MaceParams D ζ c q J Q => of (θ.2.1.2.1 a)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } (det_one.trans_ne one_ne_zero)
  have h4 : ∀ᵐ θ : MaceParams D ζ c q J Q, ∀ k, (of θ.1 * of θ.2.1.1.1) z₀ k ≠ 0 :=
    ae_all_iff.2 fun k => ae_volume_mul_apply_ne_zero (p₀ := p₀)
      { toFun := fun θ : MaceParams D ζ c q J Q => of θ.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      { toFun := fun θ : MaceParams D ζ c q J Q => of θ.2.1.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } z₀ k
      ((congrFun (congrFun (Matrix.mul_one (of fun (_ : ζ) (_ : c) => (1 : ℝ))) z₀) k).trans_ne
        one_ne_zero)
  have h5 : ∀ᵐ θ : MaceParams D ζ c q J Q, ∀ l k, (θ.2.1.1.2.1 l).1 j₀ k ≠ 0 :=
    ae_all_iff.2 fun l => ae_all_iff.2 fun k => ae_volume_apply_ne_zero (p₀ := p₀)
      { toFun := fun θ : MaceParams D ζ c q J Q => (θ.2.1.1.2.1 l).1 j₀ k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } one_ne_zero
  have h6 : ∀ᵐ θ : MaceParams D ζ c q J Q, ∀ l k, (θ.2.1.1.2.1 l).2 k₀ k ≠ 0 :=
    ae_all_iff.2 fun l => ae_all_iff.2 fun k => ae_volume_apply_ne_zero (p₀ := p₀)
      { toFun := fun θ : MaceParams D ζ c q J Q => (θ.2.1.1.2.1 l).2 k₀ k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } one_ne_zero
  have h7 : ∀ᵐ θ : MaceParams D ζ c q J Q, ∀ a k,
      g a (fun e => θ.2.1.1.2.2.1 a e z₀ k) (i₀ a) ≠ 0 :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun k => ae_volume_apply_ne_zero (p₀ := p₀)
      (LinearMap.proj (i₀ a) ∘ₗ g a ∘ₗ
        { toFun := fun θ : MaceParams D ζ c q J Q => fun e => θ.2.1.1.2.2.1 a e z₀ k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }) (hi₀ a)
  have h8 : ∀ᵐ θ : MaceParams D ζ c q J Q, ∀ a k,
      (of (θ.2.1.1.2.2.2.1 a) * of (θ.2.1.2.1 a)) k₀ k ≠ 0 :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun k => ae_volume_mul_apply_ne_zero (p₀ := p₀)
      { toFun := fun θ : MaceParams D ζ c q J Q => of (θ.2.1.1.2.2.2.1 a)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      { toFun := fun θ : MaceParams D ζ c q J Q => of (θ.2.1.2.1 a)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } k₀ k
      ((congrFun (congrFun (Matrix.mul_one (of fun (_ : c) (_ : c) => (1 : ℝ))) k₀) k).trans_ne
        one_ne_zero)
  have h9 : ∀ᵐ θ : MaceParams D ζ c q J Q, ∀ p k, (θ.2.1.2.2.1 p).1 j₀ k ≠ 0 :=
    ae_all_iff.2 fun p => ae_all_iff.2 fun k => ae_volume_apply_ne_zero (p₀ := p₀)
      { toFun := fun θ : MaceParams D ζ c q J Q => (θ.2.1.2.2.1 p).1 j₀ k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } one_ne_zero
  have h10 : ∀ᵐ θ : MaceParams D ζ c q J Q, ∀ p k, (θ.2.1.2.2.1 p).2 k₀ k ≠ 0 :=
    ae_all_iff.2 fun p => ae_all_iff.2 fun k => ae_volume_apply_ne_zero (p₀ := p₀)
      { toFun := fun θ : MaceParams D ζ c q J Q => (θ.2.1.2.2.1 p).2 k₀ k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } one_ne_zero
  have h11 : ∀ᵐ θ : MaceParams D ζ c q J Q, ∀ k,
      g D.o (fun e => θ.2.1.2.2.2.1 e z₀ k) (i₀ D.o) ≠ 0 :=
    ae_all_iff.2 fun k => ae_volume_apply_ne_zero (p₀ := p₀)
      (LinearMap.proj (i₀ D.o) ∘ₗ g D.o ∘ₗ
        { toFun := fun θ : MaceParams D ζ c q J Q => fun e => θ.2.1.2.2.2.1 e z₀ k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }) (hi₀ D.o)
  have h12 : ∀ᵐ θ : MaceParams D ζ c q J Q, ((of θ.2.2.1.2.1).submatrix f id).det ≠ 0 := by
    refine ae_volume_det_ne_zero (p₀ := p₀)
      { toFun := fun θ : MaceParams D ζ c q J Q => (of θ.2.2.1.2.1).submatrix f id
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } (Eq.trans_ne ?_ one_ne_zero)
    refine Eq.trans (congrArg det ?_) det_one
    ext i j
    change (if f i = f j then (1 : ℝ) else 0) = _
    simp [Matrix.one_apply]
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] with
    θ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  refine ⟨fun z => ⟨Pi.single k₀ (θ.1 z k₀)⁻¹, ?_⟩, h2, h3, fun k => ⟨z₀, h4 k⟩,
    fun l k => ⟨j₀, h5 l k⟩, fun l k => ⟨k₀, h6 l k⟩, fun a k => ⟨z₀, i₀ a, h7 a k⟩,
    fun a k => ⟨k₀, h8 a k⟩, fun p k => ⟨j₀, h9 p k⟩, fun p k => ⟨k₀, h10 p k⟩,
    fun k => ⟨z₀, i₀ D.o, h11 k⟩,
    ((of θ.2.2.1.2.1).submatrix f id)⁻¹ * (1 : Matrix c c ℝ).submatrix f id, ?_⟩
  · rw [dotProduct_single, mul_inv_cancel₀ (h1 z)]
  · have h13 : (1 : Matrix c c ℝ).submatrix f id * of θ.2.2.1.2.1
        = (of θ.2.2.1.2.1).submatrix f id := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    rw [Matrix.mul_assoc, h13, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h12)]

/-- **Theorem 1:** a lower bound for the number of redundant parameters of MACE, for almost all
weights. In every
output degree `a` at most `rank a` of the products are linearly independent, and not all of them are
zero. Every degree of the messages has a path in layer 2. The summands are the rows of Table 1: the
first skip, the last hidden state, the repeated products, the bases, and the factors. -/
theorem ae_funDim_mace (D : Design Λ σ π) [∀ a, Fintype (D.η a)] [DecidableEq σ] [DecidableEq Λ]
    [Nonempty c] [Nonempty q] [Nonempty J] [Nonempty ζ] (hq : Fintype.card q ≤ Fintype.card c)
    (rank : σ → ℕ)
    (hrank : ∀ a, Module.finrank ℝ (Submodule.span ℝ (Set.range (D.product a))) ≤ rank a)
    (hne : ∀ a, ∃ e, D.product a e ≠ 0) (hdst : ∀ l, ∃ p, D.dst p = l)
    (radial₁ radial₂ : Q → (Fin 3 → ℝ) → J → ℝ) :
    ∀ᵐ θ : MaceParams D ζ c q J Q, funDim (mace D radial₁ radial₂) θ
      + (Fintype.card ζ * Fintype.card c * (Fintype.card c - 1)
        + (Fintype.card ζ * Fintype.card c * (Fintype.card c - Fintype.card q)
          + Fintype.card c ^ 2)
        + Fintype.card ζ * Fintype.card c * (∑ a, (Fintype.card (D.η a) - rank a)
          + (Fintype.card (D.η D.o) - rank D.o))
        + (Fintype.card σ + 1) * Fintype.card c ^ 2
        + (3 * Fintype.card Λ + 2 * Fintype.card σ + Fintype.card π + 2) * Fintype.card c)
        ≤ Module.finrank ℝ (MaceParams D ζ c q J Q) := by
  classical
  choose g hgs hg using fun a => exists_combinations (D.product a)
  filter_upwards [ae_generic D hq hne g hg] with θ hθ
  -- near `θ` the matrix `U₂^o` is invertible, so that the numbers determine the energies
  have hU : ∀ᶠ θ' in 𝓝 θ, (of (θ'.2.1.2.1 D.o)).det ≠ 0 := by
    have hc : Continuous fun θ' : MaceParams D ζ c q J Q => (of (θ'.2.1.2.1 D.o)).det := by
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      simp only [of_apply]
      fun_prop
    exact hc.continuousAt.eventually_ne (hθ.U₂ D.o)
  have h := funDim_add_le_of_moves (contDiffAt_maceNumbers D g (hθ.U₂ D.o))
    (exists_direction D hgs hθ)
    (hU.mono fun θ' h' => mace_eq_of_numbers D radial₁ radial₂ hg h' (hθ.U₂ D.o))
    (Φ := maceScale D θ) (by simp [maceScale, scale₁, scale₂])
    (differentiable_maceScale D θ 0) (mace_maceScale D radial₁ radial₂ θ)
    (eq_zero_of_hasDerivAt D hdst hθ)
  -- the numbers
  have h1 : ∀ a, Fintype.card (D.η a) - rank a
      + Module.finrank ℝ (Submodule.span ℝ (Set.range (D.product a))) ≤ Fintype.card (D.η a) :=
    fun a => by
      have h2 := hrank a
      have h3 : Module.finrank ℝ (Submodule.span ℝ (Set.range (D.product a))) ≤ _ :=
        finrank_range_le_card (D.product a)
      omega
  have h2 := Nat.mul_le_mul_left (Fintype.card ζ * Fintype.card c)
    (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h1 a)
  have h3 := Nat.mul_le_mul_left (Fintype.card ζ * Fintype.card c) (h1 D.o)
  have h4 : Fintype.card c - 1 + 1 = Fintype.card c := Nat.sub_add_cancel Fintype.card_pos
  have h5 := Nat.sub_add_cancel hq
  rw [finrank_maceParams]
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fin, ← Finset.mul_sum] at h
  rw [Finset.sum_add_distrib] at h2
  generalize Fintype.card c - 1 = c' at h4 ⊢
  generalize Fintype.card c - Fintype.card q = d at h5 ⊢
  have h6 := congrArg (Fintype.card ζ * Fintype.card c * ·) h4
  have h7 := congrArg (Fintype.card ζ * Fintype.card c * ·) h5
  linarith

/-- **MACE-MP-0a small** has `3,847,696` parameters, of which at least `3,116,160` are redundant,
for almost all weights. The numbers of products and of independent ones are hypotheses,
from Table 2 and Lemma 3 of the paper, and `17,664` parameters belong to the networks of the
distance in front of their last matrices. -/
theorem mace_small (D : Design (Fin 4) (Fin 1) (Fin 4)) [∀ a, Fintype (D.η a)] (ho : D.o = 0)
    (h0 : Fintype.card (D.η 0) = 28)
    (r0 : Module.finrank ℝ (Submodule.span ℝ (Set.range (D.product 0))) ≤ 13)
    (hne : ∀ a, ∃ e, D.product a e ≠ 0) (hdst : ∀ l, ∃ p, D.dst p = l)
    (hQ : Module.finrank ℝ Q = 17664) (radial₁ radial₂ : Q → (Fin 3 → ℝ) → Fin 64 → ℝ) :
    Module.finrank ℝ (MaceParams D (Fin 89) (Fin 128) (Fin 16) (Fin 64) Q) = 3847696 ∧
      ∀ᵐ θ : MaceParams D (Fin 89) (Fin 128) (Fin 16) (Fin 64) Q,
        3116160 ≤ redundant (mace D radial₁ radial₂) θ := by
  have h : Module.finrank ℝ (MaceParams D (Fin 89) (Fin 128) (Fin 16) (Fin 64) Q) = 3847696 := by
    have ho' : Fintype.card (D.η D.o) = 28 := by rw [ho, h0]
    rw [finrank_maceParams, hQ, ho']
    simp only [Fintype.card_fin, Fin.sum_univ_one, h0]
    norm_num
  refine ⟨h, (ae_funDim_mace D (by simp) ![13] ?_ hne hdst radial₁ radial₂).mono fun θ hθ => ?_⟩
  · simpa [Fin.forall_fin_one] using r0
  · have ho' : Fintype.card (D.η D.o) - ![13] D.o = 15 := by simp [ho, h0]
    have hs : ∑ a, (Fintype.card (D.η a) - ![13] a) = 15 := by
      simp [h0]
    simp only [h, hs, ho', Fintype.card_fin] at hθ
    rw [redundant, h]
    omega

/-- **MACE-MP-0a medium** has `4,688,656` parameters, of which at least `3,612,032` are redundant,
for almost all weights. The numbers of products and of independent ones are hypotheses,
from Table 2 and Lemma 3 of the paper, and `17,664` parameters belong to the networks of the
distance in front of their last matrices. -/
theorem mace_medium (D : Design (Fin 4) (Fin 2) (Fin 10)) [∀ a, Fintype (D.η a)] (ho : D.o = 0)
    (h0 : Fintype.card (D.η 0) = 28)
    (r0 : Module.finrank ℝ (Submodule.span ℝ (Set.range (D.product 0))) ≤ 13)
    (h1 : Fintype.card (D.η 1) = 58)
    (r1 : Module.finrank ℝ (Submodule.span ℝ (Set.range (D.product 1))) ≤ 16)
    (hne : ∀ a, ∃ e, D.product a e ≠ 0) (hdst : ∀ l, ∃ p, D.dst p = l)
    (hQ : Module.finrank ℝ Q = 17664) (radial₁ radial₂ : Q → (Fin 3 → ℝ) → Fin 64 → ℝ) :
    Module.finrank ℝ (MaceParams D (Fin 89) (Fin 128) (Fin 16) (Fin 64) Q) = 4688656 ∧
      ∀ᵐ θ : MaceParams D (Fin 89) (Fin 128) (Fin 16) (Fin 64) Q,
        3612032 ≤ redundant (mace D radial₁ radial₂) θ := by
  have h : Module.finrank ℝ (MaceParams D (Fin 89) (Fin 128) (Fin 16) (Fin 64) Q) = 4688656 := by
    have ho' : Fintype.card (D.η D.o) = 28 := by rw [ho, h0]
    rw [finrank_maceParams, hQ, ho']
    simp only [Fintype.card_fin, Fin.sum_univ_two, h0, h1]
    norm_num
  refine ⟨h, (ae_funDim_mace D (by simp) ![13, 16] ?_ hne hdst radial₁ radial₂).mono fun θ hθ => ?_⟩
  · simpa [Fin.forall_fin_two] using ⟨r0, r1⟩
  · have ho' : Fintype.card (D.η D.o) - ![13, 16] D.o = 15 := by simp [ho, h0]
    have hs : ∑ a, (Fintype.card (D.η a) - ![13, 16] a) = 57 := by
      simp [Fin.sum_univ_two, h0, h1]
    simp only [h, hs, ho', Fintype.card_fin] at hθ
    rw [redundant, h]
    omega

/-- **MACE-MP-0a large** has `5,725,072` parameters, of which at least `4,233,344` are redundant,
for almost all weights. The numbers of products and of independent ones are hypotheses,
from Table 2 and Lemma 3 of the paper, and `17,664` parameters belong to the networks of the
distance in front of their last matrices. -/
theorem mace_large (D : Design (Fin 4) (Fin 3) (Fin 17)) [∀ a, Fintype (D.η a)] (ho : D.o = 0)
    (h0 : Fintype.card (D.η 0) = 28)
    (r0 : Module.finrank ℝ (Submodule.span ℝ (Set.range (D.product 0))) ≤ 13)
    (h1 : Fintype.card (D.η 1) = 58)
    (r1 : Module.finrank ℝ (Submodule.span ℝ (Set.range (D.product 1))) ≤ 16)
    (h2 : Fintype.card (D.η 2) = 73)
    (r2 : Module.finrank ℝ (Submodule.span ℝ (Set.range (D.product 2))) ≤ 20)
    (hne : ∀ a, ∃ e, D.product a e ≠ 0) (hdst : ∀ l, ∃ p, D.dst p = l)
    (hQ : Module.finrank ℝ Q = 17664) (radial₁ radial₂ : Q → (Fin 3 → ℝ) → Fin 64 → ℝ) :
    Module.finrank ℝ (MaceParams D (Fin 89) (Fin 128) (Fin 16) (Fin 64) Q) = 5725072 ∧
      ∀ᵐ θ : MaceParams D (Fin 89) (Fin 128) (Fin 16) (Fin 64) Q,
        4233344 ≤ redundant (mace D radial₁ radial₂) θ := by
  have h : Module.finrank ℝ (MaceParams D (Fin 89) (Fin 128) (Fin 16) (Fin 64) Q) = 5725072 := by
    have ho' : Fintype.card (D.η D.o) = 28 := by rw [ho, h0]
    rw [finrank_maceParams, hQ, ho']
    simp only [Fintype.card_fin, Fin.sum_univ_three, h0, h1, h2]
    norm_num
  refine ⟨h, (ae_funDim_mace D (by simp) ![13, 16, 20] ?_ hne hdst radial₁ radial₂).mono
    fun θ hθ => ?_⟩
  · simpa [Fin.forall_fin_succ] using ⟨r0, r1, r2⟩
  · have ho' : Fintype.card (D.η D.o) - ![13, 16, 20] D.o = 15 := by simp [ho, h0]
    have hs : ∑ a, (Fintype.card (D.η a) - ![13, 16, 20] a) = 110 := by
      simp [Fin.sum_univ_three, h0, h1, h2]
    simp only [h, hs, ho', Fintype.card_fin] at hθ
    rw [redundant, h]
    omega

end ForceFields
