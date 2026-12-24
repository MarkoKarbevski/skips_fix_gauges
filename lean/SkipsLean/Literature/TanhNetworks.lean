import SkipsLean.Imports

/-!
# Identifiability of `tanh` networks on acyclic graphs, a result from the literature

Paper (extended abstract): Appendix B, "Global form for `tanh` layers": "[Vlačić and Bölcskei,
Proposition 2] prove that two such `tanh` networks with the same function differ by permutations
and sign flips of their hidden units."

We rely on Proposition 2 of V. Vlačić and H. Bölcskei, *Affine Symmetries and Neural Network
Identifiability*, Advances in Mathematics 376 (2021), 107485, read in the arXiv version
2006.11727v2: "Let `V_in` be a nonempty finite set and `D ∈ ℕ`. Then `(𝒩_G^{V_in,D}, tanh)` and
`(𝒩_L^{V_in,D}, tanh)` are identifiable up to `∼_±`." It is formalized as `VlacicBolcskeiTanh`
below, for the class `𝒩_G`, and taken as a hypothesis by the theorems that use it. The notions,
with the numbers of that paper:

* Definition 3, a general feed-forward network: a directed acyclic graph with a nonzero weight at
  every edge, a bias at every node that is not an input node, and output scalars. The input nodes
  are the nodes without parents. `TanhNet I D U` has the input nodes `I`, the other nodes `U` and
  `D` outputs. The weight of the edge from a node to `u ∈ U` is an entry of `ω u`, and there is no
  edge where the entry is `0`; `lvl` shows that the graph is acyclic, and `parent` that no node in
  `U` is an input node.
* Definition 4, the output maps: `IsNodeMap` says that `φ` are the functions of the nodes (by the
  acyclic graph there is exactly one such `φ`), and `TanhNet.out` is the function of the network.
* Definition 5, non-degenerate: every node leads to an output node, and every output node has a
  nonzero output scalar. The output nodes are here the nodes with a nonzero output scalar.
* Lemma 1: a network is irreducible for `tanh` if and only if no two different nodes outside the
  input have the same parents and incoming weights and biases that agree up to one sign. "Regular"
  is irreducible and non-degenerate: `TanhNet.Regular`.
* Definition 7 and the relation `∼_±`: a bijection of the nodes that keeps the inputs, and signs
  `s_v`, such that the weights of the second network are `s_u ω_{uv} s_v`, the biases `s_v θ_v`,
  the output scalars `s_w λ_w`: `TanhNet.IsoUpToSigns`.
-/

namespace Skips

/-- A `tanh` network with the inputs `I`, the hidden nodes `U` and `D` outputs, on an acyclic
graph. -/
structure TanhNet (I : Type) (D : ℕ) (U : Type) where
  /-- the weight of the edge from an input to a hidden node, `0` if there is no edge -/
  ωIn : U → I → ℝ
  /-- the weight of the edge from the hidden node `v` to the hidden node `u`, `ω u v`, `0` if there
  is no edge -/
  ω : U → U → ℝ
  /-- the biases -/
  θ : U → ℝ
  /-- the constant terms of the outputs -/
  c : Fin D → ℝ
  /-- the output scalars -/
  out : U → Fin D → ℝ
  /-- a level for every node -/
  lvl : U → ℕ
  /-- the graph is acyclic: an edge goes from a lower to a higher level -/
  lt_of_edge : ∀ u v, ω u v ≠ 0 → lvl v < lvl u
  /-- a hidden node has a parent -/
  parent : ∀ u, (∃ i, ωIn u i ≠ 0) ∨ ∃ v, ω u v ≠ 0

namespace TanhNet

variable {I : Type} {D : ℕ} {U U' : Type} [Fintype I] [Fintype U] [Fintype U']

/-- The functions `φ u` of the hidden nodes: `φ_u(t) = tanh(∑_i ω_{ui} t_i + ∑_v ω_{uv} φ_v(t) +
θ_u)`. -/
def IsNodeMap (N : TanhNet I D U) (φ : U → (I → ℝ) → ℝ) : Prop :=
  ∀ u t, φ u t = Real.tanh (∑ i, N.ωIn u i * t i + ∑ v, N.ω u v * φ v t + N.θ u)

/-- The function of the network, from the functions `φ` of its hidden nodes. -/
def output (N : TanhNet I D U) (φ : U → (I → ℝ) → ℝ) (t : I → ℝ) (r : Fin D) : ℝ :=
  N.c r + ∑ w, N.out w r * φ w t

/-- Regular: every hidden node leads to a node with a nonzero output scalar, and no two hidden
nodes have incoming weights and biases that agree up to one sign. -/
def Regular (N : TanhNet I D U) : Prop :=
  (∀ u, ∃ w, Relation.ReflTransGen (fun v v' => N.ω v' v ≠ 0) u w ∧ ∃ r, N.out w r ≠ 0) ∧
    ∀ u₁ u₂, u₁ ≠ u₂ → ∀ s : ℝ, s = 1 ∨ s = -1 →
      ¬ ((∀ i, N.ωIn u₁ i = s * N.ωIn u₂ i) ∧ (∀ v, N.ω u₁ v = s * N.ω u₂ v) ∧ N.θ u₁ = s * N.θ u₂)

/-- Isomorphic up to sign changes: `N'` is `N` after a bijection `π` of the hidden nodes and the
sign flips `s`. -/
def IsoUpToSigns (N : TanhNet I D U) (N' : TanhNet I D U') : Prop :=
  ∃ (π : U ≃ U') (s : U → ℝ), (∀ u, s u = 1 ∨ s u = -1) ∧
    (∀ u i, N'.ωIn (π u) i = s u * N.ωIn u i) ∧ (∀ u v, N'.ω (π u) (π v) = s u * N.ω u v * s v) ∧
      (∀ u, N'.θ (π u) = s u * N.θ u) ∧ (∀ r, N'.c r = N.c r) ∧
        ∀ w r, N'.out (π w) r = s w * N.out w r

end TanhNet

/-- **Vlačić and Bölcskei, Proposition 2, as a proposition:** two regular `tanh` networks on
acyclic graphs with the same function are isomorphic up to sign changes. -/
def VlacicBolcskeiTanh : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (D : ℕ) (U U' : Type) [Fintype U] [Fintype U']
    (N : TanhNet I D U) (N' : TanhNet I D U') (φ : U → (I → ℝ) → ℝ) (φ' : U' → (I → ℝ) → ℝ),
    N.Regular → N'.Regular → N.IsNodeMap φ → N'.IsNodeMap φ' →
      (∀ t r, N.output φ t r = N'.output φ' t r) → N.IsoUpToSigns N'

end Skips
