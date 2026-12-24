import SkipsLean.TanhIdent.Clusters
import SkipsLean.Residual.TanhNetworks
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Any number of inputs

`TanhNet.Irreducible.eq_zero_of_forall`: in an irreducible `tanh` network on any acyclic graph
(`TanhNet`, `Residual/TanhNetworks.lean`), the functions of the hidden nodes, the coordinates of
the input and `1` are linearly independent. For one input this is `LineNet.eq_zero_of_forall_real`.
For more inputs put `t = x b` with a real number `x` and a vector `b`: the network with the weights
`∑_i ω_{ui} b_i` from the one input `x` is irreducible, and every node keeps a parent, for all `b`
outside finitely many hyperplanes.
-/

namespace Skips

namespace TanhNet

variable {I : Type} {D : ℕ} {U : Type} [Fintype I] [Fintype U]

/-- Irreducible for `tanh`: no two different hidden nodes have incoming weights and biases that
agree up to one sign. This is the form of Lemma 1 of V. Vlačić and H. Bölcskei, *Affine Symmetries
and Neural Network Identifiability* (arXiv 2006.11727v2). An edge that is not there has the weight
`0`, so the two nodes have the same parents. -/
def Irreducible (N : TanhNet I D U) : Prop :=
  ∀ u₁ u₂, u₁ ≠ u₂ → ∀ s : ℝ, s = 1 ∨ s = -1 →
    ¬((∀ i, N.ωIn u₁ i = s * N.ωIn u₂ i) ∧ (∀ v, N.ω u₁ v = s * N.ω u₂ v) ∧ N.θ u₁ = s * N.θ u₂)

omit [Fintype U] in
/-- Helper: some vector `b` has a nonzero product with each of finitely many nonzero vectors. -/
private theorem exists_forall_sum_ne_zero_ind {ι : Type*} [Finite ι] (v : ι → I → ℝ) :
    ∃ b : I → ℝ, ∀ k, v k ≠ 0 → ∑ i, v k i * b i ≠ 0 := by
  classical
  -- the product with `v k` as a linear map
  let f : {k // v k ≠ 0} → Module.Dual ℝ (I → ℝ) := fun k => ∑ i, v k i • LinearMap.proj i
  have h : ∀ k, ∃ x, f k x ≠ 0 := by
    intro k
    obtain ⟨i, hi⟩ := Function.ne_iff.1 k.2
    exact ⟨Pi.single i 1, by simpa [f, Pi.single_apply] using hi⟩
  obtain ⟨b, hb⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f h
  exact ⟨b, fun k hk => by simpa [f] using hb ⟨k, hk⟩⟩

/-- **On some line through `0` the network stays irreducible,** as a network with one input. -/
theorem Irreducible.exists_lineNet {N : TanhNet I D U} (hN : N.Irreducible) :
    ∃ (b : I → ℝ) (M : LineNet U), (∀ u, M.w u = ∑ i, N.ωIn u i * b i) ∧ M.ω = N.ω ∧ M.θ = N.θ := by
  -- `b` is not orthogonal to the nonzero vectors among `ωIn u` and `ωIn u₁ ± ωIn u₂`
  obtain ⟨b, hb⟩ := exists_forall_sum_ne_zero_ind (ι := U ⊕ U × U × ({1, -1} : Set ℝ))
    (Sum.elim N.ωIn fun p i => N.ωIn p.1 i - p.2.2 * N.ωIn p.2.1 i)
  refine ⟨b, ⟨fun u => ∑ i, N.ωIn u i * b i, N.ω, N.θ, N.lvl, N.lt_of_edge, fun u => ?_,
    fun u₁ u₂ hne s hs h => ?_⟩, fun _ => rfl, rfl, rfl⟩
  · -- a node keeps a parent
    refine (N.parent u).imp_left fun ⟨i, hi⟩ => ?_
    exact hb (Sum.inl u) fun h => hi (congrFun h i)
  · -- two nodes that agree up to the sign `s` on the line agree up to `s` in the network
    obtain ⟨h1, h2, h3⟩ := h
    refine hN u₁ u₂ hne s hs ⟨fun i => ?_, h2, h3⟩
    by_contra hi
    refine hb (Sum.inr (u₁, u₂, ⟨s, hs⟩)) (fun h => hi (sub_eq_zero.1 (congrFun h i))) ?_
    simp only [Sum.elim_inr, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    exact sub_eq_zero.2 h1

/-- **The functions of the hidden nodes of an irreducible network, the inputs and `1` are linearly
independent.** -/
theorem Irreducible.eq_zero_of_forall {N : TanhNet I D U} (hN : N.Irreducible)
    {φ : U → (I → ℝ) → ℝ} (hφ : N.IsNodeMap φ) {a : I → ℝ} {c : ℝ} {lam : U → ℝ}
    (h : ∀ t, ∑ i, a i * t i + ∑ v, lam v * φ v t + c = 0) :
    (∀ i, a i = 0) ∧ (∀ v, lam v = 0) ∧ c = 0 := by
  classical
  obtain ⟨b, M, hw, hω, hθ⟩ := hN.exists_lineNet
  -- on the line `x ↦ x b` the functions of the nodes are those of the network with one input
  have hM : M.IsRealMap fun v x => φ v (x • b) := by
    intro u x
    have h1 : ∑ i, N.ωIn u i * (x • b) i = (∑ i, N.ωIn u i * b i) * x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    simp only [hw, hω, hθ]
    rw [hφ, h1]
  have hlam : ∀ v, lam v = 0 := M.eq_zero_of_forall_real hM (a := ∑ i, a i * b i) (c := c)
    fun x => by
      rw [← h (x • b), Finset.sum_mul]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  -- what is left is an affine function
  simp only [hlam, zero_mul, Finset.sum_const_zero, add_zero] at h
  have hc : c = 0 := by simpa using h 0
  exact ⟨fun i => by simpa [hc, Pi.single_apply] using h (Pi.single i 1), hlam, hc⟩

end TanhNet

end Skips
