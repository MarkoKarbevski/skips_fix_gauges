import SkipsLean.TanhIdent.Independent
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The function of a `tanh` network determines the network, on any acyclic graph

V. Vlačić and H. Bölcskei, *Affine Symmetries and Neural Network Identifiability*, Advances in
Mathematics 376 (2021), 107485, read in the arXiv version 2006.11727v2, Proposition 2: "Let `V_in`
be a nonempty finite set and `D ∈ ℕ`. Then `(𝒩_G^{V_in,D}, tanh)` and `(𝒩_L^{V_in,D}, tanh)` are
identifiable up to `∼_±`." The notions, with the numbers of that paper:

* Definition 3, a general feed-forward network: `TanhNet I D U` (`Residual/TanhNetworks.lean`) has
  the input nodes `I`, the other nodes `U` and `D` outputs on an acyclic graph, with any real
  biases, zero included. The set `V_out` is not stored: the output nodes are the nodes with a
  nonzero output scalar.
* Definition 4, the function of the network: `IsNodeMap`, `output`.
* Definition 5, non-degenerate: `NonDegenerate`.
* Definition 16, irreducible (Definition 8 is the informal version), for `tanh`: `Irreducible`, the
  condition on pairs of nodes of Lemma 1; `irreducible_iff` (`TanhIdent/AffineSymmetries.lean`)
  proves that it is the condition of Definition 16.
* Definition 17, regular, that is irreducible and non-degenerate: `Regular`. The set of the regular
  networks is `𝒩_G`; the set of the regular networks whose edges all go up one level, the layered
  ones, is `𝒩_L`.
* The relation `∼_±`, isomorphic up to sign changes (the paragraph after Definition 7):
  `IsoUpToSigns`.
* Definition 7, identifiable up to an equivalence relation: `IsoUpToSigns.refl`, `.symm` and
  `.trans` say that it is one, `IsoUpToSigns.output_eq` that isomorphic networks have the same
  function, and `isoUpToSigns_of_output_eq` that networks with the same function are isomorphic.

`TanhNet.output_eq_iff_isoUpToSigns` is Proposition 2: two regular networks have the same function
if and only if they are isomorphic up to signs. No weight is excluded but those that make the
network reducible or degenerate. For layered networks it is the same statement for a smaller class.
The functions of the nodes enter as a hypothesis (`IsNodeMap`); they exist and are unique
(`exists_isNodeMap`, `IsNodeMap.unique`). `exists_regular` has an example of a regular network.

The proof follows the plan of that paper, with other arguments in the steps. In common, after C.
Fefferman, *Reconstructing a neural net from its output*, Revista Matemática Iberoamericana 10
(1994): the functions of the nodes are continued to complex inputs, and by induction on the graph
the poles accumulate at every singularity (their Proposition 8); several inputs are reduced to one;
two networks with the same function are joined into one irreducible network (their Proposition 6).
Different, and shorter for `tanh`: the half-integers in a local coordinate at a pole, of any order,
in the place of their alignment conditions (`TanhIdent/PolesNear.lean`); isolated points of a
countable closed set in the place of the clustering depth (`TanhIdent/ComplexTanh.lean`); a line
through `0` in the place of their input anchoring (`TanhIdent/Independent.lean`); and nodes are
matched by their functions, as follows.

Match a node `u'` of the second network with a node `u` of the first when `φ'_{u'} = ± φ_u`. Join
to the first network the nodes of the second that have no match, and let them read the match of a
node in the place of the node. The joined network is irreducible, so its node functions are
linearly independent (`TanhNet.Irreducible.eq_zero_of_forall`). Compare the outputs: an output node
has a match, and the output scalars agree up to the sign. Compare what two matched nodes read,
which is equal up to the sign as `tanh` is injective and odd: their parents have matches, and the
weights and biases agree up to signs. Since every node leads to an output node, every node has a
match.
-/

namespace Skips

namespace TanhNet

variable {I : Type} {D : ℕ} {U U' U'' : Type} [Fintype I] [Fintype U] [Fintype U'] [Fintype U'']

/-- Non-degenerate: every hidden node leads to an output node, a node with a nonzero output scalar.
-/
def NonDegenerate (N : TanhNet I D U) : Prop :=
  ∀ u, ∃ w, Relation.ReflTransGen (fun v v' => N.ω v' v ≠ 0) u w ∧ ∃ r, N.out w r ≠ 0

/-- Regular: irreducible and non-degenerate. -/
def Regular (N : TanhNet I D U) : Prop := N.Irreducible ∧ N.NonDegenerate

/-- An example of a regular network: one input, two hidden nodes in a chain, zero biases, and the
output `tanh (2 tanh t)`. -/
theorem exists_regular : ∃ N : TanhNet (Fin 1) 1 (Fin 2), N.Regular := by
  let N : TanhNet (Fin 1) 1 (Fin 2) :=
    { ωIn := fun u _ => if u = 0 then 1 else 0
      ω := fun u v => if u = 1 ∧ v = 0 then 2 else 0
      θ := fun _ => 0
      c := fun _ => 0
      out := fun u _ => if u = 1 then 1 else 0
      lvl := fun u => u
      lt_of_edge := fun u v h => by
        have h' : u = 1 ∧ v = 0 := by by_contra h'; simp [h'] at h
        rw [h'.1, h'.2]; decide
      parent := fun u => by
        fin_cases u
        · exact Or.inl ⟨0, by simp⟩
        · exact Or.inr ⟨0, by simp⟩ }
  refine ⟨N, fun u₁ u₂ hne s hs h => ?_, fun u => ⟨1, ?_, 0, by simp [N]⟩⟩
  · -- one node reads the input and the other does not
    have h0 := h.1 0
    rcases hs with rfl | rfl <;> fin_cases u₁ <;> fin_cases u₂ <;> simp_all [N]
  · fin_cases u
    · exact Relation.ReflTransGen.single (by simp [N])
    · exact Relation.ReflTransGen.refl

omit [Fintype I] [Fintype U] in
/-- Helper: an induction along the acyclic graph. -/
private theorem induct_mtn (N : TanhNet I D U) {P : U → Prop}
    (h : ∀ u, (∀ v, N.ω u v ≠ 0 → P v) → P u) (u : U) : P u :=
  (measure N.lvl).wf.induction u fun u ih => h u fun v hv => ih v (N.lt_of_edge u v hv)

/-- The functions of the nodes exist, by recursion on the graph. -/
theorem exists_isNodeMap (N : TanhNet I D U) : ∃ φ, N.IsNodeMap φ := by
  classical
  let F : ∀ u, (∀ v, (measure N.lvl).rel v u → (I → ℝ) → ℝ) → (I → ℝ) → ℝ := fun u ih t =>
    Real.tanh (∑ i, N.ωIn u i * t i
      + ∑ v, (if h : N.ω u v ≠ 0 then N.ω u v * ih v (N.lt_of_edge u v h) t else 0) + N.θ u)
  refine ⟨(measure N.lvl).wf.fix F, fun u t => ?_⟩
  -- a node that is not a parent has the weight `0`
  have h1 : ∑ v, N.ω u v * (measure N.lvl).wf.fix F v t
      = ∑ v, (if h : N.ω u v ≠ 0 then N.ω u v * (measure N.lvl).wf.fix F v t else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : N.ω u v = 0 <;> simp [h]
  rw [h1, WellFounded.fix_eq]

/-- The functions of the nodes are unique. -/
theorem IsNodeMap.unique {N : TanhNet I D U} {φ ψ : U → (I → ℝ) → ℝ} (hφ : N.IsNodeMap φ)
    (hψ : N.IsNodeMap ψ) : φ = ψ := by
  refine funext fun u => induct_mtn N (P := fun u => φ u = ψ u) (fun u ih => funext fun t => ?_) u
  have h1 : ∑ v, N.ω u v * φ v t = ∑ v, N.ω u v * ψ v t := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : N.ω u v = 0
    · rw [h, zero_mul, zero_mul]
    · rw [ih v h]
  rw [hφ u t, hψ u t, h1]

/-- Helper: a sign has the square `1`. -/
private theorem sign_mul_self_mtn {s : ℝ} (hs : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- Helper: `tanh` is odd, for a sign `s`. -/
private theorem tanh_sign_mul_mtn {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) :
    Real.tanh (s * x) = s * Real.tanh x := by
  rcases hs with rfl | rfl <;> simp [Real.tanh_neg]

omit [Fintype I] [Fintype U] in
/-- `∼_±` is reflexive. -/
theorem IsoUpToSigns.refl (N : TanhNet I D U) : N.IsoUpToSigns N :=
  ⟨Equiv.refl U, fun _ => 1, fun _ => Or.inl rfl, by simp, by simp, by simp, by simp, by simp⟩

omit [Fintype I] [Fintype U] [Fintype U'] in
/-- `∼_±` is symmetric. -/
theorem IsoUpToSigns.symm {N : TanhNet I D U} {N' : TanhNet I D U'} (h : N.IsoUpToSigns N') :
    N'.IsoUpToSigns N := by
  obtain ⟨π, s, hs, hIn, hω, hθ, hc, hout⟩ := h
  have h2 := fun u => sign_mul_self_mtn (hs u)
  refine ⟨π.symm, fun u' => s (π.symm u'), fun u' => hs _, fun u' i => ?_, fun u' v' => ?_,
    fun u' => ?_, fun r => (hc r).symm, fun w' r => ?_⟩
  · have h1 := hIn (π.symm u') i
    rw [π.apply_symm_apply] at h1
    rw [h1, ← mul_assoc, h2, one_mul]
  · have h1 := hω (π.symm u') (π.symm v')
    rw [π.apply_symm_apply, π.apply_symm_apply] at h1
    rw [h1]
    linear_combination -(s (π.symm v') * s (π.symm v') * N.ω (π.symm u') (π.symm v'))
      * h2 (π.symm u') - N.ω (π.symm u') (π.symm v') * h2 (π.symm v')
  · have h1 := hθ (π.symm u')
    rw [π.apply_symm_apply] at h1
    rw [h1, ← mul_assoc, h2, one_mul]
  · have h1 := hout (π.symm w') r
    rw [π.apply_symm_apply] at h1
    rw [h1, ← mul_assoc, h2, one_mul]

omit [Fintype I] [Fintype U] [Fintype U'] [Fintype U''] in
/-- `∼_±` is transitive. -/
theorem IsoUpToSigns.trans {N : TanhNet I D U} {N' : TanhNet I D U'} {N'' : TanhNet I D U''}
    (h : N.IsoUpToSigns N') (h' : N'.IsoUpToSigns N'') : N.IsoUpToSigns N'' := by
  obtain ⟨π, s, hs, hIn, hω, hθ, hc, hout⟩ := h
  obtain ⟨π', s', hs', hIn', hω', hθ', hc', hout'⟩ := h'
  refine ⟨π.trans π', fun u => s' (π u) * s u, fun u => ?_, fun u i => ?_, fun u v => ?_,
    fun u => ?_, fun r => (hc' r).trans (hc r), fun w r => ?_⟩
  · rcases hs u with h | h <;> rcases hs' (π u) with h' | h' <;> simp [h, h']
  · rw [Equiv.trans_apply, hIn', hIn, mul_assoc]
  · rw [Equiv.trans_apply, Equiv.trans_apply, hω', hω]
    ring
  · rw [Equiv.trans_apply, hθ', hθ, mul_assoc]
  · rw [Equiv.trans_apply, hout', hout, mul_assoc]

/-- **Networks that are isomorphic up to signs have the same function.** -/
theorem IsoUpToSigns.output_eq {N : TanhNet I D U} {N' : TanhNet I D U'} (h : N.IsoUpToSigns N')
    {φ : U → (I → ℝ) → ℝ} {φ' : U' → (I → ℝ) → ℝ} (hφ : N.IsNodeMap φ) (hφ' : N'.IsNodeMap φ')
    (t : I → ℝ) (r : Fin D) : N.output φ t r = N'.output φ' t r := by
  obtain ⟨π, s, hs, hIn, hω, hθ, hc, hout⟩ := h
  have h2 := fun u => sign_mul_self_mtn (hs u)
  -- the functions of the nodes agree up to the signs, by induction along the graph
  have h1 : ∀ u, φ' (π u) t = s u * φ u t := by
    refine induct_mtn N fun u ih => ?_
    have h3 : ∑ v', N'.ω (π u) v' * φ' v' t = s u * ∑ v, N.ω u v * φ v t := by
      rw [← π.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : N.ω u v = 0
      · rw [hω, h]
        ring
      · rw [hω, ih v h]
        linear_combination (s u * N.ω u v * φ v t) * h2 v
    have h4 : ∑ i, N'.ωIn (π u) i * t i = s u * ∑ i, N.ωIn u i * t i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hIn, mul_assoc]
    rw [hφ', hφ, h3, h4, hθ, ← tanh_sign_mul_mtn (hs u)]
    congr 1
    ring
  rw [output, output, hc, ← π.sum_comp]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  rw [hout, h1]
  linear_combination -(N.out w r * φ w t) * h2 w

/-- Helper: two nodes whose weights and biases agree up to a sign have functions that agree up to
this sign. -/
private theorem IsNodeMap.eq_sign_mul_mtn {N : TanhNet I D U} {φ : U → (I → ℝ) → ℝ}
    (hφ : N.IsNodeMap φ) {u₁ u₂ : U} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : (∀ i, N.ωIn u₁ i = s * N.ωIn u₂ i) ∧ (∀ v, N.ω u₁ v = s * N.ω u₂ v) ∧
      N.θ u₁ = s * N.θ u₂) (t : I → ℝ) : φ u₁ t = s * φ u₂ t := by
  rw [hφ u₁, hφ u₂, ← tanh_sign_mul_mtn hs, h.2.2]
  simp only [h.1, h.2.1, mul_add, Finset.mul_sum, mul_assoc]

/-- Helper: in an irreducible network two nodes whose functions agree up to a factor are the same.
-/
private theorem Irreducible.eq_of_mul_mtn {N : TanhNet I D U} (hN : N.Irreducible)
    {φ : U → (I → ℝ) → ℝ} (hφ : N.IsNodeMap φ) {u₁ u₂ : U} {s : ℝ}
    (h : ∀ t, φ u₁ t = s * φ u₂ t) : u₁ = u₂ := by
  classical
  by_contra hne
  have h1 := (hN.eq_zero_of_forall hφ (a := 0) (c := 0)
    (lam := fun v => (if v = u₁ then 1 else 0) - (if v = u₂ then s else 0)) fun t => by
      simp [sub_mul, Finset.sum_sub_distrib, h t]).2.1 u₁
  simp [hne] at h1

/-- Helper: the weights `a` of the nodes of the second network, put on their matches `m` in the
first network, with the signs `σ`. -/
private noncomputable def pull_mtn {p : U' → Prop} (m : Subtype p → U) (σ : Subtype p → ℝ)
    (a : U' → ℝ) (v : U) : ℝ := by
  classical exact ∑ v' : Subtype p, if m v' = v then σ v' * a v' else 0

omit [Fintype U] in
/-- Helper: the weight on a match is the weight of the node, up to the sign. -/
private theorem pull_apply_mtn {p : U' → Prop} {m : Subtype p → U} (hm : Function.Injective m)
    (σ : Subtype p → ℝ) (a : U' → ℝ) (v' : Subtype p) :
    pull_mtn m σ a (m v') = σ v' * a v' := by
  classical
  rw [pull_mtn, Finset.sum_eq_single v']
  · simp
  · exact fun w' _ hw => ite_eq_right fun h => hw (hm h)
  · simp

omit [Fintype U] in
/-- Helper: a node with a nonzero weight is a match. -/
private theorem exists_of_pull_ne_zero_mtn {p : U' → Prop} {m : Subtype p → U} {σ : Subtype p → ℝ}
    {a : U' → ℝ} {v : U} (h : pull_mtn m σ a v ≠ 0) : ∃ v', m v' = v := by
  classical
  by_contra h1
  push Not at h1
  exact h (Finset.sum_eq_zero fun v' _ => ite_eq_right (h1 v'))

open Classical in
omit [Fintype I] in
/-- Helper: a sum over the nodes of the second network, with the matched nodes replaced by their
matches. -/
private theorem sum_eq_pull_mtn {p : U' → Prop} {m : Subtype p → U} {σ : Subtype p → ℝ}
    {φ : U → (I → ℝ) → ℝ} {φ' : U' → (I → ℝ) → ℝ} (hmσ : ∀ v' t, φ' v'.1 t = σ v' * φ (m v') t)
    (a : U' → ℝ) (t : I → ℝ) :
    ∑ v', a v' * φ' v' t = ∑ v, pull_mtn m σ a v * φ v t
      + ∑ v' : {v' // ¬p v'}, a v' * φ' v' t := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  congr 1
  simp only [pull_mtn, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [Finset.sum_eq_single (m v')]
  · rw [ite_eq_left rfl, hmσ]
    ring
  · exact fun w _ hw => by rw [ite_eq_right (Ne.symm hw), zero_mul]
  · simp

/-- Helper: the joined network. Its nodes are the nodes of `N` and the nodes of `N'` without a
match; the latter read the matches in the place of the matched nodes. -/
private noncomputable def joined_mtn (N : TanhNet I D U) (N' : TanhNet I D U') {p : U' → Prop}
    {m : Subtype p → U} (hm : Function.Injective m) {σ : Subtype p → ℝ}
    (hσ : ∀ v', σ v' = 1 ∨ σ v' = -1) : TanhNet I D (U ⊕ {v' // ¬p v'}) where
  ωIn := Sum.elim N.ωIn fun u' => N'.ωIn u'
  ω := Sum.elim (fun u => Sum.elim (N.ω u) 0)
    fun u' => Sum.elim (pull_mtn m σ (N'.ω u')) fun v' => N'.ω u' v'
  θ := Sum.elim N.θ fun u' => N'.θ u'
  c := 0
  out := 0
  lvl := Sum.elim N.lvl fun u' => Finset.univ.sup N.lvl + 1 + N'.lvl u'
  lt_of_edge := by
    rintro (u | u') (v | v') h
    · exact N.lt_of_edge u v h
    · exact absurd rfl h
    · have h1 : N.lvl v ≤ Finset.univ.sup N.lvl := Finset.le_sup (Finset.mem_univ v)
      simp only [Sum.elim_inl, Sum.elim_inr]
      omega
    · exact Nat.add_lt_add_left (N'.lt_of_edge u' v' h) _
  parent := by
    rintro (u | u')
    · rcases N.parent u with h | ⟨v, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨Sum.inl v, h⟩
    · rcases N'.parent u' with h | ⟨v', h⟩
      · exact Or.inl h
      · by_cases hv : p v'
        · refine Or.inr ⟨Sum.inl (m ⟨v', hv⟩), ?_⟩
          have h1 : σ ⟨v', hv⟩ ≠ 0 := by rcases hσ ⟨v', hv⟩ with h | h <;> simp [h]
          simpa only [Sum.elim_inl, Sum.elim_inr, pull_apply_mtn hm] using mul_ne_zero h1 h
        · exact Or.inr ⟨Sum.inr ⟨v', hv⟩, h⟩

open Classical in
/-- Helper: the functions of the nodes of the joined network are those of the two networks. -/
private theorem isNodeMap_joined_mtn {N : TanhNet I D U} {N' : TanhNet I D U'}
    {φ : U → (I → ℝ) → ℝ} {φ' : U' → (I → ℝ) → ℝ} (hφ : N.IsNodeMap φ) (hφ' : N'.IsNodeMap φ')
    {p : U' → Prop} {m : Subtype p → U} (hm : Function.Injective m) {σ : Subtype p → ℝ}
    (hσ : ∀ v', σ v' = 1 ∨ σ v' = -1) (hmσ : ∀ v' t, φ' v'.1 t = σ v' * φ (m v') t) :
    (joined_mtn N N' hm hσ).IsNodeMap (Sum.elim φ fun v' => φ' v') := by
  rintro (u | u') t
  · simpa [joined_mtn, Fintype.sum_sum_type] using hφ u t
  · simpa [joined_mtn, Fintype.sum_sum_type, sum_eq_pull_mtn hmσ] using hφ' u' t

/-- Helper: a node of the second network has a match, a node of the first network whose function
agrees with its function up to a sign. -/
private def Matched_mtn (φ : U → (I → ℝ) → ℝ) (φ' : U' → (I → ℝ) → ℝ) (u' : U') : Prop :=
  ∃ (u : U) (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ t, φ' u' t = s * φ u t

/-- Helper: the joined network is irreducible. -/
private theorem irreducible_joined_mtn {N : TanhNet I D U} {N' : TanhNet I D U'}
    (hN : N.Irreducible) (hN' : N'.Irreducible)
    {φ : U → (I → ℝ) → ℝ} {φ' : U' → (I → ℝ) → ℝ} (hφ : N.IsNodeMap φ) (hφ' : N'.IsNodeMap φ')
    {m : Subtype (Matched_mtn φ φ') → U} (hm : Function.Injective m)
    {σ : Subtype (Matched_mtn φ φ') → ℝ} (hσ : ∀ v', σ v' = 1 ∨ σ v' = -1)
    (hmσ : ∀ v' t, φ' v'.1 t = σ v' * φ (m v') t) : (joined_mtn N N' hm hσ).Irreducible := by
  classical
  intro x₁ x₂ hne s hs h
  -- the functions of the two nodes agree up to the sign `s`
  have h1 := (isNodeMap_joined_mtn hφ hφ' hm hσ hmσ).eq_sign_mul_mtn hs h
  rcases x₁ with u₁ | u₁ <;> rcases x₂ with u₂ | u₂
  · exact hN u₁ u₂ (fun h => hne (congrArg _ h)) s hs ⟨h.1, fun v => h.2.1 (Sum.inl v), h.2.2⟩
  · refine u₂.2 ⟨u₁, s, hs, fun t => ?_⟩
    have h2 : φ u₁ t = s * φ' u₂ t := h1 t
    rw [h2, ← mul_assoc, sign_mul_self_mtn hs, one_mul]
  · exact u₁.2 ⟨u₂, s, hs, h1⟩
  · exact hne (congrArg _ (Subtype.ext (hN'.eq_of_mul_mtn hφ' h1)))

/-- Helper: if a combination of the inputs, `1` and the nodes of the second network equals one of
the first network, then the matched nodes have the same scalars up to the signs, and the others the
scalar `0`. -/
private theorem compare_mtn {N : TanhNet I D U} {N' : TanhNet I D U'}
    (hN : N.Irreducible) (hN' : N'.Irreducible)
    {φ : U → (I → ℝ) → ℝ} {φ' : U' → (I → ℝ) → ℝ} (hφ : N.IsNodeMap φ) (hφ' : N'.IsNodeMap φ')
    {m : Subtype (Matched_mtn φ φ') → U} (hm : Function.Injective m)
    {σ : Subtype (Matched_mtn φ φ') → ℝ} (hσ : ∀ v', σ v' = 1 ∨ σ v' = -1)
    (hmσ : ∀ v' t, φ' v'.1 t = σ v' * φ (m v') t) {a a' : I → ℝ} {b : U → ℝ} {b' : U' → ℝ}
    {c c' : ℝ} (h : ∀ t, ∑ i, a' i * t i + ∑ v', b' v' * φ' v' t + c'
      = ∑ i, a i * t i + ∑ v, b v * φ v t + c) :
    (∀ i, a' i = a i) ∧ (∀ v, pull_mtn m σ b' v = b v) ∧
      (∀ v', ¬Matched_mtn φ φ' v' → b' v' = 0) ∧ c' = c := by
  classical
  obtain ⟨h1, h2, h3⟩ := (irreducible_joined_mtn hN hN' hφ hφ' hm hσ hmσ).eq_zero_of_forall
    (isNodeMap_joined_mtn hφ hφ' hm hσ hmσ) (a := a' - a) (c := c' - c)
    (lam := Sum.elim (pull_mtn m σ b' - b) fun v' => b' v') fun t => by
      have h4 := h t
      rw [sum_eq_pull_mtn hmσ] at h4
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, sub_mul,
        Finset.sum_sub_distrib]
      linear_combination h4
  exact ⟨fun i => sub_eq_zero.1 (h1 i), fun v => sub_eq_zero.1 (h2 (Sum.inl v)),
    fun v' hv => h2 (Sum.inr ⟨v', hv⟩), sub_eq_zero.1 h3⟩

omit [Fintype I] [Fintype U] in
/-- Helper: a property of the output nodes that goes from a node to its parents holds for every
node of a non-degenerate network. -/
private theorem NonDegenerate.forall_mtn {N : TanhNet I D U} (hN : N.NonDegenerate) {P : U → Prop}
    (hout : ∀ w r, N.out w r ≠ 0 → P w) (hω : ∀ u v, P u → N.ω u v ≠ 0 → P v) (u : U) : P u := by
  obtain ⟨w, huw, r, hw⟩ := hN u
  induction huw using Relation.ReflTransGen.head_induction_on with
  | refl => exact hout w r hw
  | head h _ ih => exact hω _ _ ih h

/-- **Two regular networks with the same function are isomorphic up to signs,** whatever their
acyclic graphs are. -/
theorem isoUpToSigns_of_output_eq {N : TanhNet I D U} {N' : TanhNet I D U'} (hN : N.Regular)
    (hN' : N'.Regular) {φ : U → (I → ℝ) → ℝ} {φ' : U' → (I → ℝ) → ℝ} (hφ : N.IsNodeMap φ)
    (hφ' : N'.IsNodeMap φ') (h : ∀ t r, N.output φ t r = N'.output φ' t r) : N.IsoUpToSigns N' := by
  -- the match `m u'` of a node `u'` of the second network, with the sign `σ u'`
  have h0 : ∀ u' : Subtype (Matched_mtn φ φ'), ∃ (u : U) (s : ℝ), (s = 1 ∨ s = -1) ∧
    ∀ t, φ' u' t = s * φ u t := fun u' => u'.2
  choose m σ hσ hmσ using h0
  have h2 := fun v' => sign_mul_self_mtn (hσ v')
  -- two nodes with the same match have the same function up to a sign, so they are the same
  have hm : Function.Injective m := fun u' v' huv => by
    refine Subtype.ext (hN'.1.eq_of_mul_mtn hφ' (s := σ u' * σ v') fun t => ?_)
    rw [hmσ, hmσ, huv]
    linear_combination -(σ u' * φ (m v') t) * h2 v'
  -- the outputs are equal
  have hO : ∀ r, (∀ v, pull_mtn m σ (fun w' => N'.out w' r) v = N.out v r) ∧
      (∀ v', ¬Matched_mtn φ φ' v' → N'.out v' r = 0) ∧ N'.c r = N.c r := fun r =>
    (compare_mtn hN.1 hN'.1 hφ hφ' hm hσ hmσ (a := 0) (a' := 0) fun t => by
      have h1 := h t r
      rw [output, output] at h1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      linear_combination -h1).2
  -- two matched nodes read the same up to the sign, as `tanh` is injective and odd
  have hR : ∀ u', (∀ i, N'.ωIn u'.1 i = σ u' * N.ωIn (m u') i) ∧
      (∀ v, pull_mtn m σ (N'.ω u') v = σ u' * N.ω (m u') v) ∧
      (∀ v', ¬Matched_mtn φ φ' v' → N'.ω u' v' = 0) ∧ N'.θ u' = σ u' * N.θ (m u') := fun u' =>
    compare_mtn hN.1 hN'.1 hφ hφ' hm hσ hmσ fun t => by
      have h1 := hmσ u' t
      rw [hφ', hφ, ← tanh_sign_mul_mtn (hσ u')] at h1
      rw [Real.tanh_injective h1]
      simp only [mul_add, Finset.mul_sum, mul_assoc]
  -- every node of the second network has a match
  have hS' : ∀ u', Matched_mtn φ φ' u' := hN'.2.forall_mtn
    (fun w' r hw => by_contra fun h1 => hw ((hO r).2.1 w' h1))
    (fun u' v' hu hv => by_contra fun h1 => hv ((hR ⟨u', hu⟩).2.2.1 v' h1))
  -- every node of the first network is a match
  have hS : Function.Surjective m := hN.2.forall_mtn
    (fun w r hw => exists_of_pull_ne_zero_mtn (((hO r).1 w).trans_ne hw))
    (fun u v ⟨u', hu⟩ hv => by
      subst hu
      refine exists_of_pull_ne_zero_mtn (((hR u').2.1 v).trans_ne (mul_ne_zero ?_ hv))
      rcases hσ u' with h | h <;> simp [h])
  -- the bijection `π` takes a node of the first network to the node that it matches
  let e : Subtype (Matched_mtn φ φ') ≃ U := Equiv.ofBijective m ⟨hm, hS⟩
  have he : ∀ u, m (e.symm u) = u := e.apply_symm_apply
  refine ⟨e.symm.trans (Equiv.subtypeUnivEquiv hS'), fun u => σ (e.symm u), fun u => hσ _,
    fun u i => ?_, fun u v => ?_, fun u => ?_, fun r => (hO r).2.2, fun w r => ?_⟩
  · have h1 := (hR (e.symm u)).1 i
    rwa [he] at h1
  · have h1 := (hR (e.symm u)).2.1 (m (e.symm v))
    rw [pull_apply_mtn hm, he, he] at h1
    change N'.ω (e.symm u).1 (e.symm v).1 = _
    linear_combination σ (e.symm v) * h1 - N'.ω (e.symm u).1 (e.symm v).1 * h2 (e.symm v)
  · have h1 := (hR (e.symm u)).2.2.2
    rwa [he] at h1
  · have h1 := (hO r).1 (m (e.symm w))
    rw [pull_apply_mtn hm, he] at h1
    change N'.out (e.symm w).1 r = _
    linear_combination σ (e.symm w) * h1 - N'.out (e.symm w).1 r * h2 (e.symm w)

/-- **Vlačić and Bölcskei, Proposition 2:** two regular `tanh` networks have the same function if
and only if they are isomorphic up to signs. -/
theorem output_eq_iff_isoUpToSigns {N : TanhNet I D U} {N' : TanhNet I D U'} (hN : N.Regular)
    (hN' : N'.Regular) {φ : U → (I → ℝ) → ℝ} {φ' : U' → (I → ℝ) → ℝ} (hφ : N.IsNodeMap φ)
    (hφ' : N'.IsNodeMap φ') :
    (∀ t r, N.output φ t r = N'.output φ' t r) ↔ N.IsoUpToSigns N' :=
  ⟨isoUpToSigns_of_output_eq hN hN' hφ hφ', fun h t r => h.output_eq hφ hφ' t r⟩

end TanhNet

end Skips
