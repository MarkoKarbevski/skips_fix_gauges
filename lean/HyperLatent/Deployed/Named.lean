import HyperLatent.Deployed.Defs
import HyperLatent.Manifold.Identifiable

/-!
# mHC as deployed: the named changes of the weights

Paper, Section 5 and Appendix E, for the networks of Theorem 14. The changes of the weights that the
paper names are those of `HyperLatent/Manifold/Identifiable.lean`, with three differences. With
finitely many Sinkhorn steps only the logits `𝟏 μ'^⊤` are redundant. The mixing matrix of the last
layer acts on the output, so this layer has the changes of an inner one. And gates at the end have a
scale that can be absorbed into their matrix `φ`, on which the change of basis acts as well.

* `mixingMap s`: the mixing map with the doubly stochastic matrix (`s = none`) or with `K + 1` steps
  of the Sinkhorn iteration (`s = some K`).
* `unseenLogits n s`: the space of its redundant logits, and `redundantLogits n s`: the dimension of
  this space.
* `SameGatesD s ℓ g g'`: the connection parameters `g'` of the layer `ℓ` differ from `g` only by the
  changes that do not change the connections.
* `StepsNamed K θ θ'`: `θ'` is the image of the weights `θ` under the named changes, for `K + 1`
  steps and the sum of the streams at the end.
* `EndNamed s θ θ'`: the same for gates at the end, with one of the two kinds of mixing matrices.
* `StepsNamed.mhcFamWith_eq`, `EndNamed.mhcEndFam_eq`: they preserve the function.

`HyperLatent/Deployed/Reduction.lean` uses them to fix entries of the weights, and
`HyperLatent/Deployed/Identifiable.lean` proves that near almost all weights no other weights have
the same function.
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise Kronecker

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut] {n L : ℕ}

/-! ### The mixing maps and their redundant logits -/

/-- **The mixing map of mHC:** `none` is the doubly stochastic matrix `𝒮(Ω)`, and `some K` the
matrix after `K + 1` steps of the Sinkhorn iteration. -/
noncomputable def mixingMap {n : ℕ} :
    Option ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ
  | none => sinkhorn
  | some K => sinkhornIter (K + 1)

/-- The number of the redundant logits of a mixing matrix: `2n - 1` for `𝒮`, and `n` with finitely
many steps. -/
def redundantLogits (n : ℕ) : Option ℕ → ℕ
  | none => 2 * n - 1
  | some _ => n

/-- **The redundant logits:** the space `𝒦` of the matrices `μ 𝟏^⊤ + 𝟏 μ'^⊤` for the doubly
stochastic matrix, and the space of the matrices `𝟏 μ'^⊤` for finitely many Sinkhorn steps. -/
def unseenLogits (n : ℕ) : Option ℕ → Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)
  | none => trivialLogits n
  | some _ => columnLogits n

/-- The redundant logits form a space of the dimension `redundantLogits n s`. -/
theorem finrank_unseenLogits (n : ℕ) (s : Option ℕ) :
    Module.finrank ℝ (unseenLogits n s) = redundantLogits n s := by
  cases s with
  | none => exact finrank_trivialLogits n
  | some K => exact finrank_columnLogits n

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- **The mixing maps do not see the redundant logits.** -/
private theorem mixingMap_add_dn (s : Option ℕ) (Ω : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ unseenLogits n s) :
    mixingMap s (Ω + X) = mixingMap s Ω := by
  cases s with
  | none =>
    refine ((sinkhorn_eq_sinkhorn_iff Ω (Ω + X)).2 ?_).symm
    rw [add_sub_cancel_left]
    exact hX
  | some K => exact sinkhornIter_add (Nat.succ_pos K) Ω hX

/-- The rows of the mixing matrix add up to one. -/
theorem sum_row_mixingMap_dn (s : Option ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, mixingMap s X i j = 1 := by
  cases s with
  | none => exact sum_row_of_mem_doublyStochastic (isScaling_sinkhorn _).mem i
  | some K => exact sum_row_sinkhornIter (Nat.succ_pos K) X i

/-! ### The named changes -/

/-- **The parameters `(φ^res, β^res, α^res)` and `(φ', β', α')` give the same mixing matrices:** the
rows of `α φ^res` and of `α' φ'`, arranged as `n × n` matrices, differ by redundant logits, and so
do the biases. -/
def SameMixingD (s : Option ℕ)
    (γ γ' : Matrix (Fin n × d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ) : Prop :=
  γ'.2.1 - γ.2.1 ∈ unseenLogits n s ∧ ∀ x, (Matrix.of fun r m =>
    γ'.2.2 * γ'.1 x (r, m) - γ.2.2 * γ.1 x (r, m) : Matrix (Fin n) (Fin n) ℝ) ∈ unseenLogits n s

/-- **The connection parameters `g` and `g'` of the layer `ℓ` give the same connections:** the read
and write gates agree, and the mixing matrices, on which nothing depends in the first layer. -/
def SameGatesD (s : Option ℕ) (ℓ : Fin L) (g g' : GateIn n d) : Prop :=
  SameGate ((ℓ : ℕ) = 0) g.1 g'.1 ∧ SameGate ((ℓ : ℕ) = 0) g.2.1 g'.2.1
    ∧ ((ℓ : ℕ) = 0 ∨ SameMixingD s g.2.2 g'.2.2)

/-- **The change of basis of the gates at the end:** `φ ↦ (I_n ⊗ G^⊤) φ`, as for all matrices
`φ`. -/
noncomputable def EndIn.changeBasis (G : Matrix d d ℝ) (g : EndIn n d) : EndIn n d :=
  (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Gᵀ) * g.1, g.2)

/-- **The named changes of the weights** with `K + 1` Sinkhorn steps and the sum of the streams at
the end: symmetries inside the layers, which turn the weights of the layer `ℓ` into `w ℓ`; changes
of its connection parameters into `g ℓ` with the same connections; and a change of basis with an
orthogonal matrix `G`, also of the matrices `φ`. -/
def StepsNamed (K : ℕ) (κ : Fin L → LayerKind T)
    (θ θ' : NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d))) :
    Prop :=
  ∃ (G : Matrix d d ℝ) (w : LayerWts fun ℓ => (κ ℓ).spec d) (g : Fin L → GateIn n d),
    G ∈ Matrix.orthogonalGroup d ℝ ∧ (∀ ℓ, (κ ℓ).Inside (θ.2.1.1 ℓ) (w ℓ))
      ∧ (∀ ℓ, SameGatesD (some K) ℓ (θ.2.1.2 ℓ) (g ℓ))
      ∧ θ' = (θ.1 * G, (fun ℓ => (κ ℓ).changeBasis G (w ℓ), fun ℓ => (g ℓ).changeBasis G),
          G⁻¹ * θ.2.2)

/-- **The named changes of the weights** with gates at the end, for the doubly stochastic matrix
(`s = none`) or finitely many Sinkhorn steps (`s = some K`): as before, and the scale of the gates
at the end can be absorbed into their matrix, which gives `e`. -/
def EndNamed (s : Option ℕ) (κ : Fin L → LayerKind T)
    (θ θ' : NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)) : Prop :=
  ∃ (G : Matrix d d ℝ) (w : LayerWts fun ℓ => (κ ℓ).spec d) (g : Fin L → GateIn n d)
    (e : EndIn n d),
    G ∈ Matrix.orthogonalGroup d ℝ ∧ (∀ ℓ, (κ ℓ).Inside (θ.2.1.1.1 ℓ) (w ℓ))
      ∧ (∀ ℓ, SameGatesD s ℓ (θ.2.1.1.2 ℓ) (g ℓ)) ∧ SameGate False θ.2.1.2 e
      ∧ θ' = (θ.1 * G, ((fun ℓ => (κ ℓ).changeBasis G (w ℓ), fun ℓ => (g ℓ).changeBasis G),
          e.changeBasis G), G⁻¹ * θ.2.2)

/-! ### The change of basis -/

omit [Fintype T] [DecidableEq d] in
/-- The `n` streams of a token, written one after the other, in the new basis: `h (I_n ⊗ G)`. -/
private theorem stackRows_mul_dn (h : Fin n → Matrix T d ℝ) (G : Matrix d d ℝ) :
    stackRows (fun i => h i * G) = stackRows h * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ G) := by
  ext t ⟨i, c⟩
  simp only [stackRows, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  -- only the block of the stream `i` stays
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype T] in
/-- The logits of the gates are the same in the new basis: `ĥ (I_n ⊗ G) (I_n ⊗ G^⊤) φ = ĥ φ` for an
orthogonal `G`. -/
theorem gateState_mul_dn (ε : ℝ) {G : Matrix d d ℝ}
    (hG : G ∈ Matrix.orthogonalGroup d ℝ) (h : Fin n → Matrix T d ℝ) {m : Type}
    (φ : Matrix (Fin n × d) m ℝ) :
    gateState ε (fun i => h i * G) * (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Gᵀ) * φ)
      = gateState ε h * φ := by
  -- the matrix `I_n ⊗ G` is orthogonal
  have h1 : ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ G) * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Gᵀ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, (Matrix.mem_orthogonalGroup_iff d ℝ).1 hG,
      Matrix.one_kronecker_one]
  have ht : ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ G)ᵀ = (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Gᵀ := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  have h2 : ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ G) ∈ Matrix.orthogonalGroup (Fin n × d) ℝ :=
    (Matrix.mem_orthogonalGroup_iff _ ℝ).2 (ht ▸ h1)
  unfold gateState
  rw [stackRows_mul_dn, Skips.rmsNorm_mul_orthogonal ε h2, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ φ, h1, Matrix.one_mul]

omit [Fintype T] in
/-- The connections are the same in the new basis. -/
private theorem mhcConnWith_changeBasis_dn (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) {G : Matrix d d ℝ} (hG : G ∈ Matrix.orthogonalGroup d ℝ) (g : GateIn n d)
    (h : Fin n → Matrix T d ℝ) :
    mhcConnWith S ε (GateIn.changeBasis G g) (fun i => h i * G) = mhcConnWith S ε g h := by
  simp only [mhcConnWith, GateIn.changeBasis, gateState_mul_dn ε hG]

omit [Fintype T] [DecidableEq d] in
/-- The combination of the streams in the new basis: `c (h G) = (c h) G`. -/
theorem combine_mul_dn (c : T → Fin n → ℝ) (h : Fin n → Matrix T d ℝ) (G : Matrix d d ℝ) :
    combine c (fun i => h i * G) = combine c h * G := by
  ext t k
  simp only [combine, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

omit [Fintype T] [DecidableEq d] in
/-- The step of the streams in the new basis: `A (h G) + b (o G) = (A h + b o) G`. -/
private theorem step_mul_dn (c : Connections T n) (h : Fin n → Matrix T d ℝ)
    (o : Matrix T d ℝ) (G : Matrix d d ℝ) :
    c.step (fun i => h i * G) (o * G) = fun i => c.step h o i * G := by
  funext i
  ext t k
  simp only [Connections.step, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    add_mul, Finset.sum_add_distrib, mul_assoc]
  rw [Finset.sum_comm]

/-- **The hidden states of mHC under the changes of the weights:** symmetries inside the layers,
which turn the weights of the layers into `w`, preserve them, and the change of basis with an
orthogonal `G` multiplies them by `G`. -/
theorem mhcHidden_changeBasis_dn
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) {κ : Fin L → LayerKind T} {t : T}
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) {χ : HiddenNorm L} (εg : Fin L → ℝ) {G : Matrix d d ℝ}
    (hχ : χ.Passes G) (hG : G ∈ Matrix.orthogonalGroup d ℝ)
    {q w : LayerWts fun ℓ => (κ ℓ).spec d} (hw : ∀ ℓ, (κ ℓ).Inside (q ℓ) (w ℓ))
    (g : Fin L → GateIn n d) (u : Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    mhcHidden S (fun ℓ => (κ ℓ).spec d) χ εg
        (fun ℓ => (κ ℓ).changeBasis G (w ℓ), fun ℓ => GateIn.changeBasis G (g ℓ)) (u * G) ℓ
      = fun i => mhcHidden S (fun ℓ => (κ ℓ).spec d) χ εg (q, g) u ℓ i * G := by
  have hdet : IsUnit G.det := (hχ.get 0).isUnit_det
  -- the layers in the new basis
  have hL : ∀ ℓ v, lyr (fun ℓ => (κ ℓ).spec d) (fun ℓ => (κ ℓ).changeBasis G (w ℓ)) ℓ (v * G)
      = lyr (fun ℓ => (κ ℓ).spec d) q ℓ v * G := fun ℓ v =>
    ((κ ℓ).out_changeBasis hdet (w ℓ) v).trans (congrArg (· * G) ((hw ℓ).out_eq (hκ ℓ) v))
  have hN : ∀ ℓ (h : Matrix T d ℝ), χ.map ℓ (h * G) = χ.map ℓ h * G := fun ℓ h =>
    Normalization.map_mul (hχ.get ℓ) h
  have hR : ∀ (c : Connections T n) (h : Fin n → Matrix T d ℝ),
      c.read (fun i => h i * G) = c.read h * G := fun c h => combine_mul_dn c.a h G
  unfold mhcHidden
  induction ℓ using Fin.induction with
  | zero => rfl
  | succ ℓ ih =>
    rw [streamHidden_succ, streamHidden_succ, ih, mhcConnWith_changeBasis_dn S (εg ℓ) hG, hR, hN,
      hL, step_mul_dn]

/-! ### The hidden states under the named changes -/

omit [Fintype T] [DecidableEq d] in
/-- If all streams are equal, so are the blocks of the normalized row `ĥ`. -/
theorem gateState_const_dn {first : Prop} (ε : ℝ) {h : Fin n → Matrix T d ℝ}
    (hh : first → ∃ u, h = fun _ => u) (h0 : first) (t : T) (i j : Fin n) (c : d) :
    gateState ε h t (i, c) = gateState ε h t (j, c) := by
  obtain ⟨u, rfl⟩ := hh h0
  rfl

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- **All hidden states stay** if the connections `conn` and `conn'` give the same step in every
layer, in the first layer only at equal streams. -/
theorem streamHidden_congr_dn (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (conn conn' : Fin L → (Fin n → Matrix T d ℝ) → Connections T n) (u : Matrix T d ℝ)
    (hstep : ∀ (ℓ : Fin L) h, ((ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) →
      (conn' ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn' ℓ h).read h)))
        = (conn ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn ℓ h).read h)))) (ℓ : Fin (L + 1)) :
    streamHidden Lyr χ conn' u ℓ = streamHidden Lyr χ conn u ℓ := by
  induction ℓ using Fin.induction with
  | zero => rfl
  | succ ℓ ih =>
    rw [streamHidden_succ, streamHidden_succ, ih]
    refine hstep ℓ _ fun h0 => ⟨u, ?_⟩
    rw [show ℓ.castSucc = 0 from Fin.ext h0]
    rfl

omit [Fintype T] [DecidableEq d] in
/-- **The mixing matrices of parameters with `SameMixingD` are equal:** the logits differ by
redundant ones. -/
private theorem SameMixingD.mixingMap_eq_dn {s : Option ℕ}
    {γ γ' : Matrix (Fin n × d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ}
    (h : SameMixingD s γ γ') (H : Matrix T (Fin n × d) ℝ) (t : T) :
    mixingMap s (Matrix.of fun r m => γ'.2.2 * (H * γ'.1) t (r, m) + γ'.2.1 r m)
      = mixingMap s (Matrix.of fun r m => γ.2.2 * (H * γ.1) t (r, m) + γ.2.1 r m) := by
  -- the difference of the logits is a combination of the rows of `α' φ' - α φ`, plus `β' - β`
  have e : (Matrix.of fun r m => γ'.2.2 * (H * γ'.1) t (r, m) + γ'.2.1 r m)
      = (Matrix.of fun r m => γ.2.2 * (H * γ.1) t (r, m) + γ.2.1 r m)
        + (∑ p, H t p • (Matrix.of fun r m => γ'.2.2 * γ'.1 p (r, m) - γ.2.2 * γ.1 p (r, m) :
          Matrix (Fin n) (Fin n) ℝ) + (γ'.2.1 - γ.2.1)) := by
    ext r m
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.mul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_left_comm]
    ring
  rw [e]
  exact mixingMap_add_dn s _
    (Submodule.add_mem _ (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (h.2 p)) h.1)

section Layer

variable {s : Option ℕ} {ε : ℝ} {ℓ : Fin L} {g g' : GateIn n d}

omit [Fintype T] [DecidableEq d] in
/-- The read weights of a layer are the same for parameters with `SameGatesD`. -/
private theorem SameGatesD.a_eq_dn (hg : SameGatesD s ℓ g g') {h : Fin n → Matrix T d ℝ}
    (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) :
    (mhcConnWith (mixingMap s) ε g' h).a = (mhcConnWith (mixingMap s) ε g h).a := by
  funext t i
  exact congrArg Real.sigmoid (hg.1.apply_idm (gateState ε h) (gateState_const_dn ε hh) t i)

omit [Fintype T] [DecidableEq d] in
/-- The write weights of a layer are the same for parameters with `SameGatesD`. -/
private theorem SameGatesD.b_eq_dn (hg : SameGatesD s ℓ g g') {h : Fin n → Matrix T d ℝ}
    (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) :
    (mhcConnWith (mixingMap s) ε g' h).b = (mhcConnWith (mixingMap s) ε g h).b := by
  funext t i
  exact congrArg (fun x => 2 * Real.sigmoid x)
    (hg.2.1.apply_idm (gateState ε h) (gateState_const_dn ε hh) t i)

omit [Fintype T] [DecidableEq d] in
/-- **Every layer computes the same streams** for parameters with `SameGatesD`. In the first layer
all streams are equal, so `A h = h` for both mixing matrices. -/
private theorem SameGatesD.step_eq_dn (hg : SameGatesD s ℓ g g')
    (F : Matrix T d ℝ → Matrix T d ℝ) {h : Fin n → Matrix T d ℝ}
    (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) :
    (mhcConnWith (mixingMap s) ε g' h).step h (F ((mhcConnWith (mixingMap s) ε g' h).read h))
      = (mhcConnWith (mixingMap s) ε g h).step h
        (F ((mhcConnWith (mixingMap s) ε g h).read h)) := by
  funext i
  ext t k
  simp only [Connections.step, Connections.read, Matrix.of_apply, hg.a_eq_dn hh, hg.b_eq_dn hh]
  congr 1
  rcases hg.2.2 with h0 | hmix
  · -- the rows of the mixing matrix add up to one
    obtain ⟨u, rfl⟩ := hh h0
    have hrow : ∀ g : GateIn n d,
        ∑ j, (mhcConnWith (mixingMap s) ε g fun _ : Fin n => u).A t i j = 1 :=
      fun g => sum_row_mixingMap_dn s _ i
    simp only [← Finset.sum_mul, hrow]
  · have hA : (mhcConnWith (mixingMap s) ε g' h).A t = (mhcConnWith (mixingMap s) ε g h).A t :=
      hmix.mixingMap_eq_dn (gateState ε h) t
    rw [hA]

end Layer

omit [Fintype T] [DecidableEq d] in
/-- **All hidden states stay** if the connection parameters of every layer give the same
connections, for all inputs and all streams. -/
theorem mhcHidden_sameGatesD {s : Option ℕ} {κ : Fin L → LayerSpec T d} (χ : HiddenNorm L)
    (εg : Fin L → ℝ) (w : LayerWts κ) {g g' : Fin L → GateIn n d}
    (hg : ∀ ℓ, SameGatesD s ℓ (g ℓ) (g' ℓ)) (u : Matrix T d ℝ) :
    mhcHidden (mixingMap s) κ χ εg (w, g') u = mhcHidden (mixingMap s) κ χ εg (w, g) u :=
  funext fun ℓ => streamHidden_congr_dn (lyr κ w) χ.map
    (fun ℓ h => mhcConnWith (mixingMap s) (εg ℓ) (g ℓ) h)
    (fun ℓ h => mhcConnWith (mixingMap s) (εg ℓ) (g' ℓ) h) u
    (fun ℓ _ hh => (hg ℓ).step_eq_dn (fun v => lyr κ w ℓ (χ.map ℓ.castSucc v)) hh) ℓ

/-- **The hidden states under the named changes:** every stream of every hidden state is multiplied
by `G`. -/
private theorem mhcHidden_named_dn {s : Option ℕ} {κ : Fin L → LayerKind T} {t : T}
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ) {G : Matrix d d ℝ}
    (hG : G ∈ Matrix.orthogonalGroup d ℝ) {q w : LayerWts fun ℓ => (κ ℓ).spec d}
    (hw : ∀ ℓ, (κ ℓ).Inside (q ℓ) (w ℓ)) {g g' : Fin L → GateIn n d}
    (hg : ∀ ℓ, SameGatesD s ℓ (g ℓ) (g' ℓ)) (u : Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    mhcHidden (mixingMap s) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg
        (fun ℓ => (κ ℓ).changeBasis G (w ℓ), fun ℓ => (g' ℓ).changeBasis G) (u * G) ℓ
      = fun i => mhcHidden (mixingMap s) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg (q, g) u ℓ i * G := by
  -- first the change of basis and the symmetries inside the layers
  refine (mhcHidden_changeBasis_dn (mixingMap s) hκ (χ := .rms ε) εg hG hG hw g' u ℓ).trans ?_
  -- then the changes of the connection parameters, which leave all hidden states
  exact congrArg (fun H : Fin (L + 1) → Fin n → Matrix T d ℝ => fun i => H ℓ i * G)
    (mhcHidden_sameGatesD (.rms ε) εg q hg u)

omit [Fintype T] [Fintype dOut] in
/-- The factor `G` of the last hidden state cancels in the readout. -/
private theorem readout_dn (ε : ℝ) {G : Matrix d d ℝ} (hG : G ∈ Matrix.orthogonalGroup d ℝ)
    (v : Matrix T d ℝ) (D : Matrix d dOut ℝ) :
    (Normalization.rms ε).map (v * G) * (G⁻¹ * D) = (Normalization.rms ε).map v * D := by
  have hG' : (Normalization.rms ε).Passes G := hG
  rw [Normalization.map_mul hG', Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left G D hG'.isUnit_det]

omit [Fintype T] in
/-- **The gates at the end stay** in the new basis, and if their scale is absorbed into `φ`. -/
private theorem endGate_named_dn (ε : ℝ) {G : Matrix d d ℝ}
    (hG : G ∈ Matrix.orthogonalGroup d ℝ) {e e' : EndIn n d} (he : SameGate False e e')
    (h : Fin n → Matrix T d ℝ) :
    endGate ε (e'.changeBasis G) (fun i => h i * G) = endGate ε e h := by
  funext t i
  simp only [endGate, EndIn.changeBasis, gateState_mul_dn ε hG]
  exact congrArg Real.sigmoid (he.apply_idm (gateState ε h) (fun h0 => h0.elim) t i)

/-! ### The named changes preserve the function -/

omit [Fintype dOut] in
/-- **The named changes preserve the function,** with finitely many Sinkhorn steps and the sum of
the streams at the end. -/
theorem StepsNamed.mhcFamWith_eq {K : ℕ} {κ : Fin L → LayerKind T} {t : T}
    (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    {θ θ' : NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d))}
    (h : StepsNamed K κ θ θ') (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ) :
    mhcFamWith (mixingMap (some K)) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg θ'
      = mhcFamWith (mixingMap (some K)) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg θ := by
  obtain ⟨G, w, g, hG, hw, hg, rfl⟩ := h
  funext x
  have h1 := mhcHidden_named_dn hκ ε εg hG hw hg (x * θ.1) (Fin.last L)
  rw [Matrix.mul_assoc] at h1
  -- the sum of the streams gets the factor `G`, which cancels in the readout
  have h2 := congrArg (fun H : Fin n → Matrix T d ℝ => ∑ i, H i) h1
  refine (congrArg (fun v => (HiddenNorm.rms ε).map (Fin.last L) v * (G⁻¹ * θ.2.2))
    (h2.trans (Matrix.sum_mul _ _ _).symm)).trans ?_
  exact readout_dn (ε (Fin.last L)) hG _ _

omit [Fintype dOut] in
/-- **The named changes preserve the function,** with gates at the end. -/
theorem EndNamed.mhcEndFam_eq {s : Option ℕ} {κ : Fin L → LayerKind T} {t : T}
    (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    {θ θ' : NetParams d dIn dOut
      (((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)) × EndIn n d)}
    (h : EndNamed s κ θ θ') (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ) (εe : ℝ) :
    mhcEndFam (mixingMap s) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg εe θ'
      = mhcEndFam (mixingMap s) (fun ℓ => (κ ℓ).spec d) (.rms ε) εg εe θ := by
  obtain ⟨G, w, g, e, hG, hw, hg, he, rfl⟩ := h
  funext x
  have h1 := mhcHidden_named_dn hκ ε εg hG hw hg (x * θ.1) (Fin.last L)
  rw [Matrix.mul_assoc] at h1
  -- the gates at the end stay, and their combination of the streams gets the factor `G`
  have h2 := congrArg (fun H : Fin n → Matrix T d ℝ =>
    combine (endGate εe (e.changeBasis G) H) H) h1
  refine (congrArg (fun v => (HiddenNorm.rms ε).map (Fin.last L) v * (G⁻¹ * θ.2.2))
    (h2.trans ((congrArg (fun c => combine c _) (endGate_named_dn εe hG he _)).trans
      (combine_mul_dn _ _ G)))).trans ?_
  exact readout_dn (ε (Fin.last L)) hG _ _

end HyperLatent
