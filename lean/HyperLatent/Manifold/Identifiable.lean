import HyperLatent.General.Identifiable
import HyperLatent.Layers.Inside
import HyperLatent.Manifold.Reduction
import SkipsLean.Dimension.ExpOrbit

/-!
# Local identifiability of mHC

Paper, Section 5 and Appendix E ("Local identifiability"), for mHC. The changes that the paper names
are the symmetries inside the layers, the change of basis (2) with an orthogonal `G`, "together with
`φ ↦ (I_n ⊗ G^⊤) φ` for all `φ`", and the changes of the connection parameters of each layer that do
not change the connections. Section 4.2: "Each scale `α` can be absorbed into its `φ` […]. In an
inner layer `2n - 1` logits are redundant. In the first layer all `n²` are, since the streams are
still equal, and in the last layer as well, since only the sum of the streams is read after it. In
the first layer, `φ^pre` and `φ^post` also act only through the sums of their `n` blocks, one per
stream."

* `SameGates ℓ g g'`: the connection parameters `g'` of the layer `ℓ` differ from `g` only by these
  changes.
* `MhcNamed θ θ'`: `θ'` is the image of the weights `θ` under the named changes.
* `MhcNamed.mhcFam_eq`: they preserve the function.
* `ae_identifiable_mhc`: for almost all weights `θ`, the weights near `θ` with the function of `θ`
  are exactly the images of `θ` under these changes.

The proof of the last statement: the named changes near the identity form a family `Φ` with an
injective derivative (`exists_family_idm`), whose parameters are an antisymmetric matrix `Y` for the
change of basis `G = exp Y`, the parameters of the symmetries inside the layers
(`LayerKind.generically_exists_chart`), and the redundant directions of the connection parameters
(`moveGates_idm`, `layerRed_idm`). Their number is the one that Theorem 5 subtracts, so
`exists_mem_orbit_of_fam_eq` applies.
-/

namespace HyperLatent

open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise Kronecker

variable {T d dIn dOut : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut] {n L : ℕ}

/-- **The parameters `(φ, β, α)` and `(φ', β', α')` of a read or write gate give the same gates:**
the biases are equal, and `α φ = α' φ'`, or in the `first` layer the sums of the `n` blocks of `α φ`
and of `α' φ'` are equal. -/
def SameGate (first : Prop) (γ γ' : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ) : Prop :=
  γ'.2.1 = γ.2.1 ∧ (first → ∀ a i, ∑ s, γ'.2.2 * γ'.1 (s, a) i = ∑ s, γ.2.2 * γ.1 (s, a) i)
    ∧ (¬ first → γ'.2.2 • γ'.1 = γ.2.2 • γ.1)

/-- **The parameters `(φ^res, β^res, α^res)` and `(φ', β', α')` give the same doubly stochastic
matrices:** the rows of `α φ^res` and of `α' φ'`, arranged as `n × n` matrices, differ by elements
of the space `𝒦` of the matrices `μ 𝟏^⊤ + 𝟏 μ'^⊤`, and so do the biases. -/
def SameMixing (γ γ' : Matrix (Fin n × d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ) :
    Prop :=
  γ'.2.1 - γ.2.1 ∈ trivialLogits n ∧ ∀ x, (Matrix.of fun r m =>
    γ'.2.2 * γ'.1 x (r, m) - γ.2.2 * γ.1 x (r, m) : Matrix (Fin n) (Fin n) ℝ) ∈ trivialLogits n

/-- **The connection parameters `g` and `g'` of the layer `ℓ` give the same connections:** the read
and write gates agree, and the mixing matrices, on which nothing depends in the first and in the
last layer. -/
def SameGates (ℓ : Fin L) (g g' : GateIn n d) : Prop :=
  SameGate ((ℓ : ℕ) = 0) g.1 g'.1 ∧ SameGate ((ℓ : ℕ) = 0) g.2.1 g'.2.1
    ∧ ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L ∨ SameMixing g.2.2 g'.2.2)

/-- **The named changes of the weights of mHC:** symmetries inside the layers, which turn the
weights of the layer `ℓ` into `w ℓ`; changes of its connection parameters into `g ℓ` with the same
connections; and a change of basis with an orthogonal matrix `G`, also of the matrices `φ`. -/
def MhcNamed (κ : Fin L → LayerKind T)
    (θ θ' : NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d))) :
    Prop :=
  ∃ (G : Matrix d d ℝ) (w : LayerWts fun ℓ => (κ ℓ).spec d) (g : Fin L → GateIn n d),
    G ∈ Matrix.orthogonalGroup d ℝ ∧ (∀ ℓ, (κ ℓ).Inside (θ.2.1.1 ℓ) (w ℓ))
      ∧ (∀ ℓ, SameGates ℓ (θ.2.1.2 ℓ) (g ℓ))
      ∧ θ' = (θ.1 * G, (fun ℓ => (κ ℓ).changeBasis G (w ℓ), fun ℓ => (g ℓ).changeBasis G),
          G⁻¹ * θ.2.2)

/-! ### The named changes preserve the function -/

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **Gates with the same parameters up to the named changes have the same logits:** `α' ĥ φ' + β'`
is `α ĥ φ + β`; in the first layer the blocks of `ĥ` are equal, so only the sum of the blocks of
`α φ` acts. -/
private theorem SameGate.apply_idm {first : Prop}
    {γ γ' : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ} (h : SameGate first γ γ')
    (H : Matrix T (Fin n × d) ℝ) (hH : first → ∀ t i j c, H t (i, c) = H t (j, c)) (t : T)
    (e : Fin n) :
    γ'.2.2 * (H * γ'.1) t e + γ'.2.1 e = γ.2.2 * (H * γ.1) t e + γ.2.1 e := by
  obtain ⟨hβ, hblock, hφ⟩ := h
  rw [hβ]
  congr 1
  by_cases hf : first
  · -- all blocks of `ĥ` are the first one, which leaves the sum of the blocks of `α φ`
    have key : ∀ δ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ,
        δ.2.2 * (H * δ.1) t e = ∑ c, H t (e, c) * ∑ s, δ.2.2 * δ.1 (s, c) e := by
      intro δ
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hH hf t s e c]
      ring
    rw [key, key]
    exact Finset.sum_congr rfl fun c _ => by rw [hblock hf c e]
  · -- otherwise `α' φ' = α φ`
    have hentry : ∀ p, γ'.2.2 * γ'.1 p e = γ.2.2 * γ.1 p e := fun p =>
      congrFun (congrFun (hφ hf) p) e
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_left_comm, hentry p, mul_left_comm]

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **The doubly stochastic matrices of parameters with `SameMixing` are equal:** the logits differ
by an element of `𝒦`. -/
private theorem SameMixing.sinkhorn_eq_idm
    {γ γ' : Matrix (Fin n × d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ}
    (h : SameMixing γ γ') (H : Matrix T (Fin n × d) ℝ) (t : T) :
    sinkhorn (Matrix.of fun r m => γ'.2.2 * (H * γ'.1) t (r, m) + γ'.2.1 r m)
      = sinkhorn (Matrix.of fun r m => γ.2.2 * (H * γ.1) t (r, m) + γ.2.1 r m) := by
  refine ((sinkhorn_eq_sinkhorn_iff _ _).2 ?_).symm
  -- the difference of the logits is a combination of the rows of `α' φ' - α φ`, plus `β' - β`
  have e : (Matrix.of fun r m => γ'.2.2 * (H * γ'.1) t (r, m) + γ'.2.1 r m)
        - (Matrix.of fun r m => γ.2.2 * (H * γ.1) t (r, m) + γ.2.1 r m)
      = ∑ p, H t p • (Matrix.of fun r m => γ'.2.2 * γ'.1 p (r, m) - γ.2.2 * γ.1 p (r, m) :
          Matrix (Fin n) (Fin n) ℝ) + (γ'.2.1 - γ.2.1) := by
    ext r m
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.mul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_left_comm]
    ring
  rw [e]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (h.2 p)) h.1

section Layer

variable {ε : ℝ} {ℓ : Fin L} {g g' : GateIn n d}

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- The read weights of a layer are the same for parameters with `SameGates`. -/
private theorem SameGates.a_eq_idm (hg : SameGates ℓ g g') {h : Fin n → Matrix T d ℝ}
    (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) : (mhcConn ε g' h).a = (mhcConn ε g h).a := by
  funext t i
  refine congrArg Real.sigmoid (hg.1.apply_idm (gateState ε h) (fun h0 t i j c => ?_) t i)
  obtain ⟨u, rfl⟩ := hh h0
  rfl

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- The write weights of a layer are the same for parameters with `SameGates`. -/
private theorem SameGates.b_eq_idm (hg : SameGates ℓ g g') {h : Fin n → Matrix T d ℝ}
    (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) : (mhcConn ε g' h).b = (mhcConn ε g h).b := by
  funext t i
  refine congrArg (fun s => 2 * Real.sigmoid s)
    (hg.2.1.apply_idm (gateState ε h) (fun h0 t i j c => ?_) t i)
  obtain ⟨u, rfl⟩ := hh h0
  rfl

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **A layer that is not the last one computes the same streams** for parameters with `SameGates`.
In the first layer all streams are equal, so `A h = h` for both mixing matrices. -/
private theorem SameGates.step_eq_idm (hg : SameGates ℓ g g') (F : Matrix T d ℝ → Matrix T d ℝ)
    {h : Fin n → Matrix T d ℝ} (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) (hℓ : (ℓ : ℕ) + 1 ≠ L) :
    (mhcConn ε g' h).step h (F ((mhcConn ε g' h).read h))
      = (mhcConn ε g h).step h (F ((mhcConn ε g h).read h)) := by
  funext i
  ext t k
  simp only [Connections.step, Connections.read, Matrix.of_apply, hg.a_eq_idm hh, hg.b_eq_idm hh]
  congr 1
  rcases hg.2.2 with h0 | h0 | hmix
  · -- the rows of a doubly stochastic matrix add up to one
    obtain ⟨u, rfl⟩ := hh h0
    have hrow : ∀ g : GateIn n d, ∑ j, (mhcConn ε g fun _ : Fin n => u).A t i j = 1 :=
      fun g => sum_row_of_mem_doublyStochastic (isScaling_sinkhorn _).mem i
    simp only [← Finset.sum_mul, hrow]
  · exact absurd h0 hℓ
  · have hA : (mhcConn ε g' h).A t = (mhcConn ε g h).A t :=
      hmix.sinkhorn_eq_idm (gateState ε h) t
    rw [hA]

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **Every layer computes the same sum of the streams** for parameters with `SameGates`, as the
columns of both mixing matrices add up to one. -/
private theorem SameGates.sum_step_eq_idm (hg : SameGates ℓ g g')
    (F : Matrix T d ℝ → Matrix T d ℝ) {h : Fin n → Matrix T d ℝ}
    (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) :
    ∑ i, (mhcConn ε g' h).step h (F ((mhcConn ε g' h).read h)) i
      = ∑ i, (mhcConn ε g h).step h (F ((mhcConn ε g h).read h)) i := by
  have hcol : ∀ (g : GateIn n d) t j, ∑ i, (mhcConn ε g h).A t i j = 1 :=
    fun g t j => sum_col_of_mem_doublyStochastic (isScaling_sinkhorn _).mem j
  -- the sum of the streams of a step does not contain the mixing matrix
  have key : ∀ (g : GateIn n d) (o : Matrix T d ℝ) t k,
      (∑ i, (mhcConn ε g h).step h o i) t k
        = ∑ j, h j t k + (∑ i, (mhcConn ε g h).b t i) * o t k := by
    intro g o t k
    simp only [Matrix.sum_apply, Connections.step, Matrix.of_apply, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, one_mul]
  ext t k
  rw [key, key]
  simp only [Connections.read, hg.a_eq_idm hh, hg.b_eq_idm hh]

end Layer

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
/-- **The hidden states before the last layer stay** if the connections `conn` and `conn'` give the
same step in every layer but the last one; in the first layer only at equal streams. -/
private theorem streamHidden_congr_idm (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (conn conn' : Fin L → (Fin n → Matrix T d ℝ) → Connections T n) (u : Matrix T d ℝ)
    (hstep : ∀ (ℓ : Fin L) h, ((ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) → (ℓ : ℕ) + 1 ≠ L →
      (conn' ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn' ℓ h).read h)))
        = (conn ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn ℓ h).read h)))) :
    ∀ (m : ℕ) (hm : m < L), streamHidden Lyr χ conn' u (Fin.castSucc ⟨m, hm⟩)
      = streamHidden Lyr χ conn u (Fin.castSucc ⟨m, hm⟩)
  | 0, _ => rfl
  | m + 1, hm => by
    have h1 := streamHidden_succ Lyr χ conn' u ⟨m, by omega⟩
    have h2 := streamHidden_succ Lyr χ conn u ⟨m, by omega⟩
    rw [streamHidden_congr_idm Lyr χ conn conn' u hstep m (by omega)] at h1
    refine h1.trans (Eq.trans (hstep _ _ (fun h0 => ?_) ?_) h2.symm)
    · obtain rfl : m = 0 := h0
      exact ⟨u, rfl⟩
    · exact (show m + 1 ≠ L by omega)

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
/-- **The sum of the streams at the end stays** if moreover the sum of the streams of the step is
the same in every layer. -/
private theorem sum_streamHidden_congr_idm (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (conn conn' : Fin L → (Fin n → Matrix T d ℝ) → Connections T n) (u : Matrix T d ℝ)
    (hstep : ∀ (ℓ : Fin L) h, ((ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) → (ℓ : ℕ) + 1 ≠ L →
      (conn' ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn' ℓ h).read h)))
        = (conn ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn ℓ h).read h))))
    (hsum : ∀ (ℓ : Fin L) h, ((ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) →
      ∑ i, (conn' ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn' ℓ h).read h))) i
        = ∑ i, (conn ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn ℓ h).read h))) i) :
    ∑ i, streamHidden Lyr χ conn' u (Fin.last L) i
      = ∑ i, streamHidden Lyr χ conn u (Fin.last L) i := by
  rcases L with _ | L
  · rfl
  have h1 := streamHidden_succ Lyr χ conn' u (Fin.last L)
  have h2 := streamHidden_succ Lyr χ conn u (Fin.last L)
  -- the hidden states before the last layer are the same
  have h3 : streamHidden Lyr χ conn' u (Fin.last L).castSucc
      = streamHidden Lyr χ conn u (Fin.last L).castSucc :=
    streamHidden_congr_idm Lyr χ conn conn' u hstep L (Nat.lt_succ_self L)
  rw [h3] at h1
  rw [← Fin.succ_last, h1, h2]
  refine hsum _ _ fun h0 => ?_
  obtain rfl : L = 0 := h0
  exact ⟨u, rfl⟩

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype dOut] in
/-- **Layers with the same maps and connection parameters with `SameGates` give the same
function.** -/
private theorem mhcFam_congr_idm {κ : Fin L → LayerSpec T d} (χ : HiddenNorm L) (εg : Fin L → ℝ)
    (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) {w w' : LayerWts κ} {g g' : Fin L → GateIn n d}
    (hw : ∀ ℓ v, (κ ℓ).out (w' ℓ) v = (κ ℓ).out (w ℓ) v) (hg : ∀ ℓ, SameGates ℓ (g ℓ) (g' ℓ))
    (x : Matrix T dIn ℝ) :
    mhcFam κ χ εg n ((E, (w', g'), D) :
        NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) x
      = mhcFam κ χ εg n ((E, (w, g), D) :
        NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) x := by
  have hl : lyr κ w' = lyr κ w := funext fun ℓ => funext fun v => hw ℓ v
  show streamEval (lyr κ w') χ.map (fun ℓ h => mhcConn (εg ℓ) (g' ℓ) h) E D x
    = streamEval (lyr κ w) χ.map (fun ℓ h => mhcConn (εg ℓ) (g ℓ) h) E D x
  rw [hl]
  exact congrArg (fun s => (χ (Fin.last L)).map s * D)
    (sum_streamHidden_congr_idm (lyr κ w) χ.map (fun ℓ h => mhcConn (εg ℓ) (g ℓ) h)
      (fun ℓ h => mhcConn (εg ℓ) (g' ℓ) h) (x * E)
      (fun ℓ h hh hℓ => (hg ℓ).step_eq_idm (fun v => lyr κ w ℓ ((χ ℓ.castSucc).map v)) hh hℓ)
      (fun ℓ h hh => (hg ℓ).sum_step_eq_idm (fun v => lyr κ w ℓ ((χ ℓ.castSucc).map v)) hh))

omit [DecidableEq T] in
/-- The named changes preserve the function. -/
theorem MhcNamed.mhcFam_eq {κ : Fin L → LayerKind T} {t : T} (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (χ : HiddenNorm L) (εg : Fin L → ℝ)
    {θ θ' : NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d))}
    (h : MhcNamed κ θ θ') :
    mhcFam (fun ℓ => (κ ℓ).spec d) χ εg n θ' = mhcFam (fun ℓ => (κ ℓ).spec d) χ εg n θ := by
  obtain ⟨G, w, g, hG, hw, hg, rfl⟩ := h
  funext x
  -- first the change of basis, then the changes inside the layers and of the connection parameters
  refine (mhcFam_changeBasis κ χ εg hG
    ((θ.1, (w, g), θ.2.2) : NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d))) x).trans ?_
  exact mhcFam_congr_idm χ εg θ.1 θ.2.2 (fun ℓ v => (hw ℓ).out_eq (hκ ℓ) v) hg x

/-! ### Families of parameters with an injective derivative -/

section Immersed

variable {A B C E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The map `f` has an injective strict derivative at `a`. -/
private def Immersed_idm (f : A → B) (a : A) : Prop :=
  ∃ f' : A →L[ℝ] B, HasStrictFDerivAt f f' a ∧ Function.Injective f'

/-- A map with a strict derivative and with a left inverse that is differentiable has an injective
derivative. -/
private theorem Immersed_idm.of_leftInverse {f : A → B} {a : A} {f' : A →L[ℝ] B} {g : B → A}
    (hf : HasStrictFDerivAt f f' a) (hg : DifferentiableAt ℝ g (f a))
    (h : ∀ᶠ x in 𝓝 a, g (f x) = x) : Immersed_idm f a := by
  refine ⟨f', hf, ?_⟩
  -- the derivative of `g ∘ f` is the identity
  have h1 : HasFDerivAt (fun x => g (f x)) ((fderiv ℝ g (f a)).comp f') a :=
    HasFDerivAt.comp (g := g) a hg.hasFDerivAt hf.hasFDerivAt
  have h2 : HasFDerivAt (fun x => g (f x)) (ContinuousLinearMap.id ℝ A) a :=
    (hasFDerivAt_id a).congr_of_eventuallyEq h
  exact Function.LeftInverse.injective (g := fderiv ℝ g (f a))
    fun x => DFunLike.congr_fun (h1.unique h2) x

/-- Two such maps side by side. -/
private theorem Immersed_idm.prodMap {f : A → B} {g : E → F} {a : A} {e : E}
    (hf : Immersed_idm f a) (hg : Immersed_idm g e) :
    Immersed_idm (fun p : A × E => (f p.1, g p.2)) (a, e) := by
  obtain ⟨f', hf, hf'⟩ := hf
  obtain ⟨g', hg, hg'⟩ := hg
  exact ⟨f'.prodMap g', hf.prodMap (p := (a, e)) hg, hf'.prodMap hg'⟩

/-- Finitely many such maps side by side. -/
private theorem Immersed_idm.piMap {ι : Type*} [Fintype ι] {A B : ι → Type*}
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)] [∀ i, NormedAddCommGroup (B i)]
    [∀ i, NormedSpace ℝ (B i)] {f : ∀ i, A i → B i} {a : ∀ i, A i}
    (h : ∀ i, Immersed_idm (f i) (a i)) :
    Immersed_idm (fun (x : ∀ i, A i) i => f i (x i)) a := by
  choose f' hf hf' using h
  refine ⟨ContinuousLinearMap.pi fun i => (f' i).comp (ContinuousLinearMap.proj i),
    hasStrictFDerivAt_pi.2 fun i => ?_, fun x y hxy => funext fun i => hf' i (congrFun hxy i)⟩
  exact HasStrictFDerivAt.comp (g := f i) a (hf i)
    (ContinuousLinearMap.proj (R := ℝ) (φ := A) i).hasStrictFDerivAt

/-- Such a map after an injective linear map. -/
private theorem Immersed_idm.comp_linear {f : A → B} (l : C →L[ℝ] A) (hl : Function.Injective l)
    (h : Immersed_idm f 0) : Immersed_idm (fun x => f (l x)) 0 := by
  obtain ⟨f', hf, hf'⟩ := h
  rw [← map_zero l] at hf
  exact ⟨f'.comp l, HasStrictFDerivAt.comp (g := f) (0 : C) hf l.hasStrictFDerivAt, hf'.comp hl⟩

/-- **The group acts first on one coordinate:** let `f` be such a map with `f 0 = b`, and let `C`
have a strict derivative at `(0, b)`, with `C (0, ·)` injective to first order and `Y = 0` for all
directions `(Y, η)` that do not move the point. Then `(Y, x) ↦ C (Y, f x)` is such a map. -/
private theorem Immersed_idm.act {f : A → B} {b : B} (h : Immersed_idm f 0) (hb : f 0 = b)
    {C : E × B → F} {C' : E × B →L[ℝ] F} (hC : HasStrictFDerivAt C C' (0, b))
    (h1 : ∀ Y η, C' (Y, η) = 0 → Y = 0) (h2 : ∀ η, C' (0, η) = 0 → η = 0) :
    Immersed_idm (fun p : E × A => C (p.1, f p.2)) 0 := by
  obtain ⟨f', hf, hf'⟩ := h
  have hin : HasStrictFDerivAt (fun p : E × A => (p.1, f p.2))
      ((ContinuousLinearMap.id ℝ E).prodMap f') (0 : E × A) :=
    (hasStrictFDerivAt_id (0 : E)).prodMap (p := (0 : E × A)) hf
  have hC0 : HasStrictFDerivAt C C' ((0 : E × A).1, f (0 : E × A).2) := by
    show HasStrictFDerivAt C C' (0, f 0)
    rw [hb]
    exact hC
  refine ⟨C'.comp ((ContinuousLinearMap.id ℝ E).prodMap f'),
    HasStrictFDerivAt.comp (g := C) (0 : E × A) hC0 hin, ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have hp' : C' (p.1, f' p.2) = 0 := hp
  have hY := h1 _ _ hp'
  rw [hY] at hp'
  exact Prod.ext hY (hf' ((h2 _ hp').trans (map_zero f').symm))

end Immersed

/-! ### The changes of the connection parameters -/

section Move

variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup B]
  [NormedSpace ℝ B]

/-- **The change of the parameters `(φ, β, α)` of a gate** with the scale `α + a`, the bias `β + b`,
and the matrix for which `(α + a) φ' = α φ + k`. -/
private noncomputable def moveGate_idm (γ ζ : V × B × ℝ) : V × B × ℝ :=
  ((γ.2.2 + ζ.2.2)⁻¹ • (γ.2.2 • γ.1 + ζ.1), γ.2.1 + ζ.2.1, γ.2.2 + ζ.2.2)

omit [NormedSpace ℝ B] in
/-- `(α + a) φ' = α φ + k`. -/
private theorem smul_moveGate_idm (γ : V × B × ℝ) {ζ : V × B × ℝ} (h : γ.2.2 + ζ.2.2 ≠ 0) :
    (moveGate_idm γ ζ).2.2 • (moveGate_idm γ ζ).1 = γ.2.2 • γ.1 + ζ.1 :=
  smul_inv_smul₀ h _

omit [NormedSpace ℝ B] in
/-- The change with zero numbers is the identity, if the scale does not vanish. -/
private theorem moveGate_zero_idm {γ : V × B × ℝ} (h : γ.2.2 ≠ 0) : moveGate_idm γ 0 = γ := by
  refine Prod.ext ?_ (Prod.ext (add_zero _) (add_zero _))
  show (γ.2.2 + 0)⁻¹ • (γ.2.2 • γ.1 + 0) = γ.1
  rw [add_zero, add_zero, inv_smul_smul₀ h]

/-- **These changes have an injective derivative at `0`:** `k`, `b` and `a` can be read off from the
new parameters, `k = (α + a) φ' - α φ`. -/
private theorem immersed_moveGate_idm {γ : V × B × ℝ} (h : γ.2.2 ≠ 0) :
    Immersed_idm (moveGate_idm γ) 0 := by
  -- the three components of `ζ` and of the new parameters
  have h1 : AnalyticAt ℝ (fun ζ : V × B × ℝ => ζ.1) 0 := analyticAt_fst
  have h2 : AnalyticAt ℝ (fun ζ : V × B × ℝ => ζ.2.1) 0 := analyticAt_fst.comp analyticAt_snd
  have h3 : AnalyticAt ℝ (fun ζ : V × B × ℝ => ζ.2.2) 0 := analyticAt_snd.comp analyticAt_snd
  have hα : AnalyticAt ℝ (fun ζ : V × B × ℝ => γ.2.2 + ζ.2.2) 0 := analyticAt_const.fun_add h3
  have hne : γ.2.2 + (0 : V × B × ℝ).2.2 ≠ 0 := by
    show γ.2.2 + 0 ≠ 0
    rwa [add_zero]
  have hf : AnalyticAt ℝ (moveGate_idm γ) 0 :=
    ((hα.fun_inv hne).fun_smul (analyticAt_const.fun_add h1)).prod
      ((analyticAt_const.fun_add h2).prod hα)
  refine Immersed_idm.of_leftInverse (g := fun δ : V × B × ℝ =>
    (δ.2.2 • δ.1 - γ.2.2 • γ.1, δ.2.1 - γ.2.1, δ.2.2 - γ.2.2)) hf.hasStrictFDerivAt ?_ ?_
  · have d1 : DifferentiableAt ℝ (fun δ : V × B × ℝ => δ.1) (moveGate_idm γ 0) :=
      differentiableAt_fst
    have d2 : DifferentiableAt ℝ (fun δ : V × B × ℝ => δ.2.1) (moveGate_idm γ 0) :=
      differentiableAt_snd.fst
    have d3 : DifferentiableAt ℝ (fun δ : V × B × ℝ => δ.2.2) (moveGate_idm γ 0) :=
      differentiableAt_snd.snd
    exact ((d3.smul d1).sub_const _).prodMk ((d2.sub_const _).prodMk (d3.sub_const _))
  · -- near `0` the new scale does not vanish
    filter_upwards [hα.continuousAt.eventually_ne hne] with ζ hζ
    refine Prod.ext ?_ (Prod.ext (add_sub_cancel_left _ _) (add_sub_cancel_left _ _))
    exact (congrArg (fun v => v - γ.2.2 • γ.1) (smul_moveGate_idm γ hζ)).trans
      (add_sub_cancel_left _ _)

end Move

/-- **The changes of the connection parameters of a layer.** -/
private noncomputable def moveGates_idm (g ζ : GateIn n d) : GateIn n d :=
  (moveGate_idm g.1 ζ.1, moveGate_idm g.2.1 ζ.2.1, moveGate_idm g.2.2 ζ.2.2)

/-- The three scales of a layer do not vanish. -/
private def ScalesNe_idm (g : GateIn n d) : Prop :=
  g.1.2.2 ≠ 0 ∧ g.2.1.2.2 ≠ 0 ∧ g.2.2.2.2 ≠ 0

omit [DecidableEq d] in
/-- The changes of a layer have an injective derivative at `0`. -/
private theorem immersed_moveGates_idm {g : GateIn n d} (h : ScalesNe_idm g) :
    Immersed_idm (moveGates_idm g) 0 :=
  (immersed_moveGate_idm h.1).prodMap
    ((immersed_moveGate_idm h.2.1).prodMap (immersed_moveGate_idm h.2.2))

omit [DecidableEq d] in
/-- At `0` they are the identity. -/
private theorem moveGates_zero_idm {g : GateIn n d} (h : ScalesNe_idm g) :
    moveGates_idm g 0 = g :=
  Prod.ext (moveGate_zero_idm h.1)
    (Prod.ext (moveGate_zero_idm h.2.1) (moveGate_zero_idm h.2.2))

/-! ### The redundant directions of a layer -/

/-- A product of two spaces has the sum of their dimensions. -/
private theorem finrank_submodule_prod_idm {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (p : Submodule ℝ V) (q : Submodule ℝ W) :
    Module.finrank ℝ (p.prod q) = Module.finrank ℝ p + Module.finrank ℝ q := by
  rw [(Submodule.prodEquiv p q).finrank_eq, Module.finrank_prod]

/-- The dimension of a space that depends on a condition. -/
private theorem finrank_ite_idm {V : Type*} [AddCommGroup V] [Module ℝ V] (c : Prop) [Decidable c]
    (p q : Submodule ℝ V) : Module.finrank ℝ (if c then p else q : Submodule ℝ V)
      = if c then Module.finrank ℝ p else Module.finrank ℝ q :=
  apply_ite (fun S : Submodule ℝ V => Module.finrank ℝ S) _ _ _

/-- The matrices `φ` all of whose rows, arranged in a matrix, lie in the space `S`. -/
private def rowsIn_idm (p : Type) (S : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Submodule ℝ (Matrix p (Fin n × Fin n) ℝ) where
  carrier := {φ | ∀ j, logitRow φ j ∈ S}
  zero_mem' := fun _ => S.zero_mem
  add_mem' := fun h h' j => S.add_mem (h j) (h' j)
  smul_mem' := fun c _ h j => S.smul_mem c (h j)

/-- Such a matrix is one element of `S` for every row. -/
private theorem finrank_rowsIn_idm (p : Type) [Fintype p]
    (S : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
    Module.finrank ℝ (rowsIn_idm p S) = Fintype.card p * Module.finrank ℝ S := by
  let e : rowsIn_idm p S ≃ₗ[ℝ] (p → S) :=
    { toFun := fun φ j => ⟨logitRow φ.1 j, φ.2 j⟩
      invFun := fun X => ⟨Matrix.of fun j e => (X j).1 e.1 e.2, fun j => (X j).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- The sum of the blocks as a linear map. -/
private def blockSumLin_idm (n : ℕ) (d c : Type) :
    Matrix (Fin n × d) c ℝ →ₗ[ℝ] Matrix d c ℝ where
  toFun := blockSum
  map_add' φ φ' := by
    ext j e
    simp only [blockSum, Matrix.add_apply, Matrix.of_apply, Finset.sum_add_distrib]
  map_smul' a φ := by
    ext j e
    simp only [blockSum, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Finset.mul_sum,
      RingHom.id_apply]

omit [DecidableEq d] in
/-- The matrices whose blocks add up to zero have the dimension `n (n - 1) d` for `n` columns. -/
private theorem finrank_ker_blockSum_idm (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (blockSumLin_idm n d (Fin n)))
      = n * (n - 1) * Fintype.card d := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 := LinearMap.finrank_range_add_finrank_ker (blockSumLin_idm n d (Fin n))
  -- the map is onto: `n` equal blocks `φ̄ / n` add up to `φ̄`
  have h2 : LinearMap.range (blockSumLin_idm n d (Fin n)) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun φ => ⟨blockConst n φ, ?_⟩
    show blockSum (blockConst n φ) = φ
    ext j e
    simp only [blockSum, blockConst, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn0
  rw [h2, finrank_top, Module.finrank_matrix, Module.finrank_matrix, Module.finrank_self,
    Fintype.card_prod, Fintype.card_fin] at h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  nlinarith

/-- The redundant directions `(k, b, a)` of a read or write gate: no bias, any scale `a`, and in
the first layer the matrices `k` whose blocks add up to zero, in the others `k = 0`. -/
private noncomputable def gateRed_idm (n : ℕ) (d : Type) (first : Prop) [Decidable first] :
    Submodule ℝ (Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ) :=
  (if first then LinearMap.ker (blockSumLin_idm n d (Fin n)) else ⊥).prod
    ((⊥ : Submodule ℝ (Fin n → ℝ)).prod ⊤)

/-- The redundant logits: all of them in the first and in the last layer, and `𝒦` in the others. -/
private def logitRed_idm (n : ℕ) (ends : Prop) [Decidable ends] :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  if ends then ⊤ else trivialLogits n

/-- **The redundant directions of the connection parameters** of the layer `ℓ`. -/
private noncomputable def layerRed_idm (n : ℕ) (d : Type) (ℓ : Fin L) :
    Submodule ℝ (GateIn n d) :=
  (gateRed_idm n d ((ℓ : ℕ) = 0)).prod ((gateRed_idm n d ((ℓ : ℕ) = 0)).prod
    ((rowsIn_idm (Fin n × d) (logitRed_idm n ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L))).prod
      ((logitRed_idm n ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L)).prod ⊤)))

omit [DecidableEq d] in
/-- The redundant directions of a gate have the dimension `1`, and `n (n - 1) d` more in the first
layer. -/
private theorem finrank_gateRed_idm (hn : 1 ≤ n) (first : Prop) [Decidable first] :
    Module.finrank ℝ (gateRed_idm n d first)
      = (if first then n * (n - 1) * Fintype.card d else 0) + 1 := by
  rw [gateRed_idm, finrank_submodule_prod_idm, finrank_submodule_prod_idm, finrank_ite_idm,
    finrank_ker_blockSum_idm hn, finrank_bot, finrank_bot, finrank_top, Module.finrank_self,
    zero_add]

/-- The redundant logits form a space of dimension `n²` or `2n - 1`. -/
private theorem finrank_logitRed_idm (n : ℕ) (ends : Prop) [Decidable ends] :
    Module.finrank ℝ (logitRed_idm n ends) = if ends then n ^ 2 else 2 * n - 1 := by
  rw [logitRed_idm, finrank_ite_idm, finrank_trivialLogits, finrank_top, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, mul_one, pow_two]

omit [DecidableEq d] in
/-- **The redundant directions of the layer `ℓ` form a space of dimension `layerRedundant`.** -/
private theorem finrank_layerRed_idm (hn : 1 ≤ n) (ℓ : Fin L) :
    Module.finrank ℝ (layerRed_idm n d ℓ) = layerRedundant n (Fintype.card d) L ℓ := by
  rw [layerRed_idm, finrank_submodule_prod_idm, finrank_submodule_prod_idm,
    finrank_submodule_prod_idm, finrank_submodule_prod_idm, finrank_rowsIn_idm,
    finrank_gateRed_idm hn, finrank_logitRed_idm, finrank_top, Module.finrank_self,
    Fintype.card_prod, Fintype.card_fin, layerRedundant]
  split_ifs <;> ring

omit [DecidableEq d] in
/-- **The redundant directions of a read or write gate give the same gates.** -/
private theorem sameGate_moveGate_idm {first : Prop} [Decidable first]
    {γ ζ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ} (hζ : ζ ∈ gateRed_idm n d first)
    (hα : γ.2.2 + ζ.2.2 ≠ 0) : SameGate first γ (moveGate_idm γ ζ) := by
  obtain ⟨h1, h2, -⟩ := hζ
  -- `α' φ' = α φ + k`
  have hφ : ∀ p i, (moveGate_idm γ ζ).2.2 * (moveGate_idm γ ζ).1 p i
      = γ.2.2 * γ.1 p i + ζ.1 p i := fun p i =>
    congrFun (congrFun (smul_moveGate_idm γ hα) p) i
  refine ⟨?_, fun hf a i => ?_, fun hf => ?_⟩
  · show γ.2.1 + ζ.2.1 = γ.2.1
    rw [show ζ.2.1 = 0 from h2, add_zero]
  · -- the blocks of `k` add up to zero
    rw [ite_eq_left hf] at h1
    have h1' : blockSum ζ.1 = 0 := h1
    have h0 : ∑ s, ζ.1 (s, a) i = 0 := congrFun (congrFun h1' a) i
    simp only [hφ, Finset.sum_add_distrib, h0, add_zero]
  · rw [ite_eq_right hf] at h1
    have h0 : ζ.1 = 0 := h1
    refine (smul_moveGate_idm γ hα).trans ?_
    rw [h0, add_zero]

omit [DecidableEq d] in
/-- **The redundant directions of the mixing matrix give the same doubly stochastic matrices.** -/
private theorem sameMixing_moveGate_idm
    {γ ζ : Matrix (Fin n × d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ}
    (hk : ∀ x, logitRow ζ.1 x ∈ trivialLogits n) (hb : ζ.2.1 ∈ trivialLogits n)
    (hα : γ.2.2 + ζ.2.2 ≠ 0) : SameMixing γ (moveGate_idm γ ζ) := by
  refine ⟨?_, fun x => ?_⟩
  · show γ.2.1 + ζ.2.1 - γ.2.1 ∈ trivialLogits n
    rwa [add_sub_cancel_left]
  · -- the rows of `α' φ' - α φ` are those of `k`
    convert hk x using 1
    ext r m
    have h := congrFun (congrFun (smul_moveGate_idm γ hα) x) (r, m)
    exact (congrArg (fun s => s - γ.2.2 * γ.1 x (r, m)) h).trans (add_sub_cancel_left _ _)

omit [DecidableEq d] in
/-- **The redundant directions of a layer give the same connections.** -/
private theorem sameGates_moveGates_idm {ℓ : Fin L} {g ζ : GateIn n d}
    (hζ : ζ ∈ layerRed_idm n d ℓ) (h1 : g.1.2.2 + ζ.1.2.2 ≠ 0) (h2 : g.2.1.2.2 + ζ.2.1.2.2 ≠ 0)
    (h3 : g.2.2.2.2 + ζ.2.2.2.2 ≠ 0) : SameGates ℓ g (moveGates_idm g ζ) := by
  obtain ⟨k1, k2, k3, k4, -⟩ := hζ
  refine ⟨sameGate_moveGate_idm k1 h1, sameGate_moveGate_idm k2 h2, ?_⟩
  by_cases h : (ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L
  · exact h.imp_right Or.inl
  · refine Or.inr (Or.inr (sameMixing_moveGate_idm (fun x => ?_) ?_ h3))
    · have := k3 x
      rwa [logitRed_idm, ite_eq_right h] at this
    · have := k4
      rwa [SetLike.mem_coe, logitRed_idm, ite_eq_right h] at this

omit [DecidableEq d] in
/-- Near `0` the changes along the redundant directions give the same connections. -/
private theorem eventually_sameGates_idm (ℓ : Fin L) {g : GateIn n d} (h : ScalesNe_idm g) :
    ∀ᶠ ζ : layerRed_idm n d ℓ in 𝓝 0, SameGates ℓ g (moveGates_idm g ζ) := by
  -- near `0` the new scales do not vanish
  have key : ∀ (l : layerRed_idm n d ℓ → ℝ) (a : ℝ), Continuous l → l 0 = 0 → a ≠ 0 →
      ∀ᶠ ζ in 𝓝 0, a + l ζ ≠ 0 := fun l a hl h0 ha =>
    (continuousAt_const.add hl.continuousAt).eventually_ne (by
      show a + l 0 ≠ 0
      rwa [h0, add_zero])
  have hs : Continuous fun ζ : layerRed_idm n d ℓ => (ζ : GateIn n d) := continuous_subtype_val
  filter_upwards [key _ _ (hs.fst.snd.snd) rfl h.1, key _ _ (hs.snd.fst.snd.snd) rfl h.2.1,
    key _ _ (hs.snd.snd.snd.snd) rfl h.2.2] with ζ h1 h2 h3
  exact sameGates_moveGates_idm ζ.2 h1 h2 h3

/-! ### The change of basis `exp Y` -/

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The first component of an analytic map is analytic. -/
private theorem analytic_fst_idm {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : P → A × B} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun x => (f x).1) Set.univ :=
  analyticOnNhd_fst.comp hf (Set.mapsTo_univ _ _)

/-- The second component of an analytic map is analytic. -/
private theorem analytic_snd_idm {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : P → A × B} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun x => (f x).2) Set.univ :=
  analyticOnNhd_snd.comp hf (Set.mapsTo_univ _ _)

/-- A family of products `R (M_i)` is analytic, where `R` and the matrices `M_i` are. -/
private theorem analytic_mul_family_idm {ι a b c : Type*} [Fintype ι] [Fintype a] [Fintype b]
    [Fintype c] {R : P → Matrix a b ℝ} {M : P → ι → Matrix b c ℝ}
    (hR : AnalyticOnNhd ℝ R Set.univ) (hM : AnalyticOnNhd ℝ M Set.univ) :
    AnalyticOnNhd ℝ (fun x => fun i => R x * M x i) Set.univ :=
  AnalyticOnNhd.pi fun i => Skips.analyticOnNhd_matrix_mul hR (analyticOnNhd_pi_iff.1 hM i)

/-- **The change of basis (2) of the weights of a layer** with the matrix `Q` in the place of `G`
and `R` in the place of `G⁻¹`. -/
private noncomputable def cobWt_idm (Q R : Matrix d d ℝ) :
    (κ : LayerKind T) → (κ.spec d).Wt → (κ.spec d).Wt
  | LayerKind.attention _sees _H _dh _K _b _Rot => fun q =>
      ((fun i => R * q.1.1 i, fun i => R * q.1.2.1 i, fun i => R * q.1.2.2 i), q.2 * Q)
  | LayerKind.tanh hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => (R * q.1, q.2 * Q)
  | LayerKind.gelu hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => (R * q.1, q.2 * Q)
  | LayerKind.swiglu _hid => fun q => ((R * q.1.1, R * q.1.2), q.2 * Q)
  | LayerKind.geglu _hid => fun q => ((R * q.1.1, R * q.1.2), q.2 * Q)
  | LayerKind.mla _sees _H _dh _dc _dq _dR _K _Rot _ν _ν' => fun q =>
      ((R * MlaIn.DKV q.1, R * MlaIn.DQ q.1, R * MlaIn.KR q.1, MlaIn.UQ q.1, MlaIn.UK q.1,
        MlaIn.UV q.1, MlaIn.QR q.1), q.2 * Q)
  | LayerKind.mlaDirect _sees _H _dh _dc _dR _K _Rot _ν => fun q =>
      ((R * DirectIn.DKV q.1, R * DirectIn.KR q.1, fun i => R * DirectIn.Q q.1 i,
        DirectIn.UK q.1, DirectIn.UV q.1, fun i => R * DirectIn.QR q.1 i), q.2 * Q)

omit [DecidableEq T] in
/-- With `Q = G` and `R = G⁻¹` it is the change of basis. -/
private theorem cobWt_eq_idm (G : Matrix d d ℝ) (κ : LayerKind T) (q : (κ.spec d).Wt) :
    cobWt_idm G G⁻¹ κ q = κ.changeBasis G q := by
  cases κ <;> rfl

omit [DecidableEq T] [DecidableEq d] in
/-- It is analytic in `Q`, `R` and the weights. -/
private theorem analytic_cobWt_idm (κ : LayerKind T) {Q R : P → Matrix d d ℝ}
    {q : P → (κ.spec d).Wt} (hQ : AnalyticOnNhd ℝ Q Set.univ) (hR : AnalyticOnNhd ℝ R Set.univ)
    (hq : AnalyticOnNhd ℝ q Set.univ) :
    AnalyticOnNhd ℝ (fun x => cobWt_idm (Q x) (R x) κ (q x)) Set.univ := by
  have h1 := analytic_fst_idm hq
  have hw := Skips.analyticOnNhd_matrix_mul (analytic_snd_idm hq) hQ
  cases κ with
  | attention sees H dh K b Rot =>
    have h2 := analytic_snd_idm h1
    exact ((analytic_mul_family_idm hR (analytic_fst_idm h1)).prod
      ((analytic_mul_family_idm hR (analytic_fst_idm h2)).prod
        (analytic_mul_family_idm hR (analytic_snd_idm h2)))).prod hw
  | tanh hid => exact (Skips.analyticOnNhd_matrix_mul hR h1).prod hw
  | gelu hid => exact (Skips.analyticOnNhd_matrix_mul hR h1).prod hw
  | swiglu hid =>
    exact ((Skips.analyticOnNhd_matrix_mul hR (analytic_fst_idm h1)).prod
      (Skips.analyticOnNhd_matrix_mul hR (analytic_snd_idm h1))).prod hw
  | geglu hid =>
    exact ((Skips.analyticOnNhd_matrix_mul hR (analytic_fst_idm h1)).prod
      (Skips.analyticOnNhd_matrix_mul hR (analytic_snd_idm h1))).prod hw
  | mla sees H dh dc dq dR K Rot ν ν' =>
    have h2 := analytic_snd_idm h1
    have h3 := analytic_snd_idm h2
    exact ((Skips.analyticOnNhd_matrix_mul hR (analytic_fst_idm h1)).prod
      ((Skips.analyticOnNhd_matrix_mul hR (analytic_fst_idm h2)).prod
        ((Skips.analyticOnNhd_matrix_mul hR (analytic_fst_idm h3)).prod
          (analytic_snd_idm h3)))).prod hw
  | mlaDirect sees H dh dc dR K Rot ν =>
    have h2 := analytic_snd_idm h1
    have h3 := analytic_snd_idm h2
    have h4 := analytic_snd_idm h3
    have h5 := analytic_snd_idm h4
    exact ((Skips.analyticOnNhd_matrix_mul hR (analytic_fst_idm h1)).prod
      ((Skips.analyticOnNhd_matrix_mul hR (analytic_fst_idm h2)).prod
        ((analytic_mul_family_idm hR (analytic_fst_idm h3)).prod
          ((analytic_fst_idm h4).prod ((analytic_fst_idm h5).prod
            (analytic_mul_family_idm hR (analytic_snd_idm h5))))))).prod hw

omit [DecidableEq d] in
/-- The matrix `I_n ⊗ G^⊤` is analytic in `G`. -/
private theorem analytic_kron_idm {Q : P → Matrix d d ℝ} (hQ : AnalyticOnNhd ℝ Q Set.univ) :
    AnalyticOnNhd ℝ (fun x => (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (Q x)ᵀ) Set.univ := by
  -- it is linear in `G`
  let l : Matrix d d ℝ →ₗ[ℝ] Matrix (Fin n × d) (Fin n × d) ℝ :=
    { toFun := fun G => (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Gᵀ
      map_add' := fun G G' => by rw [Matrix.transpose_add, Matrix.kronecker_add]
      map_smul' := fun c G => by
        rw [Matrix.transpose_smul, Matrix.kronecker_smul, RingHom.id_apply] }
  exact ((LinearMap.toContinuousLinearMap l).analyticOnNhd _).comp hQ (Set.mapsTo_univ _ _)

omit [DecidableEq d] in
/-- The change of basis of the connection parameters is analytic in `G` and in the parameters. -/
private theorem analytic_gates_idm {Q : P → Matrix d d ℝ} {g : P → GateIn n d}
    (hQ : AnalyticOnNhd ℝ Q Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ) :
    AnalyticOnNhd ℝ (fun x => GateIn.changeBasis (Q x) (g x)) Set.univ := by
  have hK := analytic_kron_idm (n := n) hQ
  have h1 := analytic_fst_idm hg
  have h2 := analytic_fst_idm (analytic_snd_idm hg)
  have h3 := analytic_snd_idm (analytic_snd_idm hg)
  exact ((Skips.analyticOnNhd_matrix_mul hK (analytic_fst_idm h1)).prod (analytic_snd_idm h1)).prod
    (((Skips.analyticOnNhd_matrix_mul hK (analytic_fst_idm h2)).prod (analytic_snd_idm h2)).prod
      ((Skips.analyticOnNhd_matrix_mul hK (analytic_fst_idm h3)).prod (analytic_snd_idm h3)))

end Analytic

/-- The middle part of the parameters of an mHC network: the weights of the layers and their
connection parameters. -/
private abbrev Mid_idm (κ : Fin L → LayerKind T) (d : Type) [Fintype d] (n : ℕ) : Type :=
  (LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)

/-- **The change of basis of the network with the matrix `exp Y`,** for the middle part `m`. -/
private noncomputable def cobNet_idm (κ : Fin L → LayerKind T) (E : Matrix dIn d ℝ)
    (D : Matrix d dOut ℝ) (p : Matrix d d ℝ × Mid_idm κ d n) :
    NetParams d dIn dOut (Mid_idm κ d n) :=
  (E * NormedSpace.exp p.1, (fun ℓ => (κ ℓ).changeBasis (NormedSpace.exp p.1) (p.2.1 ℓ),
    fun ℓ => (p.2.2 ℓ).changeBasis (NormedSpace.exp p.1)), (NormedSpace.exp p.1)⁻¹ * D)

/-- `Y ↦ (exp Y, (exp Y)⁻¹)` has a strict derivative at `0`. -/
private theorem hasStrictFDerivAt_exp_idm : ∃ e' : Matrix d d ℝ →L[ℝ] Matrix d d ℝ × Matrix d d ℝ,
    HasStrictFDerivAt (fun Y : Matrix d d ℝ => (NormedSpace.exp Y, (NormedSpace.exp Y)⁻¹)) e' 0
      ∧ ∀ Y, (e' Y).1 = Y := by
  have h1 := Skips.hasStrictFDerivAt_matrix_exp_zero (d := d)
  -- `(exp Y)⁻¹ = exp (-Y)`
  have h2 : HasStrictFDerivAt (fun Y : Matrix d d ℝ => NormedSpace.exp (-Y))
      ((ContinuousLinearMap.id ℝ (Matrix d d ℝ)).comp (-ContinuousLinearMap.id ℝ _)) 0 := by
    have hg : HasStrictFDerivAt (fun Y : Matrix d d ℝ => NormedSpace.exp Y)
        (ContinuousLinearMap.id ℝ (Matrix d d ℝ))
        ((-ContinuousLinearMap.id ℝ (Matrix d d ℝ)) 0) := by
      rw [map_zero]
      exact h1
    exact hg.comp (0 : Matrix d d ℝ) (-ContinuousLinearMap.id ℝ (Matrix d d ℝ)).hasStrictFDerivAt
  simp only [Matrix.exp_neg] at h2
  exact ⟨_, h1.prodMk h2, fun _ => rfl⟩

/-- The derivative of a coordinate `r (C p)` that depends on the first argument alone. -/
private theorem deriv_coord_fst_idm {A M P F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {C : A × M → P} {C' : A × M →L[ℝ] P} {a : A} {m : M}
    (hC : HasStrictFDerivAt C C' (a, m)) (r : P →L[ℝ] F) {e : A → F} {e' : A →L[ℝ] F}
    (he : HasFDerivAt e e' a) (h : ∀ p, r (C p) = e p.1) (Y : A) (η : M) :
    r (C' (Y, η)) = e' Y := by
  have h1 : HasFDerivAt (fun p => r (C p)) (r.comp C') (a, m) :=
    HasFDerivAt.comp (g := r) (a, m) r.hasFDerivAt hC.hasFDerivAt
  have h2 : HasFDerivAt (fun p : A × M => e p.1) (e'.comp (ContinuousLinearMap.fst ℝ A M))
      (a, m) := HasFDerivAt.comp (g := e) (a, m) he hasFDerivAt_fst
  simp only [h] at h1
  exact DFunLike.congr_fun (h1.unique h2) (Y, η)

/-- The derivative of a coordinate `r (C (a, m'))` that is `m'`. -/
private theorem deriv_coord_snd_idm {A M P : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {C : A × M → P} {C' : A × M →L[ℝ] P} {a : A} {m : M} (hC : HasStrictFDerivAt C C' (a, m))
    (r : P →L[ℝ] M) (h : ∀ m', r (C (a, m')) = m') (η : M) : r (C' (0, η)) = η := by
  have h1 : HasFDerivAt (fun m' => r (C (a, m')))
      (r.comp (C'.comp (ContinuousLinearMap.inr ℝ A M))) m :=
    HasFDerivAt.comp (g := r) m r.hasFDerivAt
      (HasFDerivAt.comp (g := C) m hC.hasFDerivAt (hasFDerivAt_prodMk_right a m))
  simp only [h] at h1
  exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id m)) η

omit [DecidableEq T] in
/-- The change of basis with the identity matrix leaves the weights of a layer. -/
private theorem changeBasis_one_idm (κ : LayerKind T) (q : (κ.spec d).Wt) :
    κ.changeBasis 1 q = q := by
  rw [← cobWt_eq_idm, inv_one]
  cases κ <;> simp only [cobWt_idm, Matrix.one_mul, Matrix.mul_one] <;> rfl

/-- The change of basis with the identity matrix leaves the connection parameters. -/
private theorem gates_changeBasis_one_idm (g : GateIn n d) : g.changeBasis 1 = g := by
  simp only [GateIn.changeBasis, Matrix.transpose_one, Matrix.one_kronecker_one, Matrix.one_mul]

omit [DecidableEq T] [Fintype dIn] [Fintype dOut] in
/-- At `Y = 0` the network stays. -/
private theorem cobNet_zero_idm (κ : Fin L → LayerKind T) (E : Matrix dIn d ℝ)
    (D : Matrix d dOut ℝ) (m : Mid_idm κ d n) :
    cobNet_idm κ E D (0, m) = ((E, m, D) : NetParams d dIn dOut (Mid_idm κ d n)) := by
  simp only [cobNet_idm, NormedSpace.exp_zero, inv_one, changeBasis_one_idm,
    gates_changeBasis_one_idm, Matrix.mul_one, Matrix.one_mul]
  rfl

omit [DecidableEq T] in
/-- **The change of basis `exp Y` has a strict derivative at `Y = 0`:** in the direction `(Y, η)`
the embedding moves along `E Y`, and for `Y = 0` the middle part moves along `η`. -/
private theorem hasStrictFDerivAt_cobNet_idm (κ : Fin L → LayerKind T) (E : Matrix dIn d ℝ)
    (D : Matrix d dOut ℝ) (m : Mid_idm κ d n) :
    ∃ C' : (Matrix d d ℝ × Mid_idm κ d n) →L[ℝ] NetParams d dIn dOut (Mid_idm κ d n),
      HasStrictFDerivAt (cobNet_idm κ E D) C' (0, m) ∧ (∀ Y η, (C' (Y, η)).1 = E * Y)
        ∧ ∀ η, (C' (0, η)).2.1 = η := by
  obtain ⟨e', he, he'⟩ := hasStrictFDerivAt_exp_idm (d := d)
  -- with `Q = exp Y` and `R = (exp Y)⁻¹` the new parameters are analytic in `(Q, R, m)`
  let B : (Matrix d d ℝ × Matrix d d ℝ) × Mid_idm κ d n → NetParams d dIn dOut (Mid_idm κ d n) :=
    fun p => (E * p.1.1, (fun ℓ => cobWt_idm p.1.1 p.1.2 (κ ℓ) (p.2.1 ℓ),
      fun ℓ => (p.2.2 ℓ).changeBasis p.1.1), p.1.2 * D)
  have hB : AnalyticOnNhd ℝ B Set.univ := by
    have h0 : AnalyticOnNhd ℝ (fun p : (Matrix d d ℝ × Matrix d d ℝ) × Mid_idm κ d n => p)
      Set.univ := analyticOnNhd_id
    have hQ := analytic_fst_idm (analytic_fst_idm h0)
    have hR := analytic_snd_idm (analytic_fst_idm h0)
    have hw := analytic_fst_idm (analytic_snd_idm h0)
    have hg := analytic_snd_idm (analytic_snd_idm h0)
    exact (Skips.analyticOnNhd_matrix_mul analyticOnNhd_const hQ).prod
      (((AnalyticOnNhd.pi fun ℓ => analytic_cobWt_idm (κ ℓ) hQ hR
        (analyticOnNhd_pi_iff.1 hw ℓ)).prod (AnalyticOnNhd.pi fun ℓ =>
          analytic_gates_idm hQ (analyticOnNhd_pi_iff.1 hg ℓ))).prod
        (Skips.analyticOnNhd_matrix_mul hR analyticOnNhd_const))
  have hin : HasStrictFDerivAt (fun p : Matrix d d ℝ × Mid_idm κ d n =>
      ((NormedSpace.exp p.1, (NormedSpace.exp p.1)⁻¹), p.2))
      (e'.prodMap (ContinuousLinearMap.id ℝ _)) (0, m) :=
    he.prodMap (p := ((0 : Matrix d d ℝ), m)) (hasStrictFDerivAt_id m)
  have hBin := HasStrictFDerivAt.comp (g := B) ((0 : Matrix d d ℝ), m)
    (hB _ (Set.mem_univ _)).hasStrictFDerivAt hin
  have hC := hBin.congr_of_eventuallyEq (f₁ := cobNet_idm κ E D)
    (Eventually.of_forall fun p => by
      simp only [B, cobNet_idm, cobWt_eq_idm]
      rfl)
  refine ⟨_, hC, fun Y η => ?_, fun η => ?_⟩
  · -- the embedding `E exp Y`
    let l : Matrix d d ℝ →ₗ[ℝ] Matrix dIn d ℝ :=
      { toFun := fun Y => E * Y
        map_add' := Matrix.mul_add E
        map_smul' := fun c Y => Matrix.mul_smul E c Y }
    have hl : HasFDerivAt (fun Y : Matrix d d ℝ => E * NormedSpace.exp Y)
        ((LinearMap.toContinuousLinearMap l).comp (ContinuousLinearMap.id ℝ _)) 0 :=
      HasFDerivAt.comp (g := LinearMap.toContinuousLinearMap l) (0 : Matrix d d ℝ)
        (LinearMap.toContinuousLinearMap l).hasFDerivAt
        Skips.hasStrictFDerivAt_matrix_exp_zero.hasFDerivAt
    exact deriv_coord_fst_idm hC
      (ContinuousLinearMap.fst ℝ (Matrix dIn d ℝ) (Mid_idm κ d n × Matrix d dOut ℝ)) hl
      (fun _ => rfl) Y η
  · -- the middle part at `Y = 0`
    exact deriv_coord_snd_idm hC
      ((ContinuousLinearMap.fst ℝ (Mid_idm κ d n) (Matrix d dOut ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Matrix dIn d ℝ) (Mid_idm κ d n × Matrix d dOut ℝ)))
      (fun m' => congrArg (fun θ : NetParams d dIn dOut (Mid_idm κ d n) => θ.2.1)
        (cobNet_zero_idm κ E D m')) η

/-! ### Generic weights -/

omit [DecidableEq d] in
/-- **Generic matrices with at least as many rows as columns have independent columns.** -/
private theorem generically_columns_idm {m : Type} [Fintype m]
    (hm : Fintype.card d ≤ Fintype.card m) :
    Generically fun M : Matrix m d ℝ => ∀ Y : Matrix d d ℝ, M * Y = 0 → Y = 0 := by
  classical
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hm
  -- the function `det (Mᵀ M)`
  refine ⟨fun M => (Mᵀ * M).det, ?_, ⟨Matrix.of fun i j => if i = φ j then 1 else 0, ?_⟩,
    fun M hM Y hY => ?_⟩
  · -- it is a polynomial in the entries
    simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.transpose_apply]
    have hent : ∀ (i : m) (j : d), AnalyticOnNhd ℝ (fun M : Matrix m d ℝ => M i j) Set.univ :=
      fun i j => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m => d → ℝ) i)).analyticOnNhd _
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun l _ =>
        (hent l _).mul (hent l _))
  · -- it is `1` at the first `d` columns of the identity
    have h1 : (Matrix.of fun (i : m) (j : d) => if i = φ j then (1 : ℝ) else 0)ᵀ
        * (Matrix.of fun (i : m) (j : d) => if i = φ j then (1 : ℝ) else 0) = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, φ.injective.eq_iff,
        Matrix.one_apply]
    dsimp only
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · -- where it does not vanish, `Mᵀ M` is invertible, and `Mᵀ M Y = 0`
    rw [← Matrix.nonsing_inv_mul_cancel_left (Mᵀ * M) Y (isUnit_iff_ne_zero.2 hM),
      Matrix.mul_assoc Mᵀ, hY, Matrix.mul_zero, Matrix.mul_zero]

/-- A property of a coordinate `l θ` holds at generic points `θ`, if it is generic and `l` is a
linear map onto the space of the coordinate. -/
private theorem generically_coord_idm {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : F → Prop}
    (h : Generically Q) (l : P →ₗ[ℝ] F) (hl : Function.Surjective l) :
    Generically fun p => Q (l p) :=
  h.comp_linearMap (LinearMap.toContinuousLinearMap l) hl

omit [DecidableEq d] in
/-- Generic scales do not vanish. -/
private theorem generically_scales_idm : Generically (ScalesNe_idm (n := n) (d := d)) := by
  -- the product of the three scales
  have h0 : AnalyticOnNhd ℝ (fun g : GateIn n d => g) Set.univ := analyticOnNhd_id
  have h1 := analytic_snd_idm (analytic_snd_idm (analytic_fst_idm h0))
  have h2 := analytic_snd_idm (analytic_snd_idm (analytic_fst_idm (analytic_snd_idm h0)))
  have h3 := analytic_snd_idm (analytic_snd_idm (analytic_snd_idm (analytic_snd_idm h0)))
  refine ⟨fun g => g.1.2.2 * (g.2.1.2.2 * g.2.2.2.2), h1.mul (h2.mul h3),
    ⟨((0, 0, 1), (0, 0, 1), (0, 0, 1)), ?_⟩, fun g hg => ⟨left_ne_zero_of_mul hg,
      left_ne_zero_of_mul (right_ne_zero_of_mul hg), right_ne_zero_of_mul
        (right_ne_zero_of_mul hg)⟩⟩
  show (1 : ℝ) * (1 * 1) ≠ 0
  norm_num

/-- The embedding, as a linear map of the parameters. -/
private def netE_idm (Mid : Type) [NormedAddCommGroup Mid] [NormedSpace ℝ Mid] :
    NetParams d dIn dOut Mid →ₗ[ℝ] Matrix dIn d ℝ where
  toFun θ := θ.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The weights and the connection parameters of the layer `ℓ`, as a linear map of the parameters.
-/
private def netLayer_idm (κ : Fin L → LayerSpec T d) (n : ℕ) (ℓ : Fin L) :
    NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)) →ₗ[ℝ] ((κ ℓ).Wt × GateIn n d) where
  toFun θ := (θ.2.1.1 ℓ, θ.2.1.2 ℓ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- This map is onto. -/
private theorem netLayer_surjective_idm (κ : Fin L → LayerSpec T d) (n : ℕ) (ℓ : Fin L) :
    Function.Surjective (netLayer_idm (dIn := dIn) (dOut := dOut) κ n ℓ) := by
  classical
  intro q
  refine ⟨(0, (Pi.single (M := fun ℓ => (κ ℓ).Wt) ℓ q.1, fun _ => q.2), 0), Prod.ext ?_ rfl⟩
  exact Pi.single_eq_same (M := fun ℓ => (κ ℓ).Wt) ℓ q.1

/-- **The weights at which the named changes near the identity have independent parameters:** the
columns of `E` are independent, the symmetries inside every layer form a family with an injective
derivative, and no scale vanishes. -/
private def Good_idm (κ : Fin L → LayerKind T) (θ : NetParams d dIn dOut (Mid_idm κ d n)) : Prop :=
  (∀ Y : Matrix d d ℝ, θ.1 * Y = 0 → Y = 0) ∧ ∀ ℓ,
    (∃ Φ : (Fin (κ ℓ).sym → ℝ) → ((κ ℓ).spec d).Wt, Immersed_idm Φ 0 ∧ Φ 0 = θ.2.1.1 ℓ
      ∧ ∀ m, (κ ℓ).Inside (θ.2.1.1 ℓ) (Φ m)) ∧ ScalesNe_idm (θ.2.1.2 ℓ)

omit [DecidableEq T] in
/-- Generic weights are good. -/
private theorem generically_good_idm (κ : Fin L → LayerKind T) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t) :
    Generically (Good_idm (n := n) (dIn := dIn) (dOut := dOut) (d := d) κ) := by
  have h1 := generically_coord_idm (generically_columns_idm (d := d) hIn)
    (netE_idm (dOut := dOut) (Mid_idm κ d n)) fun E => ⟨(E, 0, 0), rfl⟩
  -- one layer
  have h2 : ∀ ℓ, Generically fun q : ((κ ℓ).spec d).Wt × GateIn n d =>
      (∃ Φ : (Fin (κ ℓ).sym → ℝ) → ((κ ℓ).spec d).Wt, Immersed_idm Φ 0 ∧ Φ 0 = q.1
        ∧ ∀ m, (κ ℓ).Inside q.1 (Φ m)) ∧ ScalesNe_idm q.2 := fun ℓ =>
    (generically_coord_idm (((κ ℓ).generically_exists_chart hd t (hκ ℓ)).mono
      fun q ⟨Φ, Φ', h, h0, hinj, hin⟩ => (⟨Φ, ⟨Φ', h, hinj⟩, h0, hin⟩ :
        ∃ Φ : (Fin (κ ℓ).sym → ℝ) → ((κ ℓ).spec d).Wt, Immersed_idm Φ 0 ∧ Φ 0 = q
          ∧ ∀ m, (κ ℓ).Inside q (Φ m)))
      (LinearMap.fst ℝ ((κ ℓ).spec d).Wt (GateIn n d)) Prod.fst_surjective).and
        (generically_coord_idm generically_scales_idm
          (LinearMap.snd ℝ ((κ ℓ).spec d).Wt (GateIn n d)) Prod.snd_surjective)
  exact h1.and (Generically.all fun ℓ => generically_coord_idm (h2 ℓ)
    (netLayer_idm (fun ℓ => (κ ℓ).spec d) n ℓ)
    (netLayer_surjective_idm (fun ℓ => (κ ℓ).spec d) n ℓ))

/-! ### The named changes near the identity -/

/-- **The parameters of the named changes near the identity:** an antisymmetric matrix `Y`, the
parameters of the symmetries inside the layers, and the redundant directions of the connection
parameters. -/
private abbrev Changes_idm (κ : Fin L → LayerKind T) (n : ℕ) (d : Type) [Fintype d] : Type :=
  Skips.antisymmetric d × ((∀ ℓ, Fin (κ ℓ).sym → ℝ) × ∀ ℓ : Fin L, layerRed_idm n d ℓ)

omit [Fintype T] [DecidableEq T] in
/-- **Their number is the number of redundant parameters of Theorem 5.** -/
private theorem finrank_changes_idm (κ : Fin L → LayerKind T) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    Module.finrank ℝ (Changes_idm κ n d) = Fintype.card d * (Fintype.card d - 1) / 2
      + ∑ ℓ, (κ ℓ).sym + mhcRedundant n (Fintype.card d) L := by
  rw [Module.finrank_prod, Module.finrank_prod, Skips.finrank_antisymmetric,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype, ← sum_layerRedundant _ _ hL, add_assoc]
  simp only [finrank_layerRed_idm hn, Module.finrank_fin_fun]

omit [DecidableEq T] in
/-- **The named changes near the identity form a family with an injective derivative:** at good
weights `θ` there is a family `Φ` of images of `θ` under the named changes which passes through `θ`.
-/
private theorem exists_family_idm (κ : Fin L → LayerKind T)
    {θ : NetParams d dIn dOut (Mid_idm κ d n)} (h : Good_idm κ θ) :
    ∃ Φ : Changes_idm κ n d → NetParams d dIn dOut (Mid_idm κ d n), Immersed_idm Φ 0 ∧ Φ 0 = θ
      ∧ ∀ᶠ p in 𝓝 0, MhcNamed κ θ (Φ p) := by
  obtain ⟨hE, hlayer⟩ := h
  choose φ hφ hφ0 hin using fun ℓ => (hlayer ℓ).1
  have hα := fun ℓ => (hlayer ℓ).2
  -- the symmetries inside the layers and the changes of the connection parameters
  let Ψ : (∀ ℓ, Fin (κ ℓ).sym → ℝ) × (∀ ℓ : Fin L, layerRed_idm n d ℓ) → Mid_idm κ d n :=
    fun p => (fun ℓ => φ ℓ (p.1 ℓ), fun ℓ => moveGates_idm (θ.2.1.2 ℓ) (p.2 ℓ))
  have hΨ : Immersed_idm Ψ 0 := by
    have h1 : Immersed_idm (fun (x : ∀ ℓ, Fin (κ ℓ).sym → ℝ) ℓ => φ ℓ (x ℓ)) 0 :=
      Immersed_idm.piMap (a := 0) hφ
    have h2 : Immersed_idm (fun (x : ∀ ℓ : Fin L, layerRed_idm n d ℓ) ℓ =>
        moveGates_idm (θ.2.1.2 ℓ) (x ℓ)) 0 :=
      Immersed_idm.piMap (a := 0) fun ℓ => (immersed_moveGates_idm (hα ℓ)).comp_linear
        (layerRed_idm n d ℓ).subtypeL Subtype.val_injective
    exact h1.prodMap h2
  have hΨ0 : Ψ 0 = θ.2.1 :=
    Prod.ext (funext fun ℓ => hφ0 ℓ) (funext fun ℓ => moveGates_zero_idm (hα ℓ))
  -- then the change of basis `exp Y`
  obtain ⟨C', hC, hC1, hC2⟩ := hasStrictFDerivAt_cobNet_idm κ θ.1 θ.2.2 θ.2.1
  have hsub : HasStrictFDerivAt
      (fun p : Skips.antisymmetric d × Mid_idm κ d n => ((p.1 : Matrix d d ℝ), p.2))
      ((Skips.antisymmetric d).subtypeL.prodMap (ContinuousLinearMap.id ℝ _)) (0, θ.2.1) :=
    HasStrictFDerivAt.prodMap (p := ((0 : Skips.antisymmetric d), θ.2.1))
      (Skips.antisymmetric d).subtypeL.hasStrictFDerivAt (hasStrictFDerivAt_id θ.2.1)
  have hC0 := HasStrictFDerivAt.comp (g := cobNet_idm κ θ.1 θ.2.2)
    ((0 : Skips.antisymmetric d), θ.2.1) hC hsub
  refine ⟨fun p => cobNet_idm κ θ.1 θ.2.2 (p.1, Ψ p.2), hΨ.act hΨ0 hC0 (fun Y η hYη => ?_)
    (fun η hη => ?_), ?_, ?_⟩
  · -- `E Y = 0`, so `Y = 0`
    have h1 : C' ((Y : Matrix d d ℝ), η) = 0 := hYη
    refine Subtype.ext (hE _ ((hC1 _ η).symm.trans ?_))
    rw [h1]
    rfl
  · have h1 : C' ((0 : Matrix d d ℝ), η) = 0 := hη
    refine (hC2 η).symm.trans ?_
    rw [h1]
    rfl
  · show cobNet_idm κ θ.1 θ.2.2 (0, Ψ 0) = θ
    rw [hΨ0, cobNet_zero_idm]
    rfl
  · -- near `0` the scales do not vanish, so the connections stay
    have h1 : ∀ ℓ, ∀ᶠ p : Changes_idm κ n d in 𝓝 0,
        SameGates ℓ (θ.2.1.2 ℓ) (moveGates_idm (θ.2.1.2 ℓ) (p.2.2 ℓ)) := fun ℓ => by
      have hc : Continuous fun p : Changes_idm κ n d => p.2.2 ℓ :=
        (continuous_apply ℓ).comp (continuous_snd.comp continuous_snd)
      exact (hc.tendsto' 0 0 rfl).eventually (eventually_sameGates_idm ℓ (hα ℓ))
    filter_upwards [eventually_all.2 h1] with p hp
    exact ⟨NormedSpace.exp (p.1 : Matrix d d ℝ), fun ℓ => φ ℓ (p.2.1 ℓ),
      fun ℓ => moveGates_idm (θ.2.1.2 ℓ) (p.2.2 ℓ),
      Skips.exp_mem_orthogonalGroup_of_transpose_eq_neg p.1.2, fun ℓ => hin ℓ _, hp, rfl⟩

/-- **mHC is locally identifiable:** for almost all weights `θ`, the weights near `θ` with the
function of `θ` are the images of `θ` under the named changes. -/
theorem ae_identifiable_mhc (κ : Fin L → LayerKind T) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ}
    (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).spec d) × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᶠ θ' in 𝓝 θ,
      mhcFam (fun ℓ => (κ ℓ).spec d) (.rms ε) εg n θ'
          = mhcFam (fun ℓ => (κ ℓ).spec d) (.rms ε) εg n θ
        ↔ MhcNamed κ θ θ' := by
  filter_upwards [functionalDimension_mhc κ hε hεg hd hIn hOut t hκ hn hL μ,
    (generically_good_idm (n := n) (dOut := dOut) κ hd hIn t hκ).ae μ] with θ hdim hgood
  -- the named changes near the identity, with as many parameters as Theorem 5 subtracts
  obtain ⟨Φ, ⟨Φ', hΦ, hinj⟩, hΦ0, hnamed⟩ := exists_family_idm κ hgood
  rw [← finrank_changes_idm κ hn hL] at hdim
  have key := exists_mem_orbit_of_fam_eq (fun x => analyticOnNhd_mhcFam (fun ℓ => (κ ℓ).spec d)
    (fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic) (χ := .rms ε) hε hεg n x) hΦ hΦ0 hinj
    (hnamed.mono fun p hp => hp.mhcFam_eq hκ (.rms ε) εg) hdim hnamed
  filter_upwards [key] with θ' hθ'
  refine ⟨fun h => ?_, fun h => h.mhcFam_eq hκ (.rms ε) εg⟩
  -- "no other weights near `θ` have the same function"
  obtain ⟨p, hp, rfl⟩ := hθ' h
  exact hp

end HyperLatent
