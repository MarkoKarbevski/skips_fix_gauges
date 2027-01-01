import GraphNets.General.Fold
import GraphNets.General.Graphs
import GraphNets.General.Moves
import GraphNets.General.Volume

/-!
# Theorem 2 for the metamodel of a supply chain

Paper, Appendix C: "The messages of the metamodel have `80` inputs and go through five layers of
`128` ReLU *units*. Only a matrix reads their sum."

The theorem is about the part that computes the messages. What comes before the messages and what
comes after them are arbitrary functions `first` and `rest` of the other parameters `Q`.

* `messages`, `metamodel`: the messages and the network.
* `ae_funDim_metamodel`: for almost all weights at least `(m + 1) w` parameters are redundant, for
  `m + 1` layers with `w` units.
* `metamodel_numbers`: the messages have `76,416` parameters. In the whole network at least `640`
  parameters are redundant.
-/

-- the spaces of the parameters are products of many parts
set_option synthInstance.maxSize 2000

namespace GraphNets

open Matrix MeasureTheory

variable {ι w κ Q X Y : Type} {m : ℕ} [Fintype ι] [Fintype w] [Fintype κ]

/-- **An input of the metamodel:** `k` edges, each with the node `dst` at which its message arrives,
and any further data. -/
structure MessageGraph (X : Type) where
  n : ℕ
  k : ℕ
  dst : Fin k → Fin n
  data : X

/-- The parameters of the messages: `m + 1` layers of ReLU units. -/
abbrev MessageParams (ι w : Type) (m : ℕ) : Type :=
  ((ι → w → ℝ) × (w → ℝ)) × (Fin m → (w → w → ℝ) × (w → ℝ))

/-- The message for a row `x`. -/
noncomputable def messages (θ : MessageParams ι w m) (x : ι → ℝ) : w → ℝ :=
  Fin.foldl m (fun s l => reluRow (s ᵥ* of (θ.2 l).1 + (θ.2 l).2)) (reluRow (x ᵥ* of θ.1.1 + θ.1.2))

/-- **The metamodel:** the messages are computed from the rows `first`, one for every edge, and
`rest` gets the sum of the messages at every node, times `R`. What comes before the messages and
what comes after them are arbitrary functions `first` and `rest` of the other parameters `Q`. -/
noncomputable def metamodel (first : Q → (G : MessageGraph X) → Fin G.k → ι → ℝ)
    (rest : Q → (G : MessageGraph X) → (Fin G.n → κ → ℝ) → Y)
    (θ : MessageParams ι w m × (w → κ → ℝ) × Q) (G : MessageGraph X) : Y :=
  rest θ.2.2 G fun v => (∑ e ∈ Finset.univ.filter fun e => G.dst e = v,
    messages θ.1 (first θ.2.2 G e)) ᵥ* of θ.2.1

/-! ### The moves -/

/-- **The moves:** unit `i` of layer `l` is multiplied by `exp (t uₗᵢ)`, and the next matrix takes
this up. -/
private noncomputable def metaMove (θ : MessageParams ι w m × (w → κ → ℝ) × Q)
    (u : Fin (m + 1) → w → ℝ) (t : ℝ) : MessageParams ι w m × (w → κ → ℝ) × Q :=
  (((fun i j => Real.exp (t * u 0 j) * θ.1.1.1 i j, fun j => Real.exp (t * u 0 j) * θ.1.1.2 j),
    fun l => (fun i j => Real.exp (t * (u l.succ j - u l.castSucc i)) * (θ.1.2 l).1 i j,
      fun j => Real.exp (t * u l.succ j) * (θ.1.2 l).2 j)),
    fun i k => Real.exp (t * -u (Fin.last m) i) * θ.2.1 i k, θ.2.2)

omit [Fintype w] in
/-- A layer of ReLU units, with a factor for every input and for every unit. -/
private theorem relu_layer {a : Type} [Fintype a] (W : a → w → ℝ) (b : w → ℝ) (r : a → ℝ)
    (u : w → ℝ) (t : ℝ) (s : a → ℝ) :
    reluRow ((fun i => Real.exp (t * r i) * s i)
        ᵥ* (of fun i j => Real.exp (t * (u j - r i)) * W i j) + fun j => Real.exp (t * u j) * b j)
      = fun j => Real.exp (t * u j) * reluRow (s ᵥ* of W + b) j := by
  rw [← reluRow_mul fun j => Real.exp_pos (t * u j)]
  congr 1
  funext j
  simp only [Pi.add_apply, vecMul, dotProduct, of_apply, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_sub, Real.exp_sub]
  field_simp

omit [Fintype κ] in
/-- The moves multiply the units of the last layer by their factors. -/
private theorem messages_metaMove (θ : MessageParams ι w m × (w → κ → ℝ) × Q)
    (u : Fin (m + 1) → w → ℝ) (t : ℝ) (x : ι → ℝ) :
    messages (metaMove θ u t).1 x = fun i => Real.exp (t * u (Fin.last m) i) * messages θ.1 x i :=
  foldl_rel (fun l (s s' : w → ℝ) => s = fun i => Real.exp (t * u l i) * s' i)
    (by simpa [metaMove] using relu_layer θ.1.1.1 θ.1.1.2 0 (u 0) t x)
    fun l s s' h => by subst h; exact relu_layer _ _ _ _ _ _

omit [Fintype κ] in
/-- **The moves keep all outputs.** -/
private theorem metamodel_metaMove (first : Q → (G : MessageGraph X) → Fin G.k → ι → ℝ)
    (rest : Q → (G : MessageGraph X) → (Fin G.n → κ → ℝ) → Y)
    (θ : MessageParams ι w m × (w → κ → ℝ) × Q) (u : Fin (m + 1) → w → ℝ) (t : ℝ)
    (G : MessageGraph X) : metamodel first rest (metaMove θ u t) G = metamodel first rest θ G := by
  simp only [metamodel, messages_metaMove]
  refine congrArg (rest θ.2.2 G) (funext fun v => funext fun k => ?_)
  simp only [metaMove, vecMul, dotProduct, of_apply, Finset.sum_apply, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_neg, Real.exp_neg]
  field_simp

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The velocities of the moves. -/
private noncomputable def metaVel (θ : MessageParams ι w m × (w → κ → ℝ) × Q) :
    (Fin (m + 1) → w → ℝ) →ₗ[ℝ] MessageParams ι w m × (w → κ → ℝ) × Q where
  toFun u := (((fun i j => u 0 j * θ.1.1.1 i j, fun j => u 0 j * θ.1.1.2 j),
    fun l => (fun i j => (u l.succ j - u l.castSucc i) * (θ.1.2 l).1 i j,
      fun j => u l.succ j * (θ.1.2 l).2 j)),
    fun i k => -u (Fin.last m) i * θ.2.1 i k, 0)
  map_add' u v := by
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (funext fun l => Prod.ext ?_ ?_))
      (Prod.ext ?_ (add_zero _).symm) <;> funext <;> simp <;> ring
  map_smul' c u := by
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (funext fun l => Prod.ext ?_ ?_))
      (Prod.ext ?_ (smul_zero _).symm) <;> funext <;> simp <;> ring

omit [FiniteDimensional ℝ Q] in
/-- The velocity of a move. -/
private theorem hasDerivAt_metaMove (θ : MessageParams ι w m × (w → κ → ℝ) × Q)
    (u : Fin (m + 1) → w → ℝ) : HasDerivAt (metaMove θ u) (metaVel θ u) 0 := by
  have h (a y : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (t * a) * y) (a * y) 0 :=
    (hasDerivAt_exp_mul a).mul_const y
  exact .prodMk (.prodMk (.prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h _ _)
    (hasDerivAt_pi.2 fun j => h _ _)) (hasDerivAt_pi.2 fun l => .prodMk
      (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h _ _) (hasDerivAt_pi.2 fun j => h _ _)))
    (.prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => h _ _) (hasDerivAt_const _ _))

omit [Fintype ι] [Fintype w] [Fintype κ] [FiniteDimensional ℝ Q] in
/-- If every column of every matrix has an entry that is not zero, different moves have different
velocities. -/
private theorem metaVel_injective {θ : MessageParams ι w m × (w → κ → ℝ) × Q} {i₀ : ι}
    (h₀ : ∀ j, θ.1.1.1 i₀ j ≠ 0) (h₁ : ∀ l j, (θ.1.2 l).1 j j ≠ 0) :
    Function.Injective (metaVel θ) := by
  refine (injective_iff_map_eq_zero _).2 fun u h => ?_
  simp only [metaVel, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, funext_iff, Pi.zero_apply,
    mul_eq_zero] at h
  obtain ⟨⟨⟨h1, -⟩, h2⟩, -⟩ := h
  refine funext fun l => ?_
  induction l using Fin.induction with
  | zero => exact funext fun j => (h1 i₀ j).resolve_right (h₀ j)
  | succ l ih => exact funext fun j => by simpa [ih, h₁ l j] using (h2 l).1 j j

/-! ### The theorem -/

/-- **Theorem 2 for the metamodel:** for almost all weights at least `(m + 1) w` parameters are
redundant. -/
theorem ae_funDim_metamodel [MeasureSpace Q] [BorelSpace Q] [(volume : Measure Q).IsAddHaarMeasure]
    [Nonempty ι] (first : Q → (G : MessageGraph X) → Fin G.k → ι → ℝ)
    (rest : Q → (G : MessageGraph X) → (Fin G.n → κ → ℝ) → Y) :
    ∀ᵐ θ : MessageParams ι w m × (w → κ → ℝ) × Q, funDim (metamodel first rest) θ
      + (m + 1) * Fintype.card w
        ≤ Module.finrank ℝ (MessageParams ι w m × (w → κ → ℝ) × Q) := by
  classical
  have : HaarVolume Q := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  let P := MessageParams ι w m × (w → κ → ℝ) × Q
  let i₀ : ι := Classical.arbitrary ι
  have h₀ : ∀ᵐ θ : P, ∀ j, θ.1.1.1 i₀ j ≠ 0 := ae_all_iff.2 fun j =>
    ae_volume_apply_ne_zero (P := P) (.proj j ∘ₗ .proj i₀ ∘ₗ .fst ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .fst ℝ _ _)
      (p₀ := (1, 0)) one_ne_zero
  have h₁ : ∀ᵐ θ : P, ∀ l j, (θ.1.2 l).1 j j ≠ 0 := ae_all_iff.2 fun l => ae_all_iff.2 fun j =>
    ae_volume_apply_ne_zero (P := P) (.proj j ∘ₗ .proj j ∘ₗ .fst ℝ _ _ ∘ₗ .proj l ∘ₗ .snd ℝ _ _ ∘ₗ
      .fst ℝ _ _) (p₀ := (1, 0)) one_ne_zero
  filter_upwards [h₀, h₁] with θ h₀ h₁
  have h := funDim_add_le_of_injective (F := metamodel first rest) _ (metaVel_injective h₀ h₁)
    fun u => mem_invisible_of_curve (metaMove θ u) (by simp [metaMove]) (hasDerivAt_metaMove θ u)
      (.of_forall fun t => metamodel_metaMove first rest θ u t)
  simpa [Module.finrank_pi_fintype] using h

/-- The messages have `76,416` parameters. In the whole network at least `640` parameters are
redundant. -/
theorem metamodel_numbers [MeasureSpace Q] [BorelSpace Q]
    [(volume : Measure Q).IsAddHaarMeasure]
    (first : Q → (G : MessageGraph X) → Fin G.k → Fin 80 → ℝ)
    (rest : Q → (G : MessageGraph X) → (Fin G.n → κ → ℝ) → Y) :
    Module.finrank ℝ (MessageParams (Fin 80) (Fin 128) 4) = 76416 ∧
      ∀ᵐ θ : MessageParams (Fin 80) (Fin 128) 4 × (Fin 128 → κ → ℝ) × Q,
        640 ≤ redundant (metamodel first rest) θ := by
  refine ⟨by simp [Module.finrank_prod, Module.finrank_pi_fintype], ?_⟩
  refine (ae_funDim_metamodel first rest).mono fun θ h => ?_
  simp only [Fintype.card_fin] at h
  rw [redundant]
  omega

end GraphNets
