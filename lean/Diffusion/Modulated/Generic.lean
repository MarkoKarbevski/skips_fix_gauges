import Diffusion.General.Generic
import Diffusion.Modulated.Compare

/-!
# The generic conditions hold at almost all parameters

The conditions `GoodAt` of the proof of Theorem 2 hold at generic parameters, if `d_in, d_out ≥ d`,
every write has at least `d` rows, and the read of every layer is rigid at one choice of the weights
and the two scales ("It has only the zero solution for almost all weights and scales if this is so
at one choice of them").

* `generically_rigid`, `generically_rigid₀`: one rigid read gives generic ones.
* `generically_goodAt`.
-/

namespace Diffusion

open Matrix Skips
open HyperLatent (Generically)
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {A : Arch T d L} {I G : Type*} [Fintype I] [Fintype G] {S : ℕ}

section Rigid

variable {r w : Type*} [Fintype r] [Fintype w]
  (alg : Submodule ℝ (Matrix r r ℝ × Matrix w w ℝ))

/-- The left side of the equation in the definition of `Rigid`, as a linear map of `(Ξ, μ, X)`. -/
private def rigidMap (z : Matrix d r ℝ × (d → ℝ) × (d → ℝ)) :
    (antisymmetric d × (d → ℝ) × alg) →ₗ[ℝ] Matrix d r ℝ where
  toFun q := Matrix.of fun a k =>
    z.2.2 a * ((q.1 : Matrix d d ℝ) * (diagonal z.2.1 * z.1)) a k
      - z.2.1 a * ((q.1 : Matrix d d ℝ) * (diagonal z.2.2 * z.1)) a k
      + z.2.1 a * z.2.2 a
        * (q.2.1 a * z.1 a k - (z.1 * (q.2.2 : Matrix r r ℝ × Matrix w w ℝ).1) a k)
  map_add' q q' := by
    ext a k
    show z.2.2 a * (((q.1 : Matrix d d ℝ) + (q'.1 : Matrix d d ℝ)) * (diagonal z.2.1 * z.1)) a k
      - z.2.1 a * (((q.1 : Matrix d d ℝ) + (q'.1 : Matrix d d ℝ)) * (diagonal z.2.2 * z.1)) a k
      + z.2.1 a * z.2.2 a * ((q.2.1 a + q'.2.1 a) * z.1 a k
        - (z.1 * ((q.2.2 : Matrix r r ℝ × Matrix w w ℝ).1
          + (q'.2.2 : Matrix r r ℝ × Matrix w w ℝ).1)) a k)
      = (z.2.2 a * ((q.1 : Matrix d d ℝ) * (diagonal z.2.1 * z.1)) a k
        - z.2.1 a * ((q.1 : Matrix d d ℝ) * (diagonal z.2.2 * z.1)) a k
        + z.2.1 a * z.2.2 a
          * (q.2.1 a * z.1 a k - (z.1 * (q.2.2 : Matrix r r ℝ × Matrix w w ℝ).1) a k))
      + (z.2.2 a * ((q'.1 : Matrix d d ℝ) * (diagonal z.2.1 * z.1)) a k
        - z.2.1 a * ((q'.1 : Matrix d d ℝ) * (diagonal z.2.2 * z.1)) a k
        + z.2.1 a * z.2.2 a
          * (q'.2.1 a * z.1 a k - (z.1 * (q'.2.2 : Matrix r r ℝ × Matrix w w ℝ).1) a k))
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply,
      Matrix.add_apply]
    ring
  map_smul' t q := by
    ext a k
    show z.2.2 a * ((t • (q.1 : Matrix d d ℝ)) * (diagonal z.2.1 * z.1)) a k
      - z.2.1 a * ((t • (q.1 : Matrix d d ℝ)) * (diagonal z.2.2 * z.1)) a k
      + z.2.1 a * z.2.2 a * ((t * q.2.1 a) * z.1 a k
        - (z.1 * (t • (q.2.2 : Matrix r r ℝ × Matrix w w ℝ).1)) a k)
      = t * (z.2.2 a * ((q.1 : Matrix d d ℝ) * (diagonal z.2.1 * z.1)) a k
        - z.2.1 a * ((q.1 : Matrix d d ℝ) * (diagonal z.2.2 * z.1)) a k
        + z.2.1 a * z.2.2 a
          * (q.2.1 a * z.1 a k - (z.1 * (q.2.2 : Matrix r r ℝ × Matrix w w ℝ).1) a k))
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring

omit [Fintype w] in
/-- Rigidity is the injectivity of this map. -/
private theorem rigid_iff (z : Matrix d r ℝ × (d → ℝ) × (d → ℝ)) :
    Rigid alg z.1 z.2.1 z.2.2 ↔ Function.Injective (rigidMap alg z) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro h q hq
    have h1 := LinearMap.mem_ker.1 hq
    obtain ⟨h2, h3, h4⟩ := h q.1 q.1.2 q.2.1 q.2.2 q.2.2.2 fun a k => congrFun (congrFun h1 a) k
    exact Prod.ext (Subtype.ext h2) (Prod.ext h3 (Subtype.ext h4))
  · intro h Ξ hΞ μ X hX he
    have h1 := h (⟨Ξ, hΞ⟩, μ, ⟨X, hX⟩) (LinearMap.mem_ker.2 (by ext a k; exact he a k))
    exact ⟨congrArg (fun q : antisymmetric d × (d → ℝ) × alg => (q.1 : Matrix d d ℝ)) h1,
      congrArg (fun q : antisymmetric d × (d → ℝ) × alg => q.2.1) h1,
      congrArg (fun q : antisymmetric d × (d → ℝ) × alg =>
        (q.2.2 : Matrix r r ℝ × Matrix w w ℝ)) h1⟩

/-- **One rigid read gives generic ones:** if `Rigid` holds at one choice of the read and the two
scales, it holds at generic ones. -/
theorem generically_rigid (h : ∃ (W : Matrix d r ℝ) (s₁ s₂ : d → ℝ), Rigid alg W s₁ s₂) :
    Generically fun z : Matrix d r ℝ × (d → ℝ) × (d → ℝ) => Rigid alg z.1 z.2.1 z.2.2 := by
  obtain ⟨W, s₁, s₂, h⟩ := h
  refine (generically_injective (rigidMap alg) (fun q => ?_) (x₀ := (W, s₁, s₂))
    ((rigid_iff alg (W, s₁, s₂)).1 h)).mono fun z hz => (rigid_iff alg z).2 hz
  -- the entries are polynomials in the read and the scales
  have hW : ∀ a k, ContDiff ℝ ⊤ fun z : Matrix d r ℝ × (d → ℝ) × (d → ℝ) => z.1 a k :=
    fun a k => contDiff_linear
      { toFun := fun z : Matrix d r ℝ × (d → ℝ) × (d → ℝ) => z.1 a k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have h₁ : ∀ a, ContDiff ℝ ⊤ fun z : Matrix d r ℝ × (d → ℝ) × (d → ℝ) => z.2.1 a :=
    fun a => contDiff_linear
      { toFun := fun z : Matrix d r ℝ × (d → ℝ) × (d → ℝ) => z.2.1 a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have h₂ : ∀ a, ContDiff ℝ ⊤ fun z : Matrix d r ℝ × (d → ℝ) × (d → ℝ) => z.2.2 a :=
    fun a => contDiff_linear
      { toFun := fun z : Matrix d r ℝ × (d → ℝ) × (d → ℝ) => z.2.2 a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun k => ?_
  show ContDiff ℝ ⊤ fun z : Matrix d r ℝ × (d → ℝ) × (d → ℝ) =>
    z.2.2 a * ((q.1 : Matrix d d ℝ) * (diagonal z.2.1 * z.1)) a k
      - z.2.1 a * ((q.1 : Matrix d d ℝ) * (diagonal z.2.2 * z.1)) a k
      + z.2.1 a * z.2.2 a
        * (q.2.1 a * z.1 a k - (z.1 * (q.2.2 : Matrix r r ℝ × Matrix w w ℝ).1) a k)
  simp only [Matrix.mul_apply (N := diagonal _ * _), Matrix.diagonal_mul]
  simp only [Matrix.mul_apply]
  exact (((h₂ a).mul (ContDiff.sum fun b _ => contDiff_const.mul ((h₁ b).mul (hW b k)))).sub
    ((h₁ a).mul (ContDiff.sum fun b _ => contDiff_const.mul ((h₂ b).mul (hW b k))))).add
    (((h₁ a).mul (h₂ a)).mul ((contDiff_const.mul (hW a k)).sub
      (ContDiff.sum fun b _ => (hW a b).mul contDiff_const)))

/-- The map `(μ, X) ↦ diag(μ) W - W X`. -/
private def rigidMap₀ (W : Matrix d r ℝ) : ((d → ℝ) × alg) →ₗ[ℝ] Matrix d r ℝ where
  toFun q := Matrix.of fun a k => q.1 a * W a k - (W * (q.2 : Matrix r r ℝ × Matrix w w ℝ).1) a k
  map_add' q q' := by
    ext a k
    show (q.1 a + q'.1 a) * W a k - (W * ((q.2 : Matrix r r ℝ × Matrix w w ℝ).1
        + (q'.2 : Matrix r r ℝ × Matrix w w ℝ).1)) a k
      = (q.1 a * W a k - (W * (q.2 : Matrix r r ℝ × Matrix w w ℝ).1) a k)
        + (q'.1 a * W a k - (W * (q'.2 : Matrix r r ℝ × Matrix w w ℝ).1) a k)
    rw [Matrix.mul_add, Matrix.add_apply]
    ring
  map_smul' t q := by
    ext a k
    show (t * q.1 a) * W a k - (W * (t • (q.2 : Matrix r r ℝ × Matrix w w ℝ).1)) a k
      = t * (q.1 a * W a k - (W * (q.2 : Matrix r r ℝ × Matrix w w ℝ).1) a k)
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    ring

omit [Fintype d] [DecidableEq d] [Fintype w] in
private theorem rigid₀_iff (W : Matrix d r ℝ) :
    Rigid₀ alg W ↔ Function.Injective (rigidMap₀ alg W) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro h q hq
    have h1 := LinearMap.mem_ker.1 hq
    obtain ⟨h2, h3⟩ := h q.1 q.2 q.2.2 fun a k => sub_eq_zero.1 (congrFun (congrFun h1 a) k)
    exact Prod.ext h2 (Subtype.ext h3)
  · intro h μ X hX he
    have h1 := h (μ, ⟨X, hX⟩) (LinearMap.mem_ker.2 (by
      ext a k; exact sub_eq_zero.2 (he a k)))
    exact ⟨congrArg (fun q : (d → ℝ) × alg => q.1) h1,
      congrArg (fun q : (d → ℝ) × alg => (q.2 : Matrix r r ℝ × Matrix w w ℝ)) h1⟩

omit [DecidableEq d] in
/-- One rigid read gives generic ones, without the scales. -/
theorem generically_rigid₀ (h : ∃ W : Matrix d r ℝ, Rigid₀ alg W) :
    Generically fun W : Matrix d r ℝ => Rigid₀ alg W := by
  obtain ⟨W, h⟩ := h
  refine (generically_injective (rigidMap₀ alg) (fun q => ?_) (x₀ := W)
    ((rigid₀_iff alg W).1 h)).mono fun z hz => (rigid₀_iff alg z).2 hz
  have hW : ∀ a k, ContDiff ℝ ⊤ fun z : Matrix d r ℝ => z a k :=
    fun a k => contDiff_linear
      { toFun := fun z : Matrix d r ℝ => z a k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun k => ?_
  show ContDiff ℝ ⊤ fun z : Matrix d r ℝ =>
    q.1 a * z a k - (z * (q.2 : Matrix r r ℝ × Matrix w w ℝ).1) a k
  simp only [Matrix.mul_apply]
  exact (contDiff_const.mul (hW a k)).sub (ContDiff.sum fun b _ => (hW a b).mul contDiff_const)

end Rigid

/-! ### The conditions of the proof -/

section Coordinates

omit [Fintype T] [DecidableEq d] in
/-- An entry of a scale is a smooth function of the parameters. -/
private theorem contDiff_scaleEntry (j : Fin S) (i : I) (a : d) :
    ContDiff ℝ ⊤ fun p : ModParams A I G S dIn dOut => (p.2 j).1 i a :=
  contDiff_linear
    { toFun := fun p : ModParams A I G S dIn dOut => (p.2 j).1 i a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [Fintype T] [DecidableEq d] in
/-- An entry of a gate is a smooth function of the parameters. -/
private theorem contDiff_gateEntry (j : Fin S) (i : G) (a : d) :
    ContDiff ℝ ⊤ fun p : ModParams A I G S dIn dOut => (p.2 j).2 i a :=
  contDiff_linear
    { toFun := fun p : ModParams A I G S dIn dOut => (p.2 j).2 i a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

end Coordinates

omit [Fintype T] in
/-- **The conditions of the proof of Theorem 2 hold at generic parameters.** -/
theorem generically_goodAt (c : Sharing L I G) (Y : LayerSyms A)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hw : ∀ ℓ, Fintype.card d ≤ Fintype.card (A.w ℓ))
    (hr : ∀ ℓ, ∃ W s₁ s₂, Rigid (d := d) (Y.alg ℓ) W s₁ s₂) :
    Generically fun p : ModParams A I G S dIn dOut => GoodAt c Y p := by
  -- the point at which all entries of the modulation are `1`, except those of the timestep `j'` at
  -- the coordinate `b`, which are `2`
  let x₀ : Fin S → d → ModParams A I G S dIn dOut := fun j' b =>
    (0, fun k => (fun _ e => if k = j' ∧ e = b then 2 else 1,
      fun _ e => if k = j' ∧ e = b then 2 else 1))
  have hne : Generically fun p : ModParams A I G S dIn dOut => ∀ j, (p.2 j).NeZero := by
    refine Generically.all fun j => ?_
    refine Generically.and (Generically.all fun i => Generically.all fun k => ?_)
      (Generically.all fun i => Generically.all fun k => ?_)
    · refine generically_ne_zero (contDiff_scaleEntry j i k) (x₀ := x₀ j k) ?_
      show (if j = j ∧ k = k then (2 : ℝ) else 1) ≠ 0
      simp
    · refine generically_ne_zero (contDiff_gateEntry j i k) (x₀ := x₀ j k) ?_
      show (if j = j ∧ k = k then (2 : ℝ) else 1) ≠ 0
      simp
  have hsc : Generically fun p : ModParams A I G S dIn dOut => ∀ i j j', j ≠ j' → ∀ a b, a ≠ b →
      (p.2 j).1 i a * (p.2 j').1 i b ≠ (p.2 j').1 i a * (p.2 j).1 i b := by
    refine Generically.all fun i => Generically.all fun j => Generically.all fun j' => ?_
    by_cases hj : j = j'
    · exact Generically.of_forall fun p h => absurd hj h
    refine Generically.mono (Generically.all fun a => Generically.all fun b => ?_ :
      Generically fun p : ModParams A I G S dIn dOut => ∀ a b, a ≠ b →
        (p.2 j).1 i a * (p.2 j').1 i b ≠ (p.2 j').1 i a * (p.2 j).1 i b) fun p h _ => h
    by_cases hab : a = b
    · exact Generically.of_forall fun p h => absurd hab h
    refine (generically_ne_zero (G := fun p : ModParams A I G S dIn dOut =>
      (p.2 j).1 i a * (p.2 j').1 i b - (p.2 j').1 i a * (p.2 j).1 i b) ?_
      (x₀ := x₀ j' b) ?_).mono fun p hp _ => sub_ne_zero.1 hp
    · exact ((contDiff_scaleEntry j i a).mul (contDiff_scaleEntry j' i b)).sub
        ((contDiff_scaleEntry j' i a).mul (contDiff_scaleEntry j i b))
    · show (if j = j' ∧ a = b then (2 : ℝ) else 1) * (if j' = j' ∧ b = b then 2 else 1)
        - (if j' = j' ∧ a = b then 2 else 1) * (if j = j' ∧ b = b then 2 else 1) ≠ 0
      simp only [hj, hab, and_self, and_false, false_and, ite_true, ite_false]
      norm_num
  have hga : Generically fun p : ModParams A I G S dIn dOut => ∀ i j j', j ≠ j' → ∀ a b, a ≠ b →
      (p.2 j).2 i a ^ 2 * (p.2 j').2 i b ^ 2 ≠ (p.2 j').2 i a ^ 2 * (p.2 j).2 i b ^ 2 := by
    refine Generically.all fun i => Generically.all fun j => Generically.all fun j' => ?_
    by_cases hj : j = j'
    · exact Generically.of_forall fun p h => absurd hj h
    refine Generically.mono (Generically.all fun a => Generically.all fun b => ?_ :
      Generically fun p : ModParams A I G S dIn dOut => ∀ a b, a ≠ b →
        (p.2 j).2 i a ^ 2 * (p.2 j').2 i b ^ 2 ≠ (p.2 j').2 i a ^ 2 * (p.2 j).2 i b ^ 2)
          fun p h _ => h
    by_cases hab : a = b
    · exact Generically.of_forall fun p h => absurd hab h
    refine (generically_ne_zero (G := fun p : ModParams A I G S dIn dOut =>
      (p.2 j).2 i a ^ 2 * (p.2 j').2 i b ^ 2 - (p.2 j').2 i a ^ 2 * (p.2 j).2 i b ^ 2) ?_
      (x₀ := x₀ j' b) ?_).mono fun p hp _ => sub_ne_zero.1 hp
    · exact (((contDiff_gateEntry j i a).pow 2).mul ((contDiff_gateEntry j' i b).pow 2)).sub
        (((contDiff_gateEntry j' i a).pow 2).mul ((contDiff_gateEntry j i b).pow 2))
    · show (if j = j' ∧ a = b then (2 : ℝ) else 1) ^ 2 * (if j' = j' ∧ b = b then 2 else 1) ^ 2
        - (if j' = j' ∧ a = b then 2 else 1) ^ 2 * (if j = j' ∧ b = b then 2 else 1) ^ 2 ≠ 0
      simp only [hj, hab, and_self, and_false, false_and, ite_true, ite_false]
      norm_num
  have hE : Generically fun p : ModParams A I G S dIn dOut => p.1.E.rank = Fintype.card d :=
    comp_linear (generically_rank_cols hdIn)
      { toFun := fun p : ModParams A I G S dIn dOut => p.1.E
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun E => ⟨(⟨E, 0, 0, 0⟩, 0), rfl⟩
  have hW : Generically fun p : ModParams A I G S dIn dOut =>
      ∀ ℓ, (p.1.write ℓ).rank = Fintype.card d :=
    Generically.all fun ℓ => comp_linear (generically_rank_cols (hw ℓ))
      { toFun := fun p : ModParams A I G S dIn dOut => p.1.write ℓ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun W => ⟨(⟨0, 0, Pi.single (M := fun ℓ => Matrix (A.w ℓ) d ℝ) ℓ W, 0⟩, 0),
        Pi.single_eq_same (M := fun ℓ => Matrix (A.w ℓ) d ℝ) ℓ W⟩
  have hD : Generically fun p : ModParams A I G S dIn dOut => p.1.D.rank = Fintype.card d :=
    comp_linear (generically_rank_rows hdOut)
      { toFun := fun p : ModParams A I G S dIn dOut => p.1.D
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun D => ⟨(⟨0, 0, 0, D⟩, 0), rfl⟩
  have hR : Generically fun p : ModParams A I G S dIn dOut => ∀ ℓ (i : I) (j j' : Fin S),
      j ≠ j' → Rigid (Y.alg ℓ) (p.1.read ℓ) ((p.2 j).1 i) ((p.2 j').1 i) := by
    refine Generically.all fun ℓ => Generically.all fun i => Generically.all fun j =>
      Generically.all fun j' => ?_
    by_cases hj : j = j'
    · exact Generically.of_forall fun p h => absurd hj h
    refine (comp_linear (generically_rigid (Y.alg ℓ) (hr ℓ))
      { toFun := fun p : ModParams A I G S dIn dOut =>
          (p.1.read ℓ, (p.2 j).1 i, (p.2 j').1 i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } fun z => ?_).mono fun p hp _ => hp
    refine ⟨(⟨0, Pi.single (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ z.1, 0, 0⟩,
      fun k => if k = j then (fun _ => z.2.1, 0) else (fun _ => z.2.2, 0)), ?_⟩
    refine Prod.ext (Pi.single_eq_same (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ z.1) (Prod.ext ?_ ?_)
    · show (if j = j then ((fun _ => z.2.1, 0) : Modulation I G d) else (fun _ => z.2.2, 0)).1 i = _
      simp
    · show (if j' = j then ((fun _ => z.2.1, 0) : Modulation I G d)
        else (fun _ => z.2.2, 0)).1 i = _
      simp [Ne.symm hj]
  have hR₀ : Generically fun p : ModParams A I G S dIn dOut =>
      ∀ ℓ, Rigid₀ (Y.alg ℓ) (p.1.read ℓ) :=
    Generically.all fun ℓ => comp_linear
      (generically_rigid₀ (Y.alg ℓ) (by obtain ⟨W, s₁, s₂, h⟩ := hr ℓ; exact ⟨W, h.rigid₀⟩))
      { toFun := fun p : ModParams A I G S dIn dOut => p.1.read ℓ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun W => ⟨(⟨0, Pi.single (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ W, 0, 0⟩, 0),
        Pi.single_eq_same (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ W⟩
  refine ((((((hne.and hsc).and hga).and hE).and hW).and hD).and (hR.and hR₀)).mono fun p hp => ?_
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7, h8⟩ := hp
  exact ⟨h1, h2, h3, h4, h5, h6, fun ℓ i _ j j' hj => h7 ℓ i j j' hj, h8⟩

end Diffusion
