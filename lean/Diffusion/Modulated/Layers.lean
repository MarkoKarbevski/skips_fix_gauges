import Diffusion.Modulated.Fold

/-!
# The symmetries inside the layers, and all flat directions at one timestep

Paper, Section 2, (F1) and (F2), for the network (1) without conditioning, and Appendix B.3: "By
(F2) the flat directions of (1) at generic weights are those of the changes of basis and of the
layer symmetries, since these are flat and move almost all weights in independent directions, so
that their number is right."

The layer symmetries of a block are given here, to first order, by a linear space `alg ℓ` of pairs
`(X, X')` of matrices: the direction moves `W_read` along `W_read X` and `W_write` along `-X'
W_write`. Such a direction is flat if the map `f` of the block has the derivative `f(M) X'` at every
`M` along `M X`. For an attention head `X` is `(Y, -Y^⊤, Y')` on the queries, keys and values, with
`Y` a matrix that commutes with the rotations, and `X'` is `Y'`; for a gated layer both are
diagonal.

* `LayerSyms`: the spaces `alg ℓ`, with this property.
* `inDir θ X`: the direction; `inDir_mem_flat`.
* `exists_of_mem_flat`: if the functional dimension is the number of parameters minus the dimensions
  of a space of changes of basis and of the spaces `alg ℓ`, and these directions are independent,
  then there are no other flat directions.
-/

namespace Diffusion

open Matrix Skips
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {A : Arch T d L}

/-- **The symmetries inside the layers** of the architecture `A`, to first order. -/
structure LayerSyms (A : Arch T d L) where
  alg : ∀ ℓ, Submodule ℝ (Matrix (A.r ℓ) (A.r ℓ) ℝ × Matrix (A.w ℓ) (A.w ℓ) ℝ)
  fderiv_f : ∀ ℓ, ∀ X ∈ alg ℓ, ∀ N : Matrix T (A.r ℓ) ℝ,
    fderiv ℝ (A.f ℓ) N (N * X.1) = A.f ℓ N * X.2

/-- The direction of the symmetries `X ℓ` inside the layers: `W_read` moves along `W_read X` and
`W_write` along `-X' W_write`. -/
def inDir (θ : Params A dIn dOut)
    (X : ∀ ℓ, Matrix (A.r ℓ) (A.r ℓ) ℝ × Matrix (A.w ℓ) (A.w ℓ) ℝ) : Params A dIn dOut where
  E := 0
  read ℓ := θ.read ℓ * (X ℓ).1
  write ℓ := -((X ℓ).2 * θ.write ℓ)
  D := 0

/-- The product rule for matrices along a curve. -/
theorem hasDerivAt_matrix_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : ℝ → Matrix m n ℝ} {g : ℝ → Matrix n p ℝ} {f' : Matrix m n ℝ} {g' : Matrix n p ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => f t * g t) (f' * g t + f t * g') t := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hf i) k).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hg k) j)

/-- The line through `a` along `b`. -/
private theorem hasDerivAt_line_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : V) :
    HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a

omit [DecidableEq d] in
/-- **The symmetries inside the layers are flat:** along them no hidden state moves. -/
theorem inDir_mem_flat (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ)) (hχ : Differentiable ℝ A.χ)
    (Y : LayerSyms A) (M : Fin L → Matrix d d ℝ) (θ : Params A dIn dOut)
    {X : ∀ ℓ, Matrix (A.r ℓ) (A.r ℓ) ℝ × Matrix (A.w ℓ) (A.w ℓ) ℝ} (hX : ∀ ℓ, X ℓ ∈ Y.alg ℓ) :
    inDir θ X ∈ flat A M θ := by
  rw [flat_eq_flatOn, mem_flatOn]
  intro x
  -- the hidden states along the line through `θ` do not move to first order
  have hh : ∀ ℓ : Fin (L + 1), HasDerivAt
      (fun t : ℝ => hidden A M (θ + t • inDir θ X) x ℓ) 0 0 := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      have h : (fun t : ℝ => hidden A M (θ + t • inDir θ X) x 0) = fun _ => x * θ.E := by
        funext t
        rw [hidden_zero]
        show x * (θ.E + t • (0 : Matrix dIn d ℝ)) = _
        rw [smul_zero, add_zero]
      rw [h]
      exact hasDerivAt_const _ _
    | succ ℓ ih =>
      simp only [hidden_succ]
      -- the input `v = χ(h)` of the layer does not move
      have hv : HasDerivAt (fun t : ℝ => A.χ (hidden A M (θ + t • inDir θ X) x ℓ.castSucc)) 0 0 :=
        ((hχ _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ih).congr_deriv (map_zero _)
      set v := A.χ (hidden A M θ x ℓ.castSucc) with hvdef
      have hv0 : A.χ (hidden A M (θ + (0 : ℝ) • inDir θ X) x ℓ.castSucc) = v := by
        rw [zero_smul, add_zero]
      -- its product with the read moves along `v W_read X`
      have hr : HasDerivAt (fun t : ℝ => A.χ (hidden A M (θ + t • inDir θ X) x ℓ.castSucc)
          * (θ + t • inDir θ X).read ℓ) (v * θ.read ℓ * (X ℓ).1) 0 := by
        have h := hasDerivAt_matrix_mul hv (hasDerivAt_line_smul (θ.read ℓ) ((inDir θ X).read ℓ))
        refine h.congr_deriv ?_
        rw [hv0, Matrix.zero_mul, zero_add]
        exact (Matrix.mul_assoc _ _ _).symm
      -- so the numbers `f(v W_read)` move along `f(v W_read) X'`
      have hfr : HasDerivAt (fun t : ℝ => A.f ℓ (A.χ (hidden A M (θ + t • inDir θ X) x ℓ.castSucc)
          * (θ + t • inDir θ X).read ℓ)) (A.f ℓ (v * θ.read ℓ) * (X ℓ).2) 0 := by
        have h := ((hf ℓ) (v * θ.read ℓ)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hr (by
          rw [hv0, zero_smul, add_zero])
        exact h.congr_deriv (Y.fderiv_f ℓ _ (hX ℓ) _)
      -- and the output does not move
      have hw := hasDerivAt_matrix_mul hfr
        (hasDerivAt_line_smul (θ.write ℓ) ((inDir θ X).write ℓ))
      have hs := (hasDerivAt_matrix_mul ih (hasDerivAt_const (0 : ℝ) (M ℓ))).add hw
      refine hs.congr_deriv ?_
      rw [hv0]
      simp only [zero_smul, add_zero, inDir, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg,
        ← Matrix.mul_assoc]
      rw [zero_add]
      exact add_neg_cancel _
  -- nor does the output of the network
  have hv : HasDerivAt (fun t : ℝ => A.χ (hidden A M (θ + t • inDir θ X) x (Fin.last L))) 0 0 :=
    ((hχ _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hh (Fin.last L))).congr_deriv (map_zero _)
  have ho : HasDerivAt (fun t : ℝ => eval A M (θ + t • inDir θ X) x) 0 0 := by
    have h := hasDerivAt_matrix_mul hv (hasDerivAt_line_smul θ.D ((inDir θ X).D))
    refine h.congr_deriv ?_
    show (0 : Matrix T d ℝ) * _ + _ * (0 : Matrix d dOut ℝ) = 0
    rw [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have h1 := (differentiable_eval (S := M) hf hχ x θ).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_line_smul θ (inDir θ X)) (by rw [zero_smul, add_zero])
  exact h1.unique ho

/-! ### The linear maps to the directions -/

/-- The direction `cobDir θ Ξ` of the changes of basis is linear in `Ξ`. -/
noncomputable def cobLin (θ : Params A dIn dOut) :
    (Fin (L + 1) → Matrix d d ℝ) →ₗ[ℝ] Params A dIn dOut where
  toFun := cobDir θ
  map_add' X Y := by
    refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
      simp only [cobDir, Params.add_E, Params.add_read, Params.add_write, Params.add_D,
        Pi.add_apply, Matrix.mul_add, Matrix.add_mul, neg_add]
  map_smul' c X := by
    refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
      simp only [cobDir, Params.smul_E, Params.smul_read, Params.smul_write, Params.smul_D,
        Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_neg, RingHom.id_apply]

/-- The direction `inDir θ X` of the symmetries inside the layers is linear in `X`. -/
noncomputable def inLin (θ : Params A dIn dOut) (Y : LayerSyms A) :
    (∀ ℓ, Y.alg ℓ) →ₗ[ℝ] Params A dIn dOut where
  toFun X := inDir θ fun ℓ => (X ℓ).1
  map_add' X X' := by
    refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_
    · exact (add_zero _).symm
    · exact Matrix.mul_add _ _ _
    · show -((((X ℓ).1.2) + (X' ℓ).1.2) * θ.write ℓ) = _
      rw [Matrix.add_mul, neg_add]
      rfl
    · exact (add_zero _).symm
  map_smul' c X := by
    refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_
    · exact (smul_zero _).symm
    · exact Matrix.mul_smul _ _ _
    · show -((c • (X ℓ).1.2) * θ.write ℓ) = _
      rw [Matrix.smul_mul, ← smul_neg]
      rfl
    · exact (smul_zero _).symm

omit [DecidableEq d] in
/-- **There are no other flat directions.** Let `𝒳` be a space of families of matrices whose changes
of basis are flat, and let the functional dimension at `θ` be the number of parameters minus the
dimension of `𝒳` and of the symmetries inside the layers. If these directions are independent at
`θ`, every flat direction is a sum of one of a change of basis and one of a symmetry inside the
layers. -/
theorem exists_of_mem_flat (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ)) (hχ : Differentiable ℝ A.χ)
    (Y : LayerSyms A) (M : Fin L → Matrix d d ℝ) (θ : Params A dIn dOut)
    (𝒳 : Submodule ℝ (Fin (L + 1) → Matrix d d ℝ)) (h𝒳 : ∀ Ξ ∈ 𝒳, cobDir θ Ξ ∈ flat A M θ)
    (hinj : ∀ Ξ ∈ 𝒳, ∀ X : ∀ ℓ, Y.alg ℓ, cobDir θ Ξ + inDir θ (fun ℓ => (X ℓ).1) = 0 →
      Ξ = 0 ∧ X = 0)
    (hdim : funDim A M θ + (Module.finrank ℝ 𝒳 + ∑ ℓ, Module.finrank ℝ (Y.alg ℓ))
      = Module.finrank ℝ (Params A dIn dOut)) {η : Params A dIn dOut} (hη : η ∈ flat A M θ) :
    ∃ Ξ ∈ 𝒳, ∃ X : ∀ ℓ, Y.alg ℓ, η = cobDir θ Ξ + inDir θ fun ℓ => (X ℓ).1 := by
  -- the linear map `(Ξ, X) ↦ cobDir θ Ξ + inDir θ X`
  let Φ : (𝒳 × ∀ ℓ, Y.alg ℓ) →ₗ[ℝ] Params A dIn dOut :=
    ((cobLin θ).comp 𝒳.subtype).coprod (inLin θ Y)
  have hΦ : ∀ p : 𝒳 × ∀ ℓ, Y.alg ℓ,
      Φ p = cobDir θ (p.1 : Fin (L + 1) → Matrix d d ℝ) + inDir θ fun ℓ => (p.2 ℓ).1 :=
    fun p => LinearMap.coprod_apply _ _ _
  have hker : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    obtain ⟨h1, h2⟩ := hinj _ p.1.2 p.2 ((hΦ p).symm.trans (LinearMap.mem_ker.1 hp))
    exact Prod.ext (Subtype.ext h1) h2
  -- its range is flat, and has the dimension of the space of flat directions
  have hle : LinearMap.range Φ ≤ flat A M θ := by
    rintro _ ⟨p, rfl⟩
    rw [hΦ]
    exact Submodule.add_mem _ (h𝒳 _ p.1.2) (inDir_mem_flat hf hχ Y M θ fun ℓ => (p.2 ℓ).2)
  have hfin : Module.finrank ℝ (LinearMap.range Φ) = Module.finrank ℝ (flat A M θ) := by
    have h1 := funDim_add_finrank_flat (S := M) θ
      fun x => differentiable_eval (S := M) hf hχ x θ
    rw [LinearMap.finrank_range_of_inj hker, Module.finrank_prod, Module.finrank_pi_fintype]
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hle hfin
  rw [← heq] at hη
  obtain ⟨p, hp⟩ := hη
  exact ⟨_, p.1.2, p.2, by rw [← hp, hΦ]⟩

end Diffusion
