import HyperLatent.Main
import HyperLatent.Layers.Inside
import HyperLatent.Manifold.Identifiable

/-!
# RMSNorm with `ε = 0`: the upper bounds

Paper, Appendix F, "RMSNorm with `ε = 0`". "Let `ε = 0` in all normalizations, also in those of
the gates and latents, and leave out inputs at which a normalized row is zero. Then `N(λh) = N(h)`
for `λ > 0`, and the counts change in the places where a scale becomes invisible. The change of
basis of the whole network gains the scale, `d (d - 1)/2 + 1` in the place of `d (d - 1)/2` […].
Each latent gains one, as `W_DKV` and `W_DQ` can be rescaled. In static hyper-connections every row
`a_ℓ` can be rescaled, and the `L` extra degrees of freedom of Theorem 4 disappear. In mHC the first
layer reads `N(ā_1 xE) = N(xE)`, so `φ^pre` and `β^pre` of this layer are redundant. This adds
`n (d + 1)` to `R` and, for `n ≥ 2`, to `R'` in Theorem 14. For `n = 1` every layer reads one
stream, and `L (d + 1)` is added to `R`. So `Params` minus these larger numbers bounds the
functional dimension from above […]." The networks of Theorem 14 are in
`HyperLatent/Deployed/EpsZero.lean`.

For `ε = 0` the map `Skips.rmsNorm 0` divides every row that is not zero by its root mean square,
and maps the row `0` to `0`. It is not continuous at zero rows. Where the outputs on a batch are not
differentiable in the parameters, the derivative counts as zero, as everywhere in the library.

* `funDimOf_add_le_of_curves`: directions along which the function does not change at all near a
  point bound the functional dimension there, for any family of functions.
* `Normalization.atZero`, `LayerKind.atZero`: the same normalization and the same layer with
  `ε = 0`; `LayerKind.latentScales`: the number of its normalized latents. The hypothesis
  `(κ ℓ).Scope d t` below is the scope of the layer with positive constants, which enter the
  statements only through it.
* `ae_funDimOf_residual_zero_le`, `ae_funDimOf_static_zero_le`, `ae_funDimOf_mhc_zero_le`,
  `ae_funDimOf_mhc_one_stream_zero_le`: the bounds.
-/

namespace HyperLatent

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {n L : ℕ}

set_option linter.unusedSectionVars false in
/-- **Curves on which the function is constant.** Let `V` lie in the span of the velocities of
curves through `θ` along which `F` is the same function. Then the functional dimension of `F` at
`θ` is at most the number of parameters minus `dim V`. The family `F` is arbitrary. -/
theorem funDimOf_add_le_of_curves {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) (θ : P)
    (V : Submodule ℝ P) (hV : V ≤ Submodule.span ℝ {v | ∃ c : ℝ → P, c 0 = θ ∧ HasDerivAt c v 0
      ∧ ∀ᶠ s in 𝓝 (0 : ℝ), F (c s) = F θ}) :
    Skips.funDimOf F θ + Module.finrank ℝ V ≤ Module.finrank ℝ P := by
  -- the functional dimension is the rank on some batch `X`
  obtain ⟨n, X, hX⟩ : ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), Skips.funDimOf F θ
      = Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) θ).toLinearMap) :=
    Nat.sSup_mem (s := {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), r = Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) θ).toLinearMap)})
      ⟨_, 0, fun i => i.elim0, rfl⟩
      ⟨Module.finrank ℝ P, by rintro _ ⟨n, X, rfl⟩; exact LinearMap.finrank_range_le _⟩
  rw [hX]
  by_cases hf : DifferentiableAt ℝ (fun q : P => fun i : Fin n => F q (X i)) θ
  · -- the derivative vanishes on the velocity of every such curve, hence on `V`
    have hker : V ≤ LinearMap.ker
        (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) θ).toLinearMap := by
      refine hV.trans (Submodule.span_le.2 ?_)
      rintro v ⟨c, hc0, hc, hFc⟩
      have h1 : HasDerivAt (fun s => fun i : Fin n => F (c s) (X i))
          (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) θ v) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hf.hasFDerivAt hc hc0.symm
      have h2 : HasDerivAt (fun s => fun i : Fin n => F (c s) (X i))
          (0 : Fin n → Matrix T dOut ℝ) 0 :=
        (hasDerivAt_const (0 : ℝ) (fun i : Fin n => F θ (X i))).congr_of_eventuallyEq
          (hFc.mono fun s hs => by simp only [hs])
      exact LinearMap.mem_ker.2 (h1.unique h2)
    have h1 := Submodule.finrank_mono hker
    have h2 := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) θ).toLinearMap
    omega
  · -- the derivative counts as zero, and the rank is zero
    have h0 : LinearMap.range
        (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) θ).toLinearMap = ⊥ := by
      rw [fderiv_zero_of_not_differentiableAt hf]
      exact LinearMap.range_zero
    rw [h0, finrank_bot, zero_add]
    exact Submodule.finrank_le V

/-- The normalization with `ε = 0`. -/
def Normalization.atZero : Normalization → Normalization
  | .none => .none
  | .rms _ => .rms 0

/-- `1` for RMSNorm and `0` without normalization: the scales that become invisible for `ε = 0`. -/
def Normalization.scales : Normalization → ℕ
  | .none => 0
  | .rms _ => 1

namespace LayerKind

/-- **The layer with `ε = 0` in the RMSNorms of its latents.** Other layers have no normalization
inside. -/
def atZero : LayerKind T → LayerKind T
  | mla sees H dh dc dq dR K Rot ν ν' => mla sees H dh dc dq dR K Rot ν.atZero ν'.atZero
  | mlaDirect sees H dh dc dR K Rot ν => mlaDirect sees H dh dc dR K Rot ν.atZero
  | κ => κ

/-- The number of the normalized latents of a layer. -/
def latentScales : LayerKind T → ℕ
  | mla _ _ _ _ _ _ _ _ ν ν' => ν.scales + ν'.scales
  | mlaDirect _ _ _ _ _ _ _ ν => ν.scales
  | _ => 0

end LayerKind

/-! ### Exact directions -/

section Still

variable {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup A]
  [NormedSpace ℝ A]

/-- **The exact directions** at `p` for a property `R`: the span of the velocities of the curves
through `p` whose points have the property `R`. For `R q ↔ F q = F p` these are the directions
along which the function does not change at all. -/
def still_ez (R : P → Prop) (p : P) : Submodule ℝ P :=
  Submodule.span ℝ {v | ∃ c : ℝ → P, c 0 = p ∧ HasDerivAt c v 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), R (c s)}

/-- The velocity of one curve. -/
theorem mem_still_ez {R : P → Prop} {p v : P} (c : ℝ → P) (h0 : c 0 = p)
    (hc : HasDerivAt c v 0) (hR : ∀ s, R (c s)) : v ∈ still_ez R p :=
  Submodule.subset_span ⟨c, h0, hc, Eventually.of_forall hR⟩

/-- A family of points along a ray of its parameters. -/
private theorem hasDerivAt_ray_ez {Φ : A → P} {Φ' : A →L[ℝ] P} (hΦ : HasFDerivAt Φ Φ' 0) (m : A) :
    HasDerivAt (fun s : ℝ => Φ (s • m)) (Φ' m) 0 := by
  have hl : HasDerivAt (fun s : ℝ => s • m) m 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).smul_const m
    rwa [one_smul] at h
  exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hΦ hl (zero_smul ℝ m).symm

/-- **The directions of a family** `Φ` of points with the property `R`. -/
private theorem mem_still_family_ez {R : P → Prop} {p : P} {Φ : A → P} {Φ' : A →L[ℝ] P}
    (hΦ : HasFDerivAt Φ Φ' 0) (h0 : Φ 0 = p) (hR : ∀ m, R (Φ m)) (m : A) :
    Φ' m ∈ still_ez R p := by
  refine mem_still_ez (fun s : ℝ => Φ (s • m)) ?_ (hasDerivAt_ray_ez hΦ m) fun s => hR _
  rw [zero_smul, h0]

/-- **Exact directions of a part of the parameters:** if the change `a ↦ a'` with the property `R`
gives the change `p ↦ p + ι (a' - a)` with the property `R'`, then `ι` maps exact directions to
exact directions. -/
private theorem map_mem_still_ez [FiniteDimensional ℝ A] {R : A → Prop} {R' : P → Prop} {a : A}
    {p : P} (ι : A →ₗ[ℝ] P) (h : ∀ a', R a' → R' (p + ι (a' - a))) {v : A}
    (hv : v ∈ still_ez R a) : ι v ∈ still_ez R' p := by
  have hle : still_ez R a ≤ (still_ez R' p).comap ι := by
    refine Submodule.span_le.2 ?_
    rintro v ⟨c, hc0, hc, hR⟩
    refine Submodule.subset_span ⟨fun s => p + ι (c s - a), ?_, ?_, hR.mono fun s hs => h _ hs⟩
    · show p + ι (c 0 - a) = p
      rw [hc0, sub_self, map_zero, add_zero]
    · have h1 := (LinearMap.toContinuousLinearMap ι).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hc.sub_const a)
      exact h1.const_add p
  exact hle hv

end Still

omit [Fintype T] in
/-- **The bound from independent exact directions:** a linear map `J` that is injective and whose
values are exact directions. -/
theorem funDimOf_add_finrank_ez {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [Fintype T] {F : P → Matrix T dIn ℝ → Matrix T dOut ℝ} {θ : P}
    {M : Type*} [AddCommGroup M] [Module ℝ M] (J : M →ₗ[ℝ] P)
    (hinj : ∀ m, J m = 0 → m = 0) (hJ : ∀ m, J m ∈ still_ez (fun q => F q = F θ) θ) :
    Skips.funDimOf F θ + Module.finrank ℝ M ≤ Module.finrank ℝ P := by
  have h := funDimOf_add_le_of_curves F θ (LinearMap.range J)
    (by rintro _ ⟨m, rfl⟩; exact hJ m)
  rwa [LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero J).2 hinj)] at h

/-! ### RMSNorm with `ε = 0` loses the scale of every row -/

omit [Fintype T] in
/-- `N(h') = N(h)` if every row of `h'` is a positive multiple of the row of `h`. -/
private theorem rmsNorm_zero_congr_ez {m : Type*} [Fintype m] {h h' : Matrix T m ℝ} {c : T → ℝ}
    (hc : ∀ t, 0 < c t) (e : ∀ t i, h' t i = c t * h t i) :
    Skips.rmsNorm 0 h' = Skips.rmsNorm 0 h := by
  funext t
  have e' : h' t = c t • h t := funext fun i => e t i
  show Skips.rmsRow 0 (h' t) = Skips.rmsRow 0 (h t)
  rw [e']
  unfold Skips.rmsRow
  -- `‖c w‖² = c² ‖w‖²`, and the factor `c` cancels
  have hs : Real.sqrt ((c t • h t ⬝ᵥ c t • h t) / (Fintype.card m : ℝ) + 0)
      = c t * Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card m : ℝ) + 0) := by
    have h1 : (c t • h t ⬝ᵥ c t • h t) / (Fintype.card m : ℝ) + 0
        = c t ^ 2 * ((h t ⬝ᵥ h t) / (Fintype.card m : ℝ) + 0) := by
      rw [smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, add_zero]
      ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hc t).le]
  rw [hs, mul_inv, smul_smul]
  congr 1
  rw [mul_comm (c t)⁻¹, mul_assoc, inv_mul_cancel₀ (hc t).ne', mul_one]

omit [Fintype T] in
/-- `N(c h) = N(h)` for `c > 0`. -/
theorem rmsNorm_zero_smul_ez {m : Type*} [Fintype m] {c : ℝ} (hc : 0 < c)
    (h : Matrix T m ℝ) : Skips.rmsNorm 0 (c • h) = Skips.rmsNorm 0 h :=
  rmsNorm_zero_congr_ez (c := fun _ => c) (fun _ => hc) fun _ _ => rfl

/-! ### Curves of parameters -/

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curve `s ↦ e^{r s} x`. -/
theorem hasDerivAt_exp_smul_ez (r : ℝ) (x : E) :
    HasDerivAt (fun s : ℝ => Real.exp (s * r) • x) (r • x) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const r).exp).smul_const x
  refine h.congr_deriv ?_
  rw [zero_mul, Real.exp_zero, one_mul, one_mul]

end Curves

variable [DecidableEq T] [DecidableEq d]

/-! ### The exact directions of one layer -/

/-- A change of basis that passes the normalization with a positive constant passes the one with
`ε = 0`. -/
private theorem passes_atZero_ez {m : Type*} [Fintype m] [DecidableEq m] {ν : Normalization}
    {G : Matrix m m ℝ} (h : ν.Passes G) : ν.atZero.Passes G := by
  cases ν <;> exact h

/-- **The exact directions of a layer:** those of curves of weights with the same map. -/
noncomputable abbrev stillOut_ez (s : LayerSpec T d) (q : s.Wt) : Submodule ℝ s.Wt :=
  still_ez (fun q' => s.out q' = s.out q) q

/-- The sum of the coordinates; the space `Fin ν.scales → ℝ` has at most one of them. -/
private noncomputable def sumLin_ez (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i

/-- If `ν` is RMSNorm, the sum determines the only coordinate. -/
private theorem eq_zero_of_sumLin_ez {ν : Normalization} {t : Fin ν.scales → ℝ}
    (h : ∀ ε, ν = .rms ε → sumLin_ez ν.scales t = 0) : t = 0 := by
  cases ν with
  | none => exact funext fun i => i.elim0
  | rms ε =>
    have h2 : ∀ t : Fin 1 → ℝ, sumLin_ez 1 t = 0 → t = 0 := fun t ht => by
      rw [sumLin_ez, LinearMap.sum_apply, Fin.sum_univ_one, LinearMap.proj_apply] at ht
      exact funext fun i => by rw [Subsingleton.elim i 0]; exact ht
    exact h2 t (h ε rfl)

/-- The direction of the scale of a latent with the normalization `ν` with `ε = 0` is exact. -/
private theorem sumLin_smul_mem_ez {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {R : P → Prop} {p v : P} {ν : Normalization} (h : ∀ ε, ν = .rms ε → v ∈ still_ez R p)
    (t : Fin ν.scales → ℝ) : sumLin_ez ν.scales t • v ∈ still_ez R p := by
  cases ν with
  | none =>
    have h0 : t = 0 := funext fun i => i.elim0
    rw [h0, map_zero, zero_smul]
    exact Submodule.zero_mem _
  | rms ε => exact Submodule.smul_mem _ _ (h ε rfl)

/-- **An orthogonal change of basis is not a scale:** if `W(s) = W G(s)` with orthogonal `G(s)` has
the velocity `r W` with `W ≠ 0`, then `r = 0`, since the lengths of the rows of `W(s)` do not
change. -/
private theorem scale_eq_zero_ez {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    {W : ℝ → Matrix m k ℝ} {W₀ : Matrix m k ℝ} {r : ℝ} (hW : HasDerivAt W (r • W₀) 0)
    (h0 : W 0 = W₀) (hG : ∀ s, ∃ G ∈ Matrix.orthogonalGroup k ℝ, W s = W₀ * G) (hne : W₀ ≠ 0) :
    r = 0 := by
  -- a row that is not zero
  obtain ⟨i, hi⟩ : ∃ i, W₀ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have h1 : HasDerivAt (fun s => W s i ⬝ᵥ W s i) (r • W₀ i ⬝ᵥ W 0 i + W 0 i ⬝ᵥ r • W₀ i) 0 :=
    hasDerivAt_dotProduct_mlh (hasDerivAt_pi.1 hW i) (hasDerivAt_pi.1 hW i)
  have h2 : (fun s => W s i ⬝ᵥ W s i) = fun _ => W₀ i ⬝ᵥ W₀ i := by
    funext s
    obtain ⟨G, hG, e⟩ := hG s
    have e1 : W s i = W₀ i ᵥ* G := by rw [e]; exact Matrix.mul_apply_eq_vecMul W₀ G i
    rw [e1, Skips.dotProduct_vecMul_orthogonal hG]
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const _ _)
  rw [h0, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← two_mul] at h3
  have h4 : W₀ i ⬝ᵥ W₀ i ≠ 0 := fun h => hi (dotProduct_self_eq_zero.1 h)
  rcases mul_eq_zero.1 h3 with h5 | h5
  · norm_num at h5
  · exact (mul_eq_zero.1 h5).resolve_right h4

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- The latent of a layer with `ε = 0` does not see the scale of its matrix. -/
private theorem map_scale_ez {m : Type} [Fintype m] {ν : Normalization} {ε : ℝ} (h : ν = .rms ε)
    (v : Matrix T d ℝ) (W : Matrix d m ℝ) (s : ℝ) :
    ν.atZero.map (v * (Real.exp (s * 1) • W)) = ν.atZero.map (v * W) := by
  subst h
  rw [Matrix.mul_smul]
  exact rmsNorm_zero_smul_ez (Real.exp_pos _) _

/-- The curve that scales one matrix and leaves the rest. -/
private theorem hasDerivAt_scale_const_ez {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (x : A) (y : B) :
    HasDerivAt (fun s : ℝ => (Real.exp (s * 1) • x, y)) (x, 0) 0 :=
  ((hasDerivAt_exp_smul_ez 1 x).congr_deriv (one_smul ℝ x)).prodMk (hasDerivAt_const _ _)

section Latent

variable {H dh dc dq dR : Type} [Fintype H] [Fintype dh] [DecidableEq dh] [Fintype dc]
  [DecidableEq dc] [Fintype dq] [DecidableEq dq] [Fintype dR] [DecidableEq dR]

omit [DecidableEq T] [DecidableEq d] in
/-- **A layer of latent attention with `ε = 0`:** the symmetries near the identity and the scales of
the normalized latents are independent exact directions. -/
private theorem finrank_stillOut_mla_ez (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (Rot : Matrix dR dR ℝ) (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ)
    (hK : CommutesWith sees K Rot) (ν ν' : Normalization) {q : MlaWt d H dh dc dq dR} {k : ℕ}
    {Φ : (Fin k → ℝ) → MlaWt d H dh dc dq dR} {Φ' : (Fin k → ℝ) →L[ℝ] MlaWt d H dh dc dq dR}
    (hΦ : HasStrictFDerivAt Φ Φ' 0) (h0 : Φ 0 = q) (hinj : Function.Injective Φ')
    (hin : ∀ m, (LayerKind.mla sees H dh dc dq dR K Rot ν ν').Inside q (Φ m))
    (h1 : q.1.DKV ≠ 0) (h2 : q.1.DQ ≠ 0) :
    k + (ν.scales + ν'.scales) ≤ Module.finrank ℝ
      (stillOut_ez (mlaSpec d sees H dh dc dq dR K ν.atZero ν'.atZero) q) := by
  let R : MlaWt d H dh dc dq dR → Prop := fun q' =>
    (mlaSpec d sees H dh dc dq dR K ν.atZero ν'.atZero).out q'
      = (mlaSpec d sees H dh dc dq dR K ν.atZero ν'.atZero).out q
  -- the directions of the scales of `W_DKV` and `W_DQ`
  let S₁ : MlaWt d H dh dc dq dR := ((q.1.DKV, 0), 0)
  let S₂ : MlaWt d H dh dc dq dR := ((0, q.1.DQ, 0), 0)
  let J : ((Fin k → ℝ) × (Fin ν.scales → ℝ) × (Fin ν'.scales → ℝ)) →ₗ[ℝ]
      MlaWt d H dh dc dq dR :=
    Φ'.toLinearMap.coprod (((sumLin_ez ν.scales).smulRight S₁).coprod
      ((sumLin_ez ν'.scales).smulRight S₂))
  have hJ : ∀ p, J p = Φ' p.1 + (sumLin_ez ν.scales p.2.1 • S₁ + sumLin_ez ν'.scales p.2.2 • S₂) :=
    fun p => rfl
  -- they are exact
  have hmem : ∀ p, J p ∈ still_ez R q := by
    intro p
    rw [hJ]
    refine Submodule.add_mem _ (mem_still_family_ez hΦ.hasFDerivAt h0 (fun m => ?_) _)
      (Submodule.add_mem _ (sumLin_smul_mem_ez (fun ε hε => ?_) _)
        (sumLin_smul_mem_ez (fun ε hε => ?_) _))
    · -- Proposition 1
      obtain ⟨σ, hσ, e⟩ := hin m
      rw [e]
      exact funext fun v => mlaLayer_act sees K Rot hR hK ν.atZero ν'.atZero σ
        ⟨passes_atZero_ez hσ.passes_G, passes_atZero_ez hσ.passes_G', hσ.isUnit_Z, hσ.commute_Z,
          hσ.isUnit_P, hσ.isUnit_P'⟩ q.1 q.2 v
    · -- `ν(v e^s W_DKV) = ν(v W_DKV)`
      refine mem_still_ez (fun s : ℝ => ((Real.exp (s * 1) • q.1.DKV, q.1.2), q.2)) ?_
        ((hasDerivAt_scale_const_ez q.1.DKV q.1.2).prodMk (hasDerivAt_const _ _)) fun s => ?_
      · rw [zero_mul, Real.exp_zero, one_smul]
      · funext v
        show mlaMap sees K ν.atZero ν'.atZero (Real.exp (s * 1) • q.1.DKV, q.1.2) v * q.2
          = mlaMap sees K ν.atZero ν'.atZero q.1 v * q.2
        simp only [mlaMap, mlaScores, map_scale_ez hε]
    · -- `ν'(v e^s W_DQ) = ν'(v W_DQ)`
      refine mem_still_ez (fun s : ℝ => ((q.1.DKV, Real.exp (s * 1) • q.1.DQ, q.1.2.2), q.2)) ?_
        (((hasDerivAt_const _ _).prodMk (hasDerivAt_scale_const_ez q.1.DQ q.1.2.2)).prodMk
          (hasDerivAt_const _ _)) fun s => ?_
      · rw [zero_mul, Real.exp_zero, one_smul]
      · funext v
        show mlaMap sees K ν.atZero ν'.atZero (q.1.DKV, Real.exp (s * 1) • q.1.DQ, q.1.2.2) v * q.2
          = mlaMap sees K ν.atZero ν'.atZero q.1 v * q.2
        simp only [mlaMap, mlaScores, map_scale_ez hε]
  -- and independent
  have hJinj : Function.Injective J := by
    refine (injective_iff_map_eq_zero J).2 fun p hp => ?_
    rw [hJ] at hp
    have e0 : Φ ((0 : ℝ) • p.1) = q := by rw [zero_smul, h0]
    have t1 : p.2.1 = 0 := eq_zero_of_sumLin_ez fun ε hε => by
      -- the component `W_DKV`
      have e1 : (Φ' p.1).1.DKV + (sumLin_ez ν.scales p.2.1 • q.1.DKV
          + sumLin_ez ν'.scales p.2.2 • (0 : Matrix d dc ℝ)) = 0 := congrArg (fun r => r.1.1) hp
      rw [smul_zero, add_zero] at e1
      refine neg_eq_zero.1 (scale_eq_zero_ez (W := fun s : ℝ => (Φ (s • p.1)).1.DKV)
        (W₀ := q.1.DKV) (r := -sumLin_ez ν.scales p.2.1) ?_ (congrArg (fun r => r.1.1) e0)
        (fun s => ?_) h1)
      · rw [neg_smul, ← eq_neg_of_add_eq_zero_left e1]
        exact (hasDerivAt_ray_ez hΦ.hasFDerivAt p.1).fst.fst
      · obtain ⟨σ, hσ, e⟩ := hin (s • p.1)
        have hG := hσ.passes_G
        rw [hε] at hG
        exact ⟨σ.G, hG, congrArg (fun r => r.1.1) e⟩
    have t2 : p.2.2 = 0 := eq_zero_of_sumLin_ez fun ε hε => by
      -- the component `W_DQ`
      have e1 : (Φ' p.1).1.DQ + (sumLin_ez ν.scales p.2.1 • (0 : Matrix d dq ℝ)
          + sumLin_ez ν'.scales p.2.2 • q.1.DQ) = 0 := congrArg (fun r => r.1.2.1) hp
      rw [smul_zero, zero_add] at e1
      refine neg_eq_zero.1 (scale_eq_zero_ez (W := fun s : ℝ => (Φ (s • p.1)).1.DQ)
        (W₀ := q.1.DQ) (r := -sumLin_ez ν'.scales p.2.2) ?_ (congrArg (fun r => r.1.2.1) e0)
        (fun s => ?_) h2)
      · rw [neg_smul, ← eq_neg_of_add_eq_zero_left e1]
        exact (hasDerivAt_ray_ez hΦ.hasFDerivAt p.1).fst.snd.fst
      · obtain ⟨σ, hσ, e⟩ := hin (s • p.1)
        have hG := hσ.passes_G'
        rw [hε] at hG
        exact ⟨σ.G', hG, congrArg (fun r => r.1.2.1) e⟩
    rw [t1, t2, map_zero, map_zero, zero_smul, zero_smul, add_zero, add_zero] at hp
    exact Prod.ext ((map_eq_zero_iff Φ' hinj).1 hp) (Prod.ext t1 t2)
  have hle := Submodule.finrank_mono (show LinearMap.range J ≤ still_ez R q by
    rintro _ ⟨p, rfl⟩; exact hmem p)
  rw [LinearMap.finrank_range_of_inj hJinj, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_fin_fun, Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
  exact hle

end Latent

section LatentDirect

variable {H dh dc dR : Type} [Fintype H] [Fintype dh] [DecidableEq dh] [Fintype dc]
  [DecidableEq dc] [Fintype dR] [DecidableEq dR]

omit [DecidableEq T] [DecidableEq d] in
/-- **The same without query compression:** the symmetries near the identity and the scale of the
latent, if it is normalized. -/
private theorem finrank_stillOut_direct_ez (sees : T → T → Prop) [DecidableRel sees]
    (K : T → T → Matrix dR dR ℝ) (Rot : Matrix dR dR ℝ) (hR : Rot ∈ Matrix.orthogonalGroup dR ℝ)
    (hK : CommutesWith sees K Rot) (ν : Normalization) {q : DirectWt d H dh dc dR} {k : ℕ}
    {Φ : (Fin k → ℝ) → DirectWt d H dh dc dR} {Φ' : (Fin k → ℝ) →L[ℝ] DirectWt d H dh dc dR}
    (hΦ : HasStrictFDerivAt Φ Φ' 0) (h0 : Φ 0 = q) (hinj : Function.Injective Φ')
    (hin : ∀ m, (LayerKind.mlaDirect sees H dh dc dR K Rot ν).Inside q (Φ m))
    (h1 : q.1.DKV ≠ 0) :
    k + ν.scales ≤ Module.finrank ℝ (stillOut_ez (directSpec d sees H dh dc dR K ν.atZero) q) := by
  let R : DirectWt d H dh dc dR → Prop := fun q' =>
    (directSpec d sees H dh dc dR K ν.atZero).out q'
      = (directSpec d sees H dh dc dR K ν.atZero).out q
  let S₁ : DirectWt d H dh dc dR := ((q.1.DKV, 0), 0)
  let J : ((Fin k → ℝ) × (Fin ν.scales → ℝ)) →ₗ[ℝ] DirectWt d H dh dc dR :=
    Φ'.toLinearMap.coprod ((sumLin_ez ν.scales).smulRight S₁)
  have hJ : ∀ p, J p = Φ' p.1 + sumLin_ez ν.scales p.2 • S₁ := fun p => rfl
  -- the directions are exact
  have hmem : ∀ p, J p ∈ still_ez R q := by
    intro p
    rw [hJ]
    refine Submodule.add_mem _ (mem_still_family_ez hΦ.hasFDerivAt h0 (fun m => ?_) _)
      (sumLin_smul_mem_ez (fun ε hε => ?_) _)
    · obtain ⟨σ, hσ, e⟩ := hin m
      rw [e]
      exact funext fun v => directLayer_act sees K Rot hR hK ν.atZero σ
        ⟨passes_atZero_ez hσ.passes_G, hσ.isUnit_Z, hσ.commute_Z, hσ.isUnit_P, hσ.isUnit_P'⟩
        q.1 q.2 v
    · refine mem_still_ez (fun s : ℝ => ((Real.exp (s * 1) • q.1.DKV, q.1.2), q.2)) ?_
        ((hasDerivAt_scale_const_ez q.1.DKV q.1.2).prodMk (hasDerivAt_const _ _)) fun s => ?_
      · rw [zero_mul, Real.exp_zero, one_smul]
      · funext v
        show directMap sees K ν.atZero (Real.exp (s * 1) • q.1.DKV, q.1.2) v * q.2
          = directMap sees K ν.atZero q.1 v * q.2
        simp only [directMap, directScores, map_scale_ez hε]
  -- and independent
  have hJinj : Function.Injective J := by
    refine (injective_iff_map_eq_zero J).2 fun p hp => ?_
    rw [hJ] at hp
    have e0 : Φ ((0 : ℝ) • p.1) = q := by rw [zero_smul, h0]
    have t1 : p.2 = 0 := eq_zero_of_sumLin_ez fun ε hε => by
      have e1 : (Φ' p.1).1.DKV + sumLin_ez ν.scales p.2 • q.1.DKV = 0 :=
        congrArg (fun r => r.1.1) hp
      refine neg_eq_zero.1 (scale_eq_zero_ez (W := fun s : ℝ => (Φ (s • p.1)).1.DKV)
        (W₀ := q.1.DKV) (r := -sumLin_ez ν.scales p.2) ?_ (congrArg (fun r => r.1.1) e0)
        (fun s => ?_) h1)
      · rw [neg_smul, ← eq_neg_of_add_eq_zero_left e1]
        exact (hasDerivAt_ray_ez hΦ.hasFDerivAt p.1).fst.fst
      · obtain ⟨σ, hσ, e⟩ := hin (s • p.1)
        have hG := hσ.passes_G
        rw [hε] at hG
        exact ⟨σ.G, hG, congrArg (fun r => r.1.1) e⟩
    rw [t1, map_zero, zero_smul, add_zero] at hp
    exact Prod.ext ((map_eq_zero_iff Φ' hinj).1 hp) t1
  have hle := Submodule.finrank_mono (show LinearMap.range J ≤ still_ez R q by
    rintro _ ⟨p, rfl⟩; exact hmem p)
  rw [LinearMap.finrank_range_of_inj hJinj, Module.finrank_prod, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hle
  exact hle

end LatentDirect

omit [DecidableEq T] [DecidableEq d] in
/-- **The exact directions of a layer that has no normalization inside.** -/
private theorem finrank_stillOut_chart_ez {κ : LayerKind T} {t : T} (h : κ.Scope d t)
    {q : (κ.spec d).Wt} (hq : ∃ (Φ : (Fin κ.sym → ℝ) → (κ.spec d).Wt)
      (Φ' : (Fin κ.sym → ℝ) →L[ℝ] (κ.spec d).Wt), HasStrictFDerivAt Φ Φ' 0 ∧ Φ 0 = q
        ∧ Function.Injective Φ' ∧ ∀ m, κ.Inside q (Φ m)) :
    κ.sym + 0 ≤ Module.finrank ℝ (stillOut_ez (κ.spec d) q) := by
  obtain ⟨Φ, Φ', hΦ, h0, hinj, hin⟩ := hq
  have hle : LinearMap.range Φ'.toLinearMap ≤ stillOut_ez (κ.spec d) q := by
    rintro _ ⟨m, rfl⟩
    exact mem_still_family_ez (R := fun q' => (κ.spec d).out q' = (κ.spec d).out q)
      hΦ.hasFDerivAt h0 (fun m => funext fun v => (hin m).out_eq h v) m
  have h1 := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj (f := Φ'.toLinearMap) hinj, Module.finrank_fin_fun] at h1
  exact h1

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
/-- A matrix that depends linearly on the weights, with any values, is not zero at generic
weights. -/
private theorem generically_ne_zero_ez {E m : Type} [Fintype d] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype m] [Nonempty d] [Nonempty m]
    (l : E →ₗ[ℝ] Matrix d m ℝ) (hl : Function.Surjective l) : Generically fun q => l q ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty d›
  obtain ⟨j⟩ := ‹Nonempty m›
  obtain ⟨q, hq⟩ := hl (Matrix.of fun _ _ => 1)
  refine ⟨fun q => l q i j, (LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℝ i j ∘ₗ l)).analyticOnNhd _, ⟨q, ?_⟩, fun q h h0 => h ?_⟩
  · show l q i j ≠ 0
    rw [hq]
    exact one_ne_zero
  · show l q i j = 0
    rw [h0]
    rfl

omit [DecidableEq T] in
/-- **The exact directions of one layer with `ε = 0`:** at generic weights they form a space of
dimension at least the number of layer symmetries plus the number of normalized latents. -/
theorem generically_finrank_stillOut_ez (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) (t : T)
    (h : κ.Scope d t) : Generically fun q : (κ.atZero.spec d).Wt =>
      κ.sym + κ.latentScales ≤ Module.finrank ℝ (stillOut_ez (κ.atZero.spec d) q) := by
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hchart := κ.generically_exists_chart hd t h
  cases κ with
  | attention sees H dh K b Rot => exact hchart.mono fun q hq => finrank_stillOut_chart_ez h hq
  | tanh hid => exact hchart.mono fun q hq => finrank_stillOut_chart_ez h hq
  | gelu hid => exact hchart.mono fun q hq => finrank_stillOut_chart_ez h hq
  | swiglu hid => exact hchart.mono fun q hq => finrank_stillOut_chart_ez h hq
  | geglu hid => exact hchart.mono fun q hq => finrank_stillOut_chart_ez h hq
  | mla sees H dh dc dq dR K Rot ν ν' =>
    obtain ⟨h1, h2, h3, h4, -, -, h7, -, -, -, hR, -, hK⟩ := h
    have hc : Nonempty dc := Fintype.card_pos_iff.1 (by
      rcases Nat.eq_zero_or_pos (Fintype.card dh) with h0 | h0
      · rw [h0, Nat.mul_zero] at h7; omega
      · omega)
    have hq0 : Nonempty dq := Fintype.card_pos_iff.1 (by omega)
    have g1 := generically_ne_zero_ez (E := MlaWt d H dh dc dq dR)
      { toFun := fun q => q.1.DKV, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      fun M => ⟨((M, 0, 0, 0, 0, 0, 0), 0), rfl⟩
    have g2 := generically_ne_zero_ez (E := MlaWt d H dh dc dq dR)
      { toFun := fun q => q.1.DQ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      fun M => ⟨((0, M, 0, 0, 0, 0, 0), 0), rfl⟩
    refine (hchart.and (g1.and g2)).mono ?_
    rintro q ⟨⟨Φ, Φ', hΦ, h0, hinj, hin⟩, e1, e2⟩
    exact finrank_stillOut_mla_ez sees K Rot hR hK ν ν' hΦ h0 hinj hin e1 e2
  | mlaDirect sees H dh dc dR K Rot ν =>
    obtain ⟨h1, -, -, h7, -, -, hR, -, hK⟩ := h
    have hc : Nonempty dc := Fintype.card_pos_iff.1 (by
      rcases Nat.eq_zero_or_pos (Fintype.card dh) with h0 | h0
      · rw [h0, Nat.mul_zero] at h7; omega
      · omega)
    have g1 := generically_ne_zero_ez (E := DirectWt d H dh dc dR)
      { toFun := fun q => q.1.DKV, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      fun M => ⟨((M, 0, 0, 0, 0, 0), 0), rfl⟩
    refine (hchart.and g1).mono ?_
    rintro q ⟨⟨Φ, Φ', hΦ, h0, hinj, hin⟩, e1⟩
    exact finrank_stillOut_direct_ez sees K Rot hR hK ν hΦ h0 hinj hin e1

/-! ### The change of basis `exp Y` of a network -/

/-- `Y ↦ W exp Y` has the derivative `Y ↦ W Y` at `0`. -/
private theorem hasFDerivAt_mul_exp_ez {m : Type*} [Fintype m] (W : Matrix m d ℝ) :
    ∃ W' : Matrix d d ℝ →L[ℝ] Matrix m d ℝ, HasFDerivAt
      (fun Y : Matrix d d ℝ => W * NormedSpace.exp Y) W' 0 ∧ ∀ Y, W' Y = W * Y := by
  let l : Matrix d d ℝ →ₗ[ℝ] Matrix m d ℝ :=
    { toFun := fun M => W * M, map_add' := Matrix.mul_add W, map_smul' := fun c M =>
        Matrix.mul_smul W c M }
  exact ⟨(LinearMap.toContinuousLinearMap l).comp (ContinuousLinearMap.id ℝ _),
    (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp (0 : Matrix d d ℝ)
      Skips.hasStrictFDerivAt_matrix_exp_zero.hasFDerivAt, fun _ => rfl⟩

/-- `Y ↦ (exp Y)⁻¹ W = exp (-Y) W` is differentiable at `0`. -/
private theorem differentiableAt_exp_inv_mul_ez {m : Type*} [Fintype m] (W : Matrix d m ℝ) :
    DifferentiableAt ℝ (fun Y : Matrix d d ℝ => (NormedSpace.exp Y)⁻¹ * W) 0 := by
  let l : Matrix d d ℝ →ₗ[ℝ] Matrix d m ℝ :=
    { toFun := fun M => M * W, map_add' := fun M M' => Matrix.add_mul M M' W,
      map_smul' := fun c M => Matrix.smul_mul c M W }
  have hg : HasFDerivAt (fun Y : Matrix d d ℝ => NormedSpace.exp Y)
      (ContinuousLinearMap.id ℝ (Matrix d d ℝ))
      ((-ContinuousLinearMap.id ℝ (Matrix d d ℝ)) 0) := by
    rw [map_zero]
    exact Skips.hasStrictFDerivAt_matrix_exp_zero.hasFDerivAt
  have h1 := hg.comp (0 : Matrix d d ℝ) (-ContinuousLinearMap.id ℝ (Matrix d d ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun Y : Matrix d d ℝ => (NormedSpace.exp Y)⁻¹) _ 0 :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun Y => (Matrix.exp_neg Y).symm)
  exact ((LinearMap.toContinuousLinearMap l).hasFDerivAt.comp (0 : Matrix d d ℝ)
    h2).differentiableAt

omit [DecidableEq T] in
/-- The change of basis of the weights of a layer with the matrix `exp Y` is differentiable at
`Y = 0`. -/
theorem differentiableAt_changeBasis_ez (κ : LayerKind T) (q : (κ.spec d).Wt) :
    DifferentiableAt ℝ (fun Y : Matrix d d ℝ => κ.changeBasis (NormedSpace.exp Y) q) 0 := by
  have hR : ∀ {m : Type} [Fintype m] (W : Matrix d m ℝ), DifferentiableAt ℝ
      (fun Y : Matrix d d ℝ => (NormedSpace.exp Y)⁻¹ * W) 0 := fun W =>
    differentiableAt_exp_inv_mul_ez W
  have hW : ∀ {m : Type} [Fintype m] (W : Matrix m d ℝ), DifferentiableAt ℝ
      (fun Y : Matrix d d ℝ => W * NormedSpace.exp Y) 0 := fun W => by
    obtain ⟨W', hW, -⟩ := hasFDerivAt_mul_exp_ez W
    exact hW.differentiableAt
  cases κ with
  | attention sees H dh K b Rot =>
    exact ((differentiableAt_pi.2 fun i => hR _).prodMk ((differentiableAt_pi.2 fun i =>
      hR _).prodMk (differentiableAt_pi.2 fun i => hR _))).prodMk (hW _)
  | tanh hid => exact (hR _).prodMk (hW _)
  | gelu hid => exact (hR _).prodMk (hW _)
  | swiglu hid => exact ((hR _).prodMk (hR _)).prodMk (hW _)
  | geglu hid => exact ((hR _).prodMk (hR _)).prodMk (hW _)
  | mla sees H dh dc dq dR K Rot ν ν' =>
    exact ((hR _).prodMk ((hR _).prodMk ((hR _).prodMk (differentiableAt_const _)))).prodMk (hW _)
  | mlaDirect sees H dh dc dR K Rot ν =>
    exact ((hR _).prodMk ((hR _).prodMk ((differentiableAt_pi.2 fun i => hR _).prodMk
      ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
        (differentiableAt_pi.2 fun i => hR _)))))).prodMk (hW _)

omit [DecidableEq T] in
/-- The change of basis with the matrix `1` keeps the weights. -/
theorem changeBasis_one_ez (κ : LayerKind T) (q : (κ.spec d).Wt) :
    κ.changeBasis 1 q = q := by
  have h1 : ∀ {m : Type} (W : Matrix d m ℝ), (1 : Matrix d d ℝ)⁻¹ * W = W := fun W => by
    rw [inv_one, Matrix.one_mul]
  cases κ with
  | attention sees H dh K b Rot =>
    exact Prod.ext (Prod.ext (funext fun i => h1 _) (Prod.ext (funext fun i => h1 _)
      (funext fun i => h1 _))) (Matrix.mul_one _)
  | tanh hid => exact Prod.ext (h1 _) (Matrix.mul_one _)
  | gelu hid => exact Prod.ext (h1 _) (Matrix.mul_one _)
  | swiglu hid => exact Prod.ext (Prod.ext (h1 _) (h1 _)) (Matrix.mul_one _)
  | geglu hid => exact Prod.ext (Prod.ext (h1 _) (h1 _)) (Matrix.mul_one _)
  | mla sees H dh dc dq dR K Rot ν ν' =>
    exact Prod.ext (Prod.ext (h1 _) (Prod.ext (h1 _) (Prod.ext (h1 _) rfl))) (Matrix.mul_one _)
  | mlaDirect sees H dh dc dR K Rot ν =>
    exact Prod.ext (Prod.ext (h1 _) (Prod.ext (h1 _) (Prod.ext (funext fun i => h1 _)
      (Prod.ext rfl (Prod.ext rfl (funext fun i => h1 _)))))) (Matrix.mul_one _)

section Network

variable {Mid : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]

omit [Fintype T] [DecidableEq T] in
/-- **The directions of the change of basis:** if the network is the same after the change of basis
with `exp Y`, `Y` antisymmetric, where `N Y` is the changed middle part, then there are exact
directions that depend linearly on `Y` and move `E` along `E Y`. -/
theorem exists_cobDir_ez (θ : NetParams d dIn dOut Mid) {N : Matrix d d ℝ → Mid}
    (hN : DifferentiableAt ℝ N 0) (hN0 : N 0 = θ.2.1) {R : NetParams d dIn dOut Mid → Prop}
    (hR : ∀ Y ∈ Skips.antisymmetric d, R (θ.1 * NormedSpace.exp Y, N Y,
      (NormedSpace.exp Y)⁻¹ * θ.2.2)) :
    ∃ J : Skips.antisymmetric d →ₗ[ℝ] NetParams d dIn dOut Mid,
      ∀ Y, J Y ∈ still_ez R θ ∧ (J Y).1 = θ.1 * (Y : Matrix d d ℝ) := by
  -- the derivative of `Y ↦ (E exp Y, N Y, (exp Y)⁻¹ D)` at `0`
  obtain ⟨E', hE, hE'⟩ := hasFDerivAt_mul_exp_ez θ.1
  have hD := (differentiableAt_exp_inv_mul_ez θ.2.2).hasFDerivAt
  have hΦ : HasFDerivAt (fun Y : Matrix d d ℝ => ((θ.1 * NormedSpace.exp Y, N Y,
      (NormedSpace.exp Y)⁻¹ * θ.2.2) : NetParams d dIn dOut Mid)) _ 0 :=
    hE.prodMk (hN.hasFDerivAt.prodMk hD)
  have hΦ' := HasFDerivAt.comp (0 : Skips.antisymmetric d) (f := (Skips.antisymmetric d).subtypeL)
    (by rw [map_zero]; exact hΦ) (Skips.antisymmetric d).subtypeL.hasFDerivAt
  refine ⟨ContinuousLinearMap.toLinearMap _, fun Y =>
    ⟨mem_still_family_ez hΦ' ?_ (fun Y => hR _ Y.2) Y, hE' _⟩⟩
  show ((θ.1 * NormedSpace.exp (0 : Matrix d d ℝ), N 0, (NormedSpace.exp (0 : Matrix d d ℝ))⁻¹
    * θ.2.2) : NetParams d dIn dOut Mid) = θ
  rw [NormedSpace.exp_zero, Matrix.mul_one, inv_one, Matrix.one_mul, hN0]
  rfl

omit [Fintype T] [DecidableEq T] [Fintype dOut] in
/-- **The change of basis and the scale are independent:** `E Y + s E = 0` with independent columns
of `E` gives `Y = -s I`, and an antisymmetric matrix has a zero diagonal. -/
theorem eq_zero_of_mul_add_smul_ez [Nonempty d] {E : Matrix dIn d ℝ}
    (hE : E.rank = Fintype.card d) {Y : Matrix d d ℝ} (hY : Y ∈ Skips.antisymmetric d) {s : ℝ}
    (h : E * Y + s • E = 0) : Y = 0 ∧ s = 0 := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix d dIn ℝ, B * E = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.1
      (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
  have h1 : Y + s • (1 : Matrix d d ℝ) = 0 := by
    have h2 := congrArg (fun M : Matrix dIn d ℝ => (B * M : Matrix d d ℝ)) h
    simpa only [Matrix.mul_add, ← Matrix.mul_assoc, hB, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_zero] using h2
  have hYt : Yᵀ = -Y := hY
  -- the diagonal of `Y` is zero
  obtain ⟨i⟩ := ‹Nonempty d›
  have h3 : Y i i = -Y i i := congrFun (congrFun hYt i) i
  have h4 : Y i i + s * (1 : Matrix d d ℝ) i i = 0 := congrFun (congrFun h1 i) i
  rw [Matrix.one_apply_eq, mul_one] at h4
  have hs : s = 0 := by linarith
  rw [hs, zero_smul, add_zero] at h1
  exact ⟨h1, hs⟩

end Network

/-! ### The directions of all layers -/

omit [Fintype T] [Fintype d] [DecidableEq T] [DecidableEq d] in
/-- **Exact directions in finitely many parts of the parameters:** let `j` place the family of the
parts in the parameters `p`, and let changes of the parts with the properties `R ℓ` keep the
property `R'` of `p`. Then exact directions of the parts together are an exact direction. -/
theorem family_mem_still_ez {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {W : Fin L → Type} [∀ ℓ, NormedAddCommGroup (W ℓ)] [∀ ℓ, NormedSpace ℝ (W ℓ)]
    [∀ ℓ, FiniteDimensional ℝ (W ℓ)] {R' : P → Prop} {p : P} (j : (∀ ℓ, W ℓ) →ₗ[ℝ] P)
    {a : ∀ ℓ, W ℓ} {R : ∀ ℓ, W ℓ → Prop} (ha : ∀ ℓ, R ℓ (a ℓ))
    (h : ∀ a' : ∀ ℓ, W ℓ, (∀ ℓ, R ℓ (a' ℓ)) → R' (p + j (a' - a))) {v : ∀ ℓ, W ℓ}
    (hv : ∀ ℓ, v ℓ ∈ still_ez (R ℓ) (a ℓ)) : j v ∈ still_ez R' p := by
  have e : j v = ∑ ℓ, j (Pi.single ℓ (v ℓ)) := by
    rw [← map_sum, Finset.univ_sum_single]
  rw [e]
  refine Submodule.sum_mem _ fun ℓ _ => map_mem_still_ez (j ∘ₗ LinearMap.single ℝ W ℓ)
    (fun a' ha' => ?_) (hv ℓ)
  -- the family with one changed part
  have h1 : Pi.single ℓ (a' - a ℓ) = Function.update a ℓ a' - a := by
    funext ℓ'
    rcases eq_or_ne ℓ' ℓ with rfl | hne
    · rw [Pi.single_eq_same, Pi.sub_apply, Function.update_self]
    · rw [Pi.single_eq_of_ne hne, Pi.sub_apply, Function.update_of_ne hne, sub_self]
  show R' (p + j (Pi.single ℓ (a' - a ℓ)))
  rw [h1]
  refine h _ fun ℓ' => ?_
  rcases eq_or_ne ℓ' ℓ with rfl | hne
  · rw [Function.update_self]
    exact ha'
  · rw [Function.update_of_ne hne]
    exact ha ℓ'

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **Exact directions of all layers together:** `j` places the weights of the layers in the
parameters, and the property `R'` depends on them only through the maps of the layers. -/
theorem layers_mem_still_ez {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {κ : Fin L → LayerSpec T d} {R' : P → Prop} {p : P} (j : LayerWts κ →ₗ[ℝ] P)
    {w v : LayerWts κ} (h : ∀ w', lyr κ w' = lyr κ w → R' (p + j (w' - w)))
    (hv : ∀ ℓ, v ℓ ∈ stillOut_ez (κ ℓ) (w ℓ)) : j v ∈ still_ez R' p :=
  family_mem_still_ez (R := fun ℓ q' => (κ ℓ).out q' = (κ ℓ).out (w ℓ)) j (fun _ => rfl)
    (fun w' hw' => h w' (funext hw')) hv

omit [Fintype T] [Fintype d] [DecidableEq T] [DecidableEq d] in
/-- The map of a layer whose write is multiplied by `r`. -/
theorem out_smul_write_ez (s : LayerSpec T d) (r : ℝ) (q : s.Wt) (v : Matrix T d ℝ) :
    s.out (q.1, r • q.2) v = r • s.out q v :=
  Matrix.mul_smul _ _ _

/-! ### Residual networks -/

omit [Fintype T] [Fintype dOut] [DecidableEq T] [DecidableEq d] in
/-- **The scale of a residual network:** if the hidden states are normalized with `ε = 0`, then
`E ↦ c E` and `W_write ↦ c W_write` multiply all hidden states by `c > 0` and keep the function. -/
private theorem residualFam_scale_ez (κ : Fin L → LayerSpec T d) {c : ℝ} (hc : 0 < c)
    (θ : NetParams d dIn dOut (LayerWts κ)) :
    residualFam κ (.rms 0) ((c • θ.1, fun ℓ => ((θ.2.1 ℓ).1, c • (θ.2.1 ℓ).2), θ.2.2) :
      NetParams d dIn dOut (LayerWts κ)) = residualFam κ (.rms 0) θ := by
  funext x
  have hN : ∀ (ℓ : Fin (L + 1)) (h : Matrix T d ℝ), (HiddenNorm.rms (L := L) 0).map ℓ (c • h)
      = (HiddenNorm.rms (L := L) 0).map ℓ h := fun _ h => rmsNorm_zero_smul_ez hc h
  have hh : ∀ ℓ, residualHidden (lyr κ fun ℓ => ((θ.2.1 ℓ).1, c • (θ.2.1 ℓ).2))
      (HiddenNorm.rms (L := L) 0).map (c • (x * θ.1)) ℓ
        = c • residualHidden (lyr κ θ.2.1) (HiddenNorm.rms (L := L) 0).map (x * θ.1) ℓ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rfl
    | succ ℓ ih =>
      rw [residualHidden_succ, residualHidden_succ, ih, hN, smul_add]
      exact congrArg _ (out_smul_write_ez (κ ℓ) c (θ.2.1 ℓ) _)
  show (HiddenNorm.rms (L := L) 0).map _ (residualHidden _ _ (x * (c • θ.1)) _) * θ.2.2
    = (HiddenNorm.rms (L := L) 0).map _ (residualHidden _ _ (x * θ.1) _) * θ.2.2
  rw [Matrix.mul_smul, hh, hN]

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- The generic weights: `E` has independent columns, and every layer has its exact directions. -/
theorem generically_net_ez {Mid : Type} [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
    [FiniteDimensional ℝ Mid] (hIn : Fintype.card d ≤ Fintype.card dIn)
    {κ : Fin L → LayerSpec T d} {Q : ∀ ℓ, (κ ℓ).Wt → Prop} (hQ : ∀ ℓ, Generically (Q ℓ))
    (l : Mid →ₗ[ℝ] LayerWts κ) (hl : Function.Surjective l) :
    Generically fun θ : NetParams d dIn dOut Mid =>
      θ.1.rank = Fintype.card d ∧ ∀ ℓ, Q ℓ (l θ.2.1 ℓ) := by
  refine (generically_coord_fd (generically_rank_eq_card hIn) (netE_fd Mid) fun E =>
    ⟨(E, 0, 0), rfl⟩).and (Generically.all fun ℓ => ?_)
  refine generically_coord_fd (P := NetParams d dIn dOut Mid) (hQ ℓ)
    { toFun := fun θ => l θ.2.1 ℓ
      map_add' := fun θ θ' => congrFun (map_add l θ.2.1 θ'.2.1) ℓ
      map_smul' := fun c θ => congrFun (map_smul l c θ.2.1) ℓ } fun q => ?_
  obtain ⟨m, hm⟩ := hl (Pi.single (M := fun ℓ => (κ ℓ).Wt) ℓ q)
  exact ⟨(0, m, 0), (congrFun hm ℓ).trans (Pi.single_eq_same (M := fun ℓ => (κ ℓ).Wt) ℓ q)⟩

set_option linter.unusedSectionVars false in
/-- **Residual networks with `ε = 0`:** one more redundant parameter for the scale of the network,
and one for each normalized latent. -/
theorem ae_funDimOf_residual_zero_le (κ : Fin L → LayerKind T) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (μ : Measure (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).atZero.spec d)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (fun ℓ => (κ ℓ).atZero.spec d) (.rms 0)) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + 1
          + ∑ ℓ, ((κ ℓ).sym + (κ ℓ).latentScales))
      ≤ Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).atZero.spec d)) := by
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [(generically_net_ez (dOut := dOut) hIn
    (fun ℓ => generically_finrank_stillOut_ez (κ ℓ) hd t (hκ ℓ)) LinearMap.id
      Function.surjective_id).ae μ] with θ hθ
  obtain ⟨hE, hw⟩ := hθ
  -- the change of basis
  obtain ⟨J₁, hJ₁⟩ := exists_cobDir_ez θ
    (N := fun Y ℓ => (κ ℓ).atZero.changeBasis (NormedSpace.exp Y) (θ.2.1 ℓ))
    (R := fun q => residualFam (fun ℓ => (κ ℓ).atZero.spec d) (.rms 0) q
      = residualFam (fun ℓ => (κ ℓ).atZero.spec d) (.rms 0) θ)
    (differentiableAt_pi.2 fun ℓ => differentiableAt_changeBasis_ez _ _)
    (funext fun ℓ => by rw [NormedSpace.exp_zero, changeBasis_one_ez])
    fun Y hY => funext fun x => residualFam_changeBasis (fun ℓ => (κ ℓ).atZero) (.rms 0)
      (Skips.exp_mem_orthogonalGroup_of_transpose_eq_neg hY) θ x
  -- the scale of the network
  let S : NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).atZero.spec d) :=
    (θ.1, fun ℓ => (0, (θ.2.1 ℓ).2), 0)
  -- the layers
  let j : (LayerWts fun ℓ => (κ ℓ).atZero.spec d) →ₗ[ℝ]
      NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).atZero.spec d) :=
    { toFun := fun v => (0, v, 0)
      map_add' := fun _ _ => Prod.ext (add_zero _).symm (Prod.ext rfl (add_zero _).symm)
      map_smul' := fun c _ => Prod.ext (smul_zero c).symm (Prod.ext rfl (smul_zero c).symm) }
  let V : ∀ ℓ, Submodule ℝ ((κ ℓ).atZero.spec d).Wt := fun ℓ =>
    stillOut_ez ((κ ℓ).atZero.spec d) (θ.2.1 ℓ)
  let j' : (∀ ℓ, V ℓ) →ₗ[ℝ] (LayerWts fun ℓ => (κ ℓ).atZero.spec d) :=
    LinearMap.pi fun ℓ => (V ℓ).subtype ∘ₗ LinearMap.proj ℓ
  let J : (Skips.antisymmetric d × ℝ × ∀ ℓ, V ℓ) →ₗ[ℝ]
      NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).atZero.spec d) :=
    J₁.coprod ((LinearMap.toSpanSingleton ℝ _ S).coprod (j ∘ₗ j'))
  have hJ : ∀ p, J p = J₁ p.1 + (p.2.1 • S + j fun ℓ => (p.2.2 ℓ : ((κ ℓ).atZero.spec d).Wt)) :=
    fun p => rfl
  have key := funDimOf_add_finrank_ez (F := residualFam (fun ℓ => (κ ℓ).atZero.spec d) (.rms 0))
    (θ := θ) J (fun p hp => ?_) fun p => ?_
  · rw [Module.finrank_prod, Module.finrank_prod, Skips.finrank_antisymmetric, Module.finrank_self,
      Module.finrank_pi_fintype] at key
    have h1 : ∑ ℓ, ((κ ℓ).sym + (κ ℓ).latentScales) ≤ ∑ ℓ, Module.finrank ℝ (V ℓ) :=
      Finset.sum_le_sum fun ℓ _ => hw ℓ
    omega
  · -- the embedding shows the change of basis and the scale, and then the layers are left
    rw [hJ] at hp
    have e1 : (J₁ p.1).1 + (p.2.1 • θ.1 + 0) = 0 := congrArg (fun q => q.1) hp
    rw [(hJ₁ p.1).2, add_zero] at e1
    obtain ⟨hY, hs⟩ := eq_zero_of_mul_add_smul_ez hE p.1.2 e1
    have hY' : p.1 = 0 := Subtype.ext hY
    rw [hY', hs, map_zero, zero_smul, zero_add, zero_add] at hp
    exact Prod.ext hY' (Prod.ext hs (funext fun ℓ => Subtype.ext
      (congrArg (fun q => q.2.1 ℓ) hp)))
  · -- all of them are exact
    rw [hJ]
    refine Submodule.add_mem _ (hJ₁ p.1).1 (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_)
    · refine mem_still_ez (fun s : ℝ => (Real.exp (s * 1) • θ.1,
        fun ℓ => ((θ.2.1 ℓ).1, Real.exp (s * 1) • (θ.2.1 ℓ).2), θ.2.2)) ?_ ?_ fun s => ?_
      · simp only [zero_mul, Real.exp_zero, one_smul]
        rfl
      · exact ((hasDerivAt_exp_smul_ez 1 θ.1).congr_deriv (one_smul ℝ _)).prodMk
          ((hasDerivAt_pi.2 fun ℓ => (hasDerivAt_const _ _).prodMk
            ((hasDerivAt_exp_smul_ez 1 (θ.2.1 ℓ).2).congr_deriv (one_smul ℝ _))).prodMk
              (hasDerivAt_const _ _))
      · exact residualFam_scale_ez _ (Real.exp_pos _) θ
    · refine layers_mem_still_ez j (w := θ.2.1) (fun w' hw' => ?_) fun ℓ => (p.2.2 ℓ).2
      have e : θ + j (w' - θ.2.1) = (θ.1, w', θ.2.2) :=
        Prod.ext (add_zero _) (Prod.ext (add_sub_cancel _ _) (add_zero _))
      rw [e]
      funext x
      show residualEval (lyr _ w') _ θ.1 θ.2.2 x = _
      rw [hw']
      rfl

/-! ### Static hyper-connections: the changes of the connections -/

section ConstantRank

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The kernel of the derivative at a point of largest rank consists of exact directions** (the
constant rank theorem): if `DG(p)` has the largest rank and `DG(p) v = 0`, there is a curve through
`p` with the velocity `v` along which `G` does not change. -/
private theorem mem_still_of_fderiv_ez {G : E → F} (hG : ContDiff ℝ 1 G) {p : E}
    (hmax : ∀ q, Module.finrank ℝ (LinearMap.range (fderiv ℝ G q).toLinearMap)
      ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ G p).toLinearMap)) {v : E}
    (hv : fderiv ℝ G p v = 0) : v ∈ still_ez (fun q => G q = G p) p := by
  have hGd : ∀ q, HasFDerivAt G (fderiv ℝ G q) q := fun q =>
    (hG.differentiable one_ne_zero q).hasFDerivAt
  set D := fderiv ℝ G p with hD
  -- projections `π` onto the range and `κ` onto the kernel of `D = DG(p)`
  let A : Submodule ℝ F := LinearMap.range D.toLinearMap
  let N : Submodule ℝ E := LinearMap.ker D.toLinearMap
  obtain ⟨π₀, hπ₀⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
  obtain ⟨κ₀, hκ₀⟩ := N.subtype.exists_leftInverse_of_injective N.ker_subtype
  let π : F →L[ℝ] A := LinearMap.toContinuousLinearMap π₀
  let κ : E →L[ℝ] N := LinearMap.toContinuousLinearMap κ₀
  have hπ : ∀ y : A, π y = y := fun y => LinearMap.congr_fun hπ₀ y
  have hκ : ∀ y : N, κ y = y := fun y => LinearMap.congr_fun hκ₀ y
  -- the derivative `(π D, κ)` of `Φ = (π G, κ)` is an equivalence
  have hinj : Function.Injective ((π.comp D).prod κ).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h1 : π (D x) = 0 := congrArg Prod.fst hx
    have h2 : κ x = 0 := congrArg Prod.snd hx
    have h3 : D x = 0 := congrArg Subtype.val ((hπ ⟨D x, x, rfl⟩).symm.trans h1)
    exact congrArg Subtype.val ((hκ ⟨x, h3⟩).symm.trans h2)
  let e : E ≃L[ℝ] A × N := (LinearEquiv.ofInjectiveOfFinrankEq _ hinj (by
    rw [Module.finrank_prod]
    exact (LinearMap.finrank_range_add_finrank_ker D.toLinearMap).symm)).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] A × N) = (π.comp D).prod κ := by ext x <;> rfl
  let Φ : E → A × N := fun x => (π (G x), κ x)
  have hΦ : ContDiff ℝ 1 Φ := (π.contDiff.comp hG).prodMk κ.contDiff
  have hΦq : ∀ q, HasFDerivAt Φ ((π.comp (fderiv ℝ G q)).prod κ) q := fun q =>
    (π.hasFDerivAt.comp q (hGd q)).prodMk κ.hasFDerivAt
  have hΦ' : HasFDerivAt Φ (e : E →L[ℝ] A × N) p := he ▸ hΦq p
  -- the inverse `ψ` of `Φ` near `Φ p`, and the line through `Φ p` in the direction `(0, v)`
  let φ := ContDiffAt.toOpenPartialHomeomorph (n := 1) Φ hΦ.contDiffAt hΦ' one_ne_zero
  have hφ : ∀ x, φ x = Φ x := fun _ => rfl
  have hpφ : p ∈ φ.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source (n := 1) hΦ.contDiffAt hΦ' one_ne_zero
  have hψ : ContDiffAt ℝ 1 φ.symm (Φ p) :=
    ContDiffAt.to_localInverse (n := 1) hΦ.contDiffAt hΦ' one_ne_zero
  let w : A × N := (0, ⟨v, hv⟩)
  let l : ℝ → A × N := fun s => Φ p + s • w
  have hl0 : l 0 = Φ p := by
    show Φ p + (0 : ℝ) • w = Φ p
    rw [zero_smul, add_zero]
  have hl : ∀ s, HasDerivAt l w s := fun s => by
    have h := ((hasDerivAt_id' s).smul_const w).const_add (Φ p)
    rwa [one_smul] at h
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), l s ∈ φ.target ∧ ContDiffAt ℝ 1 φ.symm (l s) := by
    have h1 : ∀ᶠ y in 𝓝 (l 0), y ∈ φ.target ∧ ContDiffAt ℝ 1 φ.symm y := by
      rw [hl0]
      have h2 : ∀ᶠ y in 𝓝 (Φ p), y ∈ φ.target := φ.open_target.mem_nhds (φ.map_source hpφ)
      exact h2.and (hψ.eventually (by simp))
    exact (hl 0).continuousAt.eventually h1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  -- along the curve `ψ (l s)` the derivative of `Φ` is that of the line
  have hc : ∀ s ∈ Metric.ball (0 : ℝ) r, HasDerivAt (fun s => φ.symm (l s))
      (fderiv ℝ φ.symm (l s) w) s := fun s hs =>
    ((hball s hs).2.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (hl s)
  have hM : ∀ s ∈ Metric.ball (0 : ℝ) r, ∀ y : A × N,
      ((π (fderiv ℝ G (φ.symm (l s)) (fderiv ℝ φ.symm (l s) y)),
        κ (fderiv ℝ φ.symm (l s) y)) : A × N) = y := by
    intro s hs y
    have h1 := (hΦq (φ.symm (l s))).comp (l s)
      ((hball s hs).2.differentiableAt one_ne_zero).hasFDerivAt
    have h2 : Φ ∘ φ.symm =ᶠ[𝓝 (l s)] id := by
      filter_upwards [φ.open_target.mem_nhds (hball s hs).1] with y hy
      exact φ.right_inv hy
    exact DFunLike.congr_fun ((h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_id _)) y
  refine Submodule.subset_span ⟨fun s => φ.symm (l s), ?_, ?_, ?_⟩
  · show φ.symm (l 0) = p
    rw [hl0]
    exact φ.left_inv hpφ
  · -- the velocity at `0`: `(π D, κ)` maps it to `(0, v)`, as it does with `v`
    have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr
    refine (hc 0 h0).congr_deriv (hinj ?_)
    have h1 := hM 0 h0 w
    have h2 : φ.symm (l 0) = p := by rw [hl0]; exact φ.left_inv hpφ
    rw [h2] at h1
    refine h1.trans ?_
    show w = (π (D v), κ v)
    rw [hv, map_zero, hκ ⟨v, hv⟩]
  · -- the derivative of `G` along the curve vanishes: `π` is injective on the range of `DG`
    have hd : ∀ s ∈ Metric.ball (0 : ℝ) r,
        HasDerivWithinAt (fun s => G (φ.symm (l s))) 0 (Metric.ball 0 r) s := by
      intro s hs
      have h1 := (hGd (φ.symm (l s))).comp_hasDerivAt s (hc s hs)
      refine (h1.congr_deriv ?_).hasDerivWithinAt
      let B : Submodule ℝ F := LinearMap.range (fderiv ℝ G (φ.symm (l s))).toLinearMap
      have hsurj : Function.Surjective (π.toLinearMap.domRestrict B) := fun y =>
        ⟨⟨_, fderiv ℝ φ.symm (l s) (y, 0), rfl⟩, congrArg Prod.fst (hM s hs (y, 0))⟩
      have hBA : Module.finrank ℝ B = Module.finrank ℝ A :=
        le_antisymm (hmax _) (LinearMap.finrank_le_finrank_of_surjective hsurj)
      have hBinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hBA).2 hsurj
      have h2 : π.toLinearMap.domRestrict B ⟨_, fderiv ℝ φ.symm (l s) w, rfl⟩ = 0 :=
        congrArg Prod.fst (hM s hs w)
      exact congrArg Subtype.val (hBinj (h2.trans (map_zero _).symm))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with s hs
    have hbound := (convex_ball (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun _ _ => norm_zero.le) (Metric.mem_ball_self hr) hs
    rw [zero_mul] at hbound
    have h1 := sub_eq_zero.1 (norm_le_zero_iff.1 hbound)
    rw [h1, hl0]
    exact congrArg G (φ.left_inv hpφ)

end ConstantRank

section Rescaling

/-- The products of the mixing matrices, one factor at a time. -/
private theorem mixing_succ_ez (A : Fin L → Matrix (Fin n) (Fin n) ℝ) {j : Fin (L + 1)}
    {ℓ : Fin L} (h : j ≤ ℓ.castSucc) : mixing A j ℓ.succ = A ℓ * mixing A j ℓ.castSucc := by
  simp only [mixing, Fin.induction_succ, ite_eq_left h]

/-- The empty products are `1`. -/
private theorem mixing_self_ez (A : Fin L → Matrix (Fin n) (Fin n) ℝ) (k : Fin (L + 1)) :
    mixing A k k = 1 := by
  induction k using Fin.cases with
  | zero => rfl
  | succ ℓ => simp only [mixing, Fin.induction_succ, ite_eq_right (not_le.2 ℓ.castSucc_lt_succ)]

/-- **Factors of the mixing matrices that telescope:** if `A'_ℓ = e^{g_ℓ - g_{ℓ-1}} A_ℓ`, then the
product from `j` to `k` gets the factor `e^{g_k - g_j}`. -/
private theorem mixing_exp_ez {A A' : Fin L → Matrix (Fin n) (Fin n) ℝ} {g : Fin (L + 1) → ℝ}
    (hA : ∀ ℓ, A' ℓ = Real.exp (g ℓ.succ - g ℓ.castSucc) • A ℓ) {j k : Fin (L + 1)} (h : j ≤ k) :
    mixing A' j k = Real.exp (g k - g j) • mixing A j k := by
  induction k using Fin.induction with
  | zero =>
    obtain rfl : j = 0 := Fin.le_zero_iff.1 h
    rw [sub_self, Real.exp_zero, one_smul]
    rfl
  | succ ℓ ih =>
    rcases h.eq_or_lt with rfl | h
    · rw [mixing_self_ez, mixing_self_ez, sub_self, Real.exp_zero, one_smul]
    · have h' : j ≤ ℓ.castSucc := Fin.le_castSucc_iff.2 h
      rw [mixing_succ_ez A' h', mixing_succ_ez A h', ih h', hA, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← Real.exp_add]
      congr 2
      ring

/-- **The rescalings of the connection numbers come from connections:** if the factors of `a_ℓ`,
`A_ℓ` and `b_ℓ` fit to rates `y_k` of the rows and `x_j` of the columns, the family `C_kj` gets the
factors `e^{x_j + y_k}`. -/
private theorem connMatrix_exp_ez {a a' : Fin L → Fin n → ℝ}
    {A A' : Fin L → Matrix (Fin n) (Fin n) ℝ} {b b' : Fin L → Fin n → ℝ} {g x y : Fin (L + 1) → ℝ}
    (ha : ∀ ℓ, a' ℓ = Real.exp (y ℓ.castSucc - g ℓ.castSucc) • a ℓ)
    (hA : ∀ ℓ, A' ℓ = Real.exp (g ℓ.succ - g ℓ.castSucc) • A ℓ)
    (hb : ∀ ℓ, b' ℓ = Real.exp (x ℓ.succ + g ℓ.succ) • b ℓ)
    (hlast : y (Fin.last L) = g (Fin.last L)) (h0 : x 0 = -g 0) {k j : Fin (L + 1)} (h : j ≤ k) :
    connMatrix a' A' b' k j = Real.exp (x j + y k) * connMatrix a A b k j := by
  have h1 : readRows a' k = Real.exp (y k - g k) • readRows a k := by
    refine Fin.lastCases ?_ (fun ℓ => ?_) k
    · rw [hlast, sub_self, Real.exp_zero, one_smul, readRows, readRows, Fin.snoc_last,
        Fin.snoc_last]
    · rw [readRows, readRows, Fin.snoc_castSucc, Fin.snoc_castSucc, ha]
  have h2 : writeCols b' j = Real.exp (x j + g j) • writeCols b j := by
    refine Fin.cases ?_ (fun ℓ => ?_) j
    · rw [h0, neg_add_cancel, Real.exp_zero, one_smul]
      rfl
    · rw [writeCols, writeCols, Fin.cons_succ, Fin.cons_succ, hb]
  show readRows a' k ⬝ᵥ (mixing A' j k *ᵥ writeCols b' j)
    = _ * (readRows a k ⬝ᵥ (mixing A j k *ᵥ writeCols b j))
  rw [h1, h2, mixing_exp_ez hA h, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_dotProduct,
    dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The rates of the columns and of the rows of the family `C`. -/
private abbrev Rates_ez (L : ℕ) : Type := (Fin (L + 1) → ℝ) × (Fin (L + 1) → ℝ)

/-- **The rate of the hidden state `k`** for the rates `(x, y)`: `b_0 = 𝟏` and `a_{L+1} = 𝟏^⊤` stay,
so the rates `x_0` and `y_{L+1}` are taken by the first and by the last hidden state. -/
private noncomputable def stateRate_ez (k : Fin (L + 1)) : Rates_ez L →ₗ[ℝ] ℝ :=
  if k = 0 then -(LinearMap.proj 0 ∘ₗ LinearMap.fst ℝ _ _)
  else if k = Fin.last L then LinearMap.proj (Fin.last L) ∘ₗ LinearMap.snd ℝ _ _ else 0

/-- The rate of the first hidden state. -/
private theorem stateRate_zero_ez (r : Rates_ez L) : stateRate_ez 0 r = -r.1 0 := by
  rw [stateRate_ez, ite_eq_left rfl]
  rfl

/-- The rate of the last hidden state, if there is a layer. -/
private theorem stateRate_last_ez (hL : 0 < L) (r : Rates_ez L) :
    stateRate_ez (Fin.last L) r = r.2 (Fin.last L) := by
  have h : Fin.last L ≠ 0 := fun h => hL.ne' (congrArg Fin.val h)
  rw [stateRate_ez, ite_eq_right h, ite_eq_left rfl]
  rfl

/-- The rates of `a_ℓ`, `A_ℓ` and `b_ℓ`. -/
private noncomputable def rateA_ez (ℓ : Fin L) : Rates_ez L →ₗ[ℝ] ℝ :=
  LinearMap.proj ℓ.castSucc ∘ₗ LinearMap.snd ℝ _ _ - stateRate_ez ℓ.castSucc

/-- The rate of the mixing matrix `A_ℓ`. -/
private noncomputable def rateM_ez (ℓ : Fin L) : Rates_ez L →ₗ[ℝ] ℝ :=
  stateRate_ez ℓ.succ - stateRate_ez ℓ.castSucc

/-- The rate of the write weights `b_ℓ`. -/
private noncomputable def rateB_ez (ℓ : Fin L) : Rates_ez L →ₗ[ℝ] ℝ :=
  LinearMap.proj ℓ.succ ∘ₗ LinearMap.fst ℝ _ _ + stateRate_ez ℓ.succ

/-- The connections with the factors `e^{s r}` for the rates `r`. -/
private noncomputable def connCurve_ez (c : StaticConn n L) (r : Rates_ez L) (s : ℝ) :
    StaticConn n L :=
  (fun ℓ => Real.exp (s * rateA_ez ℓ r) • c.1 ℓ, fun ℓ => Real.exp (s * rateM_ez ℓ r) • c.2.1 ℓ,
    fun ℓ => Real.exp (s * rateB_ez ℓ r) • c.2.2 ℓ)

/-- The direction of this curve. -/
private noncomputable def connDir_ez (c : StaticConn n L) : Rates_ez L →ₗ[ℝ] StaticConn n L :=
  (LinearMap.pi fun ℓ => (rateA_ez ℓ).smulRight (c.1 ℓ)).prod
    ((LinearMap.pi fun ℓ => (rateM_ez ℓ).smulRight (c.2.1 ℓ)).prod
      (LinearMap.pi fun ℓ => (rateB_ez ℓ).smulRight (c.2.2 ℓ)))

/-- At `s = 0` the connections are the given ones. -/
private theorem connCurve_zero_ez (c : StaticConn n L) (r : Rates_ez L) :
    connCurve_ez c r 0 = c := by
  simp only [connCurve_ez, zero_mul, Real.exp_zero, one_smul]

/-- The curve has this direction. -/
private theorem hasDerivAt_connCurve_ez (c : StaticConn n L) (r : Rates_ez L) :
    HasDerivAt (connCurve_ez c r) (connDir_ez c r) 0 :=
  (hasDerivAt_pi.2 fun ℓ => hasDerivAt_exp_smul_ez _ (c.1 ℓ)).prodMk
    ((hasDerivAt_pi.2 fun ℓ => hasDerivAt_exp_smul_ez _ (c.2.1 ℓ)).prodMk
      (hasDerivAt_pi.2 fun ℓ => hasDerivAt_exp_smul_ez _ (c.2.2 ℓ)))

/-- **Along this curve every `C_kj` gets the factor `e^{s (x_j + y_k)}`.** -/
private theorem connMatrix_curve_ez (hL : 0 < L) (c : StaticConn n L) (r : Rates_ez L) (s : ℝ)
    {k j : Fin (L + 1)} (h : j ≤ k) :
    connMatrix (connCurve_ez c r s).1 (connCurve_ez c r s).2.1 (connCurve_ez c r s).2.2 k j
      = Real.exp (s * r.1 j + s * r.2 k) * connMatrix c.1 c.2.1 c.2.2 k j := by
  refine connMatrix_exp_ez (g := fun k => s * stateRate_ez k r) (x := fun j => s * r.1 j)
    (y := fun k => s * r.2 k) (fun ℓ => ?_) (fun ℓ => ?_) (fun ℓ => ?_) ?_ ?_ h
  · rw [← mul_sub]; rfl
  · rw [← mul_sub]; rfl
  · rw [← mul_add]; rfl
  · rw [stateRate_last_ez hL]
  · rw [stateRate_zero_ez, mul_neg, neg_neg]

/-- **The derivative of the family `C` along the rescaling:** `Ċ_kj = (x_j + y_k) C_kj`. -/
private theorem fderiv_connDir_ez (hL : 0 < L) (c : StaticConn n L) (r : Rates_ez L)
    (q : ConnIdx L) : fderiv ℝ staticConnFamily c (connDir_ez c r) q
      = (r.1 q.1.2 + r.2 q.1.1) * staticConnFamily c q := by
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (analyticOnNhd_staticConnFamily (n := n)
    (L := L) c (Set.mem_univ _)).differentiableAt.hasFDerivAt (hasDerivAt_connCurve_ez c r)
    (connCurve_zero_ez c r).symm
  have h2 := hasDerivAt_exp_smul_ez (r.1 q.1.2 + r.2 q.1.1) (staticConnFamily c q)
  refine (hasDerivAt_pi.1 h1 q).unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  show _ = Real.exp (s * (r.1 q.1.2 + r.2 q.1.1)) * staticConnFamily c q
  rw [mul_add]
  exact connMatrix_curve_ez hL c r s q.2

end Rescaling

/-! ### Static hyper-connections -/

omit [Fintype T] [Fintype dOut] [DecidableEq T] [DecidableEq d] in
/-- **The rows of the dense network can be rescaled** by positive numbers if every hidden state is
read through a map that does not see its scale. -/
private theorem denseEval_rescale_rows_ez (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    {χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ} {ρ : Fin (L + 1) → ℝ}
    (hχ : ∀ k h, χ k (ρ k • h) = χ k h) (C : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) :
    denseEval Lyr χ (Matrix.of fun k j => ρ k * C k j) E D x = denseEval Lyr χ C E D x := by
  -- row `k` reads `ρ_k` times what it read before
  have hread : ∀ (o : Fin (L + 1) → Matrix T d ℝ) k,
      connRead (Matrix.of fun k j => ρ k * C k j) o k = ρ k • connRead C o k := by
    intro o k
    unfold connRead
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.of_apply, smul_smul]
  have hout : ∀ ℓ, denseOut Lyr χ (Matrix.of fun k j => ρ k * C k j) (x * E) ℓ
      = denseOut Lyr χ C (x * E) ℓ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rfl
    | succ ℓ ih => rw [denseOut_succ_dns, denseOut_succ_dns, ih, hread, hχ]
  unfold denseEval
  rw [hout, hread, hχ]

omit [Fintype T] [Fintype dOut] [DecidableEq T] [DecidableEq d] in
/-- **The rescalings of static hyper-connections with `ε = 0`:** column `j` of the connection
numbers gets the factor `e^{x_j}`, where `E` and the writes are divided by it, and row `k` the
factor `e^{y_k}`, which the normalizations do not see. -/
private theorem staticFam_rescale_ez (κ : Fin L → LayerSpec T d) {x y : Fin (L + 1) → ℝ}
    {θ : NetParams d dIn dOut (LayerWts κ × StaticConn n L)} {c : StaticConn n L}
    (hc : ∀ k j, j ≤ k → connMatrix c.1 c.2.1 c.2.2 k j
      = Real.exp (x j + y k) * connMatrix θ.2.1.2.1 θ.2.1.2.2.1 θ.2.1.2.2.2 k j) :
    staticFam κ (.rms 0) n ((Real.exp (-x 0) • θ.1,
        (fun ℓ => ((θ.2.1.1 ℓ).1, Real.exp (-x ℓ.succ) • (θ.2.1.1 ℓ).2), c), θ.2.2) :
          NetParams d dIn dOut (LayerWts κ × StaticConn n L)) = staticFam κ (.rms 0) n θ := by
  funext X
  let C := connMatrix θ.2.1.2.1 θ.2.1.2.2.1 θ.2.1.2.2.2
  have hN : ∀ (k : Fin (L + 1)) (h : Matrix T d ℝ), (HiddenNorm.rms (L := L) 0).map k
      (Real.exp (y k) • h) = (HiddenNorm.rms (L := L) 0).map k h :=
    fun k h => rmsNorm_zero_smul_ez (Real.exp_pos _) h
  -- both networks as dense networks
  refine (staticEval_eq_denseEval _ _ _ _ _ _ _ X).trans
    (Eq.trans ?_ (staticEval_eq_denseEval _ _ _ _ _ _ _ X).symm)
  refine Eq.trans ?_ (denseEval_rescale_rows_ez (lyr κ θ.2.1.1) hN C θ.1 θ.2.2 X)
  refine Eq.trans ?_ (denseEval_rescale_cols (lyr κ θ.2.1.1) (HiddenNorm.rms (L := L) 0).map
    (Matrix.of fun k j => Real.exp (y k) * C k j) (fun j => Real.exp (x j))
    (fun j => (Real.exp_pos _).ne') θ.1 θ.2.2 X)
  have hl : lyr κ (fun ℓ => ((θ.2.1.1 ℓ).1, Real.exp (-x ℓ.succ) • (θ.2.1.1 ℓ).2))
      = fun ℓ v => (Real.exp (x ℓ.succ))⁻¹ • lyr κ θ.2.1.1 ℓ v := by
    funext ℓ v
    rw [← Real.exp_neg]
    exact out_smul_write_ez (κ ℓ) _ (θ.2.1.1 ℓ) v
  show denseEval (lyr κ fun ℓ => ((θ.2.1.1 ℓ).1, Real.exp (-x ℓ.succ) • (θ.2.1.1 ℓ).2)) _ _
    (Real.exp (-x 0) • θ.1) θ.2.2 X = _
  rw [hl, Real.exp_neg]
  refine denseEval_congr _ _ (fun k j h => (hc k j h).trans ?_) _ _ _
  rw [Matrix.of_apply, Matrix.of_apply, Real.exp_add, mul_assoc]

/-- Almost everywhere in a coordinate of the parameters is almost everywhere in the parameters. -/
private theorem ae_comp_ez {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] (hB : BorelSpace V) (l : P →ₗ[ℝ] V) (hl : Function.Surjective l)
    {Q : V → Prop} (hQ : ∀ ν : Measure V, ν.IsAddHaarMeasure → ∀ᵐ v ∂ν, Q v) :
    ∀ᵐ p ∂μ, Q (l p) := by
  -- a measurable null set that contains the exceptions
  obtain ⟨t, ht, htm, ht0⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 (hQ Measure.addHaar inferInstance))
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have h1 : ∀ᵐ v ∂(Measure.addHaar : Measure V), v ∈ tᶜ := compl_mem_ae_iff.2 ht0
  refine ((ae_comp_linearMap_mem_iff l μ Measure.addHaar hl htm.compl).2 h1).mono fun p hp => ?_
  by_contra h
  exact hp (ht h)

/-- A bound for the rank of the derivative of an analytic map at almost all points holds at every
point; the instances of the space are explicit arguments. -/
private theorem rank_le_of_ae_ez {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (hB : BorelSpace E) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : E → F} (hG : AnalyticOnNhd ℝ G Set.univ) {r : ℕ}
    (h : ∀ ν : Measure E, ν.IsAddHaarMeasure →
      ∀ᵐ x ∂ν, Module.finrank ℝ (LinearMap.range (fderiv ℝ G x).toLinearMap) = r) (x₀ : E) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ G x₀).toLinearMap) ≤ r := by
  have h1 := Skips.ae_finrank_range_fderiv_ge_of_isPreconnected (Measure.addHaar : Measure E)
    isOpen_univ isPreconnected_univ (by rw [Set.compl_univ, measure_empty]) hG (Set.mem_univ x₀)
  obtain ⟨x, h2, h3⟩ := (h1.and (h Measure.addHaar inferInstance)).exists
  exact h2.trans h3.le

/-- At generic connections no number `C_kj` vanishes: for `a_ℓ = 𝟏^⊤`, `A_ℓ = 1` and `b_ℓ = 𝟏` all
of them are `n`. -/
private theorem generically_conn_ne_zero_ez (hn : 0 < n) :
    Generically fun c : StaticConn n L => ∀ q, staticConnFamily c q ≠ 0 := by
  refine Generically.all fun q => ⟨fun c => staticConnFamily c q,
    analyticOnNhd_pi_iff.1 analyticOnNhd_staticConnFamily q, ⟨(fun _ => 1, fun _ => 1, fun _ => 1),
      ?_⟩, fun _ h => h⟩
  have h1 : readRows (fun _ : Fin L => (1 : Fin n → ℝ)) q.1.1 = 1 := by
    refine Fin.lastCases ?_ (fun ℓ => ?_) q.1.1
    · rw [readRows, Fin.snoc_last]
    · rw [readRows, Fin.snoc_castSucc]
  have h2 : writeCols (fun _ : Fin L => (1 : Fin n → ℝ)) q.1.2 = 1 := by
    refine Fin.cases rfl (fun ℓ => ?_) q.1.2
    rw [writeCols, Fin.cons_succ]
  have h3 : staticConnFamily ((fun _ => 1, fun _ => 1, fun _ => 1) : StaticConn n L) q = n := by
    refine (congrFun (staticConnFamily_one (n := n) (L := L) (fun _ => 1, fun _ => 1)) q).trans ?_
    show readRows (fun _ : Fin L => (1 : Fin n → ℝ)) q.1.1
      ⬝ᵥ writeCols (fun _ : Fin L => (1 : Fin n → ℝ)) q.1.2 = n
    rw [h1, h2, one_dotProduct_one, Fintype.card_fin]
  show staticConnFamily ((fun _ => 1, fun _ => 1, fun _ => 1) : StaticConn n L) q ≠ 0
  rw [h3]
  exact Nat.cast_ne_zero.2 hn.ne'

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- The number of parameters with more numbers in the middle part. -/
private theorem finrank_net_prod_ez {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] :
    Module.finrank ℝ (NetParams d dIn dOut (A × B))
      = Module.finrank ℝ (NetParams d dIn dOut A) + Module.finrank ℝ B := by
  show Module.finrank ℝ (Matrix dIn d ℝ × (A × B) × Matrix d dOut ℝ)
    = Module.finrank ℝ (Matrix dIn d ℝ × A × Matrix d dOut ℝ) + Module.finrank ℝ B
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod]
  ring

set_option linter.unusedSectionVars false in
/-- **Static hyper-connections with `ε = 0`:** they add at most `e(n, L)` to the number for the
residual network, as without normalization, and not `e(n, L) + L`. -/
theorem ae_funDimOf_static_zero_le (κ : Fin L → LayerKind T) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 0 < n)
    (hL : 0 < L)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).atZero.spec d) × StaticConn n L))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (staticFam (fun ℓ => (κ ℓ).atZero.spec d) (.rms 0) n) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + 1
          + ∑ ℓ, ((κ ℓ).sym + (κ ℓ).latentScales))
      ≤ Module.finrank ℝ (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).atZero.spec d))
        + staticRise (L := L) .none n := by
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  let κ₀ : Fin L → LayerSpec T d := fun ℓ => (κ ℓ).atZero.spec d
  let F := staticFam (dIn := dIn) (dOut := dOut) κ₀ (.rms 0) n
  let lc : NetParams d dIn dOut (LayerWts κ₀ × StaticConn n L) →ₗ[ℝ] StaticConn n L :=
    { toFun := fun θ => θ.2.1.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hlc : Function.Surjective lc := fun c => ⟨(0, (0, c), 0), rfl⟩
  -- the derivative of `𝔭 ↦ C` has the rank `dim 𝒞_n` at almost all connections
  have hae := fun (ν : Measure (StaticConn n L)) (_ : ν.IsAddHaarMeasure) =>
    ae_rank_staticConnFamily hn hL ν
  have hmax := rank_le_of_ae_ez (borelSpace_staticConn n L) (analyticOnNhd_staticConnFamily
    (n := n) (L := L)) fun ν hν => (hae ν hν).mono fun c hc => hc.1
  filter_upwards [(generically_net_ez (dOut := dOut) hIn
    (fun ℓ => generically_finrank_stillOut_ez (κ ℓ) hd t (hκ ℓ))
      (LinearMap.fst ℝ (LayerWts κ₀) (StaticConn n L)) LinearMap.fst_surjective).ae μ,
    (generically_coord_fd (generically_conn_ne_zero_ez hn) lc hlc).ae μ,
    ae_comp_ez μ (borelSpace_staticConn n L) lc hlc hae]
    with θ hθ hC hrank
  obtain ⟨hE, hw⟩ := hθ
  have hC' : ∀ q, staticConnFamily θ.2.1.2 q ≠ 0 := hC
  have hrk : Module.finrank ℝ (LinearMap.range
    (fderiv ℝ staticConnFamily θ.2.1.2).toLinearMap) = connDim n L := hrank.1
  -- the change of basis
  obtain ⟨J₁, hJ₁⟩ := exists_cobDir_ez θ
    (N := fun Y => (fun ℓ => (κ ℓ).atZero.changeBasis (NormedSpace.exp Y) (θ.2.1.1 ℓ), θ.2.1.2))
    (R := fun q => F q = F θ)
    ((differentiableAt_pi.2 fun ℓ => differentiableAt_changeBasis_ez _ _).prodMk
      (differentiableAt_const _))
    (Prod.ext (funext fun ℓ => by
      show (κ ℓ).atZero.changeBasis (NormedSpace.exp 0) (θ.2.1.1 ℓ) = θ.2.1.1 ℓ
      rw [NormedSpace.exp_zero, changeBasis_one_ez]) rfl)
    fun Y hY => funext fun x => staticFam_changeBasis (fun ℓ => (κ ℓ).atZero) (.rms 0)
      (Skips.exp_mem_orthogonalGroup_of_transpose_eq_neg hY) θ x
  -- the layers
  let j : LayerWts κ₀ →ₗ[ℝ] NetParams d dIn dOut (LayerWts κ₀ × StaticConn n L) :=
    { toFun := fun v => (0, (v, 0), 0)
      map_add' := fun _ _ => Prod.ext (add_zero _).symm (Prod.ext (Prod.ext rfl
        (add_zero _).symm) (add_zero _).symm)
      map_smul' := fun c _ => Prod.ext (smul_zero c).symm (Prod.ext (Prod.ext rfl
        (smul_zero c).symm) (smul_zero c).symm) }
  let V : ∀ ℓ, Submodule ℝ (κ₀ ℓ).Wt := fun ℓ => stillOut_ez (κ₀ ℓ) (θ.2.1.1 ℓ)
  let j' : (∀ ℓ, V ℓ) →ₗ[ℝ] LayerWts κ₀ :=
    LinearMap.pi fun ℓ => (V ℓ).subtype ∘ₗ LinearMap.proj ℓ
  -- the connections with the same family `C`
  let K : Submodule ℝ (StaticConn n L) :=
    LinearMap.ker (fderiv ℝ staticConnFamily θ.2.1.2).toLinearMap
  let i : StaticConn n L →ₗ[ℝ] NetParams d dIn dOut (LayerWts κ₀ × StaticConn n L) :=
    { toFun := fun c => (0, (0, c), 0)
      map_add' := fun _ _ => Prod.ext (add_zero _).symm (Prod.ext (Prod.ext
        (add_zero _).symm rfl) (add_zero _).symm)
      map_smul' := fun c _ => Prod.ext (smul_zero c).symm (Prod.ext (Prod.ext
        (smul_zero c).symm rfl) (smul_zero c).symm) }
  -- the rescalings of the columns and rows of `C`
  let S : Rates_ez L →ₗ[ℝ] NetParams d dIn dOut (LayerWts κ₀ × StaticConn n L) :=
    { toFun := fun r => ((-r.1 0) • θ.1,
        (fun ℓ => (0, (-r.1 ℓ.succ) • (θ.2.1.1 ℓ).2), connDir_ez θ.2.1.2 r), 0)
      map_add' := fun r r' => by
        refine Prod.ext ?_ (Prod.ext (Prod.ext (funext fun ℓ => Prod.ext (add_zero _).symm ?_)
          (map_add _ r r')) (add_zero _).symm)
        · exact (congrArg (· • θ.1) (neg_add _ _)).trans (add_smul _ _ _)
        · exact (congrArg (· • (θ.2.1.1 ℓ).2) (neg_add _ _)).trans (add_smul _ _ _)
      map_smul' := fun a r => by
        refine Prod.ext ?_ (Prod.ext (Prod.ext (funext fun ℓ => Prod.ext (smul_zero a).symm ?_)
          (map_smul _ a r)) (smul_zero a).symm)
        · exact (congrArg (· • θ.1) (mul_neg a _).symm).trans (mul_smul _ _ _)
        · exact (congrArg (· • (θ.2.1.1 ℓ).2) (mul_neg a _).symm).trans (mul_smul _ _ _) }
  let J : (Skips.antisymmetric d × (∀ ℓ, V ℓ) × K × Rates_ez L) →ₗ[ℝ]
      NetParams d dIn dOut (LayerWts κ₀ × StaticConn n L) :=
    J₁.coprod ((j ∘ₗ j').coprod ((i ∘ₗ K.subtype).coprod S))
  have hJ : ∀ p, J p = J₁ p.1 + ((j fun ℓ => (p.2.1 ℓ : (κ₀ ℓ).Wt))
      + (i p.2.2.1 + S p.2.2.2)) := fun p => rfl
  have key := funDimOf_add_finrank_ez (F := F) (θ := θ) J (fun p hp => ?_) fun p => ?_
  · -- the count
    have h1 : ∑ ℓ, ((κ ℓ).sym + (κ ℓ).latentScales) ≤ ∑ ℓ, Module.finrank ℝ (V ℓ) :=
      Finset.sum_le_sum fun ℓ _ => hw ℓ
    have h2 := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ staticConnFamily θ.2.1.2).toLinearMap
    have h3 : connDim n L = staticRise (L := L) .none n + (2 * L + 1) := connDim_eq n L hn
    have h4 : Module.finrank ℝ K = Module.finrank ℝ
      (LinearMap.ker (fderiv ℝ staticConnFamily θ.2.1.2).toLinearMap) := rfl
    rw [finrank_net_prod_ez, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_prod, Skips.finrank_antisymmetric, Module.finrank_pi_fintype,
      Module.finrank_fin_fun] at key
    show Skips.funDimOf F θ + _ ≤ Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ₀)) + _
    omega
  · -- the embedding shows the change of basis and the rate of the column `0`
    rw [hJ] at hp
    have e1 : (J₁ p.1).1 + (0 + (0 + (-p.2.2.2.1 0) • θ.1)) = 0 := congrArg (fun q => q.1) hp
    rw [(hJ₁ p.1).2, zero_add, zero_add] at e1
    obtain ⟨hY, hx0⟩ := eq_zero_of_mul_add_smul_ez hE p.1.2 e1
    have hY' : p.1 = 0 := Subtype.ext hY
    rw [hY', map_zero, zero_add] at hp
    -- the family `C` shows the sums of the rates
    have e2 : (0 : StaticConn n L) + ((p.2.2.1 : StaticConn n L)
        + connDir_ez θ.2.1.2 p.2.2.2) = 0 := congrArg (fun q => q.2.1.2) hp
    rw [zero_add] at e2
    have e3 : ∀ q : ConnIdx L, p.2.2.2.1 q.1.2 + p.2.2.2.2 q.1.1 = 0 := fun q => by
      have h1 := congrArg (fderiv ℝ staticConnFamily θ.2.1.2) e2
      rw [map_add, map_zero, show fderiv ℝ staticConnFamily θ.2.1.2 (p.2.2.1 : StaticConn n L) = 0
        from p.2.2.1.2, zero_add] at h1
      have h2 := (fderiv_connDir_ez hL θ.2.1.2 p.2.2.2 q).symm.trans (congrFun h1 q)
      exact (mul_eq_zero.1 h2).resolve_right (hC' q)
    -- so all rates vanish
    have hy : p.2.2.2.2 = 0 := funext fun k => by
      have h1 := e3 ⟨(k, 0), Fin.zero_le k⟩
      rw [neg_eq_zero.1 hx0, zero_add] at h1
      exact h1
    have hx : p.2.2.2.1 = 0 := funext fun l => by
      have h1 := e3 ⟨(Fin.last L, l), Fin.le_last l⟩
      rw [hy] at h1
      exact (add_zero _).symm.trans h1
    have hr : p.2.2.2 = 0 := Prod.ext hx hy
    rw [hr, map_zero, add_zero] at e2 hp
    have hk : p.2.2.1 = 0 := Subtype.ext e2
    rw [hk, Submodule.coe_zero, map_zero, add_zero] at hp
    exact Prod.ext hY' (Prod.ext (funext fun ℓ => Subtype.ext
      (congrArg (fun q => q.2.1.1 ℓ) hp)) (Prod.ext hk hr))
  · -- all of them are exact
    rw [hJ]
    refine Submodule.add_mem _ (hJ₁ p.1).1 (Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_))
    · refine layers_mem_still_ez j (w := θ.2.1.1) (fun w' hw' => ?_) fun ℓ => (p.2.1 ℓ).2
      have e : θ + j (w' - θ.2.1.1) = (θ.1, (w', θ.2.1.2), θ.2.2) :=
        Prod.ext (add_zero _) (Prod.ext (Prod.ext (add_sub_cancel _ _) (add_zero _))
          (add_zero _))
      rw [e]
      funext x
      show staticEval (lyr _ w') _ θ.2.1.2.1 θ.2.1.2.2.1 θ.2.1.2.2.2 θ.1 θ.2.2 x = _
      rw [hw']
      rfl
    · -- the network depends on the connections only through `C`
      refine map_mem_still_ez i (a := θ.2.1.2)
        (R := fun c => staticConnFamily c = staticConnFamily θ.2.1.2) (fun c hc => ?_)
        (mem_still_of_fderiv_ez (analyticOnNhd_staticConnFamily.contDiff)
          (fun c => (hmax c).trans hrk.ge) p.2.2.1.2)
      have e : θ + i (c - θ.2.1.2) = (θ.1, (θ.2.1.1, c), θ.2.2) :=
        Prod.ext (add_zero _) (Prod.ext (Prod.ext (add_zero _) (add_sub_cancel _ _))
          (add_zero _))
      rw [e]
      funext x
      refine (staticFam_eq_denseFam κ₀ _ _ x).trans (Eq.trans ?_
        (staticFam_eq_denseFam κ₀ _ θ x).symm)
      show denseFam κ₀ _ ((θ.1, (θ.2.1.1, staticConnFamily c), θ.2.2) :
        NetParams d dIn dOut (LayerWts κ₀ × (ConnIdx L → ℝ))) x = _
      rw [hc]
    · -- the rescalings
      refine mem_still_ez (fun s : ℝ => (Real.exp (s * -p.2.2.2.1 0) • θ.1,
        (fun ℓ => ((θ.2.1.1 ℓ).1, Real.exp (s * -p.2.2.2.1 ℓ.succ) • (θ.2.1.1 ℓ).2),
          connCurve_ez θ.2.1.2 p.2.2.2 s), θ.2.2)) ?_ ?_ fun s => ?_
      · simp only [zero_mul, Real.exp_zero, one_smul, connCurve_zero_ez]
        rfl
      · exact (hasDerivAt_exp_smul_ez _ θ.1).prodMk (((hasDerivAt_pi.2 fun ℓ =>
          (hasDerivAt_const _ _).prodMk (hasDerivAt_exp_smul_ez _ _)).prodMk
            (hasDerivAt_connCurve_ez _ _)).prodMk (hasDerivAt_const _ _))
      · simp only [mul_neg]
        exact staticFam_rescale_ez κ₀ (x := fun l => s * p.2.2.2.1 l)
          (y := fun k => s * p.2.2.2.2 k) fun k l h => connMatrix_curve_ez hL _ _ s h

/-! ### mHC: the scale of the network -/

omit [Fintype T] [Fintype dOut] [DecidableEq T] [DecidableEq d] in
/-- **The scale of an mHC network with `ε = 0`:** the gates see `ĥ`, which does not change under
`h ↦ c h` for `c > 0`, so `E ↦ c E` and `W_write ↦ c W_write` keep the function. -/
private theorem mhcFam_scale_ez (κ : Fin L → LayerSpec T d) {c : ℝ} (hc : 0 < c)
    (θ : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) :
    mhcFam κ (.rms 0) 0 n ((c • θ.1, (fun ℓ => ((θ.2.1.1 ℓ).1, c • (θ.2.1.1 ℓ).2), θ.2.1.2),
      θ.2.2) : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d)))
        = mhcFam κ (.rms 0) 0 n θ := by
  funext x
  have hN : ∀ (ℓ : Fin (L + 1)) (h : Matrix T d ℝ), (HiddenNorm.rms (L := L) 0).map ℓ (c • h)
      = (HiddenNorm.rms (L := L) 0).map ℓ h := fun _ h => rmsNorm_zero_smul_ez hc h
  -- the connections at `c h` are those at `h`
  have hC : ∀ (g : GateIn n d) (h : Fin n → Matrix T d ℝ),
      mhcConn 0 g (fun i => c • h i) = mhcConn 0 g h := by
    intro g h
    have e : gateState 0 (fun i => c • h i) = gateState 0 h :=
      rmsNorm_zero_smul_ez hc (stackRows h)
    simp only [mhcConn, e]
  have hread : ∀ (C : Connections T n) (h : Fin n → Matrix T d ℝ),
      C.read (fun i => c • h i) = c • C.read h := by
    intro C h
    ext t k
    simp only [Connections.read, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_left_comm]
  have hstep : ∀ (C : Connections T n) (h : Fin n → Matrix T d ℝ) (o : Matrix T d ℝ),
      C.step (fun i => c • h i) (c • o) = fun i => c • C.step h o i := by
    intro C h o
    funext i
    ext t k
    simp only [Connections.step, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_left_comm, mul_add]
  let w' : LayerWts κ := fun ℓ => ((θ.2.1.1 ℓ).1, c • (θ.2.1.1 ℓ).2)
  have hh : ∀ ℓ, streamHidden (lyr κ w') (HiddenNorm.rms (L := L) 0).map
      (fun ℓ h => mhcConn ((0 : Fin L → ℝ) ℓ) (θ.2.1.2 ℓ) h) (c • (x * θ.1)) ℓ
        = fun i => c • streamHidden (lyr κ θ.2.1.1) (HiddenNorm.rms (L := L) 0).map
          (fun ℓ h => mhcConn ((0 : Fin L → ℝ) ℓ) (θ.2.1.2 ℓ) h) (x * θ.1) ℓ i := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rfl
    | succ ℓ ih =>
      rw [streamHidden_succ, streamHidden_succ, ih]
      simp only [Pi.zero_apply, hC, hread, hN]
      rw [← hstep]
      exact congrArg _ (out_smul_write_ez (κ ℓ) c (θ.2.1.1 ℓ) _)
  show (HiddenNorm.rms (L := L) 0).map _ (∑ i, streamHidden (lyr κ w') _ _ (x * (c • θ.1)) _ i)
    * θ.2.2 = (HiddenNorm.rms (L := L) 0).map _ (∑ i, streamHidden _ _ _ (x * θ.1) _ i) * θ.2.2
  rw [Matrix.mul_smul, hh, ← Finset.smul_sum, hN]

/-! ### mHC: connection parameters with the same function -/

/-- **The read weights of the layer `ℓ` are invisible for `ε = 0`:** in the first layer all streams
are equal, and with one stream there is only one. -/
private abbrev ReadFree_ez (n : ℕ) (ℓ : Fin L) : Prop := (ℓ : ℕ) = 0 ∨ n = 1

/-- **The connection parameters `g` and `g'` of the layer `ℓ` give the same function with
`ε = 0`:** as for `SameGates`, but where the read weights are invisible nothing is asked of the read
gate. -/
private def Same_ez (ℓ : Fin L) (g g' : GateIn n d) : Prop :=
  (¬ ReadFree_ez n ℓ → SameGate ((ℓ : ℕ) = 0) g.1 g'.1) ∧ SameGate ((ℓ : ℕ) = 0) g.2.1 g'.2.1
    ∧ ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L ∨ SameMixing g.2.2 g'.2.2)

omit [Fintype T] [Fintype d] [DecidableEq T] [DecidableEq d] in
/-- The parameters themselves. -/
private theorem Same_ez.refl (ℓ : Fin L) (g : GateIn n d) : Same_ez ℓ g g :=
  ⟨fun _ => ⟨rfl, fun _ _ _ => rfl, fun _ => rfl⟩, ⟨rfl, fun _ _ _ => rfl, fun _ => rfl⟩,
    Or.inr (Or.inr ⟨by rw [sub_self]; exact Submodule.zero_mem _, fun x => by
      simp only [sub_self]; exact Submodule.zero_mem _⟩)⟩

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **Gates with the same parameters up to the named changes have the same logits:** `α' ĥ φ' + β'`
is `α ĥ φ + β`; in the first layer the blocks of `ĥ` are equal, so only the sum of the blocks of
`α φ` acts. -/
private theorem sameGate_apply_ez {first : Prop}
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
private theorem sameMixing_sinkhorn_ez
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
/-- **`N(a h) = N(u)` if all streams are `u`,** since the read weights are positive numbers. -/
theorem rmsNorm_read_ez (hn : 1 ≤ n) (g : GateIn n d) {h : Fin n → Matrix T d ℝ}
    {u : Matrix T d ℝ} (hh : ∀ i, h i = u) :
    Skips.rmsNorm 0 ((mhcConn ε g h).read h) = Skips.rmsNorm 0 u := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine rmsNorm_zero_congr_ez (c := fun t => ∑ i, (mhcConn ε g h).a t i)
    (fun t => Finset.sum_pos (fun i _ => Real.sigmoid_pos _) Finset.univ_nonempty) fun t k => ?_
  show ∑ i, (mhcConn ε g h).a t i * h i t k = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [hh i]

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **The layer reads the same** for parameters with `Same_ez`. -/
private theorem Same_ez.read_eq (hg : Same_ez ℓ g g') (hn : 1 ≤ n) {h : Fin n → Matrix T d ℝ}
    (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) :
    Skips.rmsNorm 0 ((mhcConn ε g' h).read h) = Skips.rmsNorm 0 ((mhcConn ε g h).read h) := by
  by_cases hf : ReadFree_ez n ℓ
  · -- all streams are equal
    obtain ⟨u, hu⟩ : ∃ u, ∀ i, h i = u := by
      rcases hf with h0 | rfl
      · obtain ⟨u, rfl⟩ := hh h0
        exact ⟨u, fun _ => rfl⟩
      · exact ⟨h 0, fun i => by rw [Subsingleton.elim i 0]⟩
    rw [rmsNorm_read_ez hn g' hu, rmsNorm_read_ez hn g hu]
  · -- the read weights are the same
    have ha : (mhcConn ε g' h).a = (mhcConn ε g h).a := by
      funext t i
      exact congrArg Real.sigmoid (sameGate_apply_ez (hg.1 hf) (gateState ε h)
        (fun h0 => absurd (Or.inl h0) hf) t i)
    simp only [Connections.read, ha]

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- The write weights are the same. -/
private theorem Same_ez.b_eq (hg : Same_ez ℓ g g') {h : Fin n → Matrix T d ℝ}
    (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) : (mhcConn ε g' h).b = (mhcConn ε g h).b := by
  funext t i
  refine congrArg (fun s => 2 * Real.sigmoid s)
    (sameGate_apply_ez hg.2.1 (gateState ε h) (fun h0 t i j c => ?_) t i)
  obtain ⟨u, rfl⟩ := hh h0
  rfl

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **A layer that is not the last one computes the same streams.** In the first layer all streams
are equal, so `A h = h` for both mixing matrices. -/
private theorem Same_ez.step_eq (hg : Same_ez ℓ g g') (o : Matrix T d ℝ)
    {h : Fin n → Matrix T d ℝ} (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) (hℓ : (ℓ : ℕ) + 1 ≠ L) :
    (mhcConn ε g' h).step h o = (mhcConn ε g h).step h o := by
  funext i
  ext t k
  simp only [Connections.step, Matrix.of_apply, hg.b_eq hh]
  congr 1
  rcases hg.2.2 with h0 | h0 | hmix
  · -- the rows of a doubly stochastic matrix add up to one
    obtain ⟨u, rfl⟩ := hh h0
    have hrow : ∀ g : GateIn n d, ∑ j, (mhcConn ε g fun _ : Fin n => u).A t i j = 1 :=
      fun g => sum_row_of_mem_doublyStochastic (isScaling_sinkhorn _).mem i
    simp only [← Finset.sum_mul, hrow]
  · exact absurd h0 hℓ
  · have hA : (mhcConn ε g' h).A t = (mhcConn ε g h).A t :=
      sameMixing_sinkhorn_ez hmix (gateState ε h) t
    rw [hA]

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- **Every layer computes the same sum of the streams,** as the columns of both mixing matrices add
up to one. -/
private theorem Same_ez.sum_step_eq (hg : Same_ez ℓ g g') (o : Matrix T d ℝ)
    {h : Fin n → Matrix T d ℝ} (hh : (ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) :
    ∑ i, (mhcConn ε g' h).step h o i = ∑ i, (mhcConn ε g h).step h o i := by
  have hcol : ∀ (g : GateIn n d) t j, ∑ i, (mhcConn ε g h).A t i j = 1 :=
    fun g t j => sum_col_of_mem_doublyStochastic (isScaling_sinkhorn _).mem j
  -- the sum of the streams of a step does not contain the mixing matrix
  have key : ∀ (g : GateIn n d) t k,
      (∑ i, (mhcConn ε g h).step h o i) t k
        = ∑ j, h j t k + (∑ i, (mhcConn ε g h).b t i) * o t k := by
    intro g t k
    simp only [Matrix.sum_apply, Connections.step, Matrix.of_apply, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, one_mul]
  ext t k
  rw [key, key, hg.b_eq hh]

end Layer

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
/-- **The hidden states before the last layer stay** if the connections `conn` and `conn'` give the
same step in every layer but the last one; in the first layer only at equal streams. -/
private theorem streamHidden_congr_ez (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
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
    rw [streamHidden_congr_ez Lyr χ conn conn' u hstep m (by omega)] at h1
    refine h1.trans (Eq.trans (hstep _ _ (fun h0 => ?_) ?_) h2.symm)
    · obtain rfl : m = 0 := h0
      exact ⟨u, rfl⟩
    · exact (show m + 1 ≠ L by omega)

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
/-- **The sum of the streams at the end stays** if moreover the sum of the streams of the step is
the same in every layer. -/
private theorem sum_streamHidden_congr_ez (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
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
    streamHidden_congr_ez Lyr χ conn conn' u hstep L (Nat.lt_succ_self L)
  rw [h3] at h1
  rw [← Fin.succ_last, h1, h2]
  refine hsum _ _ fun h0 => ?_
  obtain rfl : L = 0 := h0
  exact ⟨u, rfl⟩

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype dOut] in
/-- **Connection parameters with `Same_ez` give the same function** if the hidden states are
normalized with `ε = 0`. -/
private theorem mhcFam_congr_ez (κ : Fin L → LayerSpec T d) (hn : 1 ≤ n)
    (θ : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) {g' : Fin L → GateIn n d}
    (hg : ∀ ℓ, Same_ez ℓ (θ.2.1.2 ℓ) (g' ℓ)) :
    mhcFam κ (.rms 0) 0 n ((θ.1, (θ.2.1.1, g'), θ.2.2) :
      NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) = mhcFam κ (.rms 0) 0 n θ := by
  funext x
  let χ := (HiddenNorm.rms (L := L) 0).map (T := T) (m := d)
  have hread : ∀ (ℓ : Fin L) (h : Fin n → Matrix T d ℝ), ((ℓ : ℕ) = 0 → ∃ u, h = fun _ => u) →
      χ ℓ.castSucc ((mhcConn ((0 : Fin L → ℝ) ℓ) (g' ℓ) h).read h)
        = χ ℓ.castSucc ((mhcConn ((0 : Fin L → ℝ) ℓ) (θ.2.1.2 ℓ) h).read h) :=
    fun ℓ h hh => (hg ℓ).read_eq hn hh
  exact congrArg (fun s => χ (Fin.last L) s * θ.2.2)
    (sum_streamHidden_congr_ez (lyr κ θ.2.1.1) χ
      (fun ℓ h => mhcConn ((0 : Fin L → ℝ) ℓ) (θ.2.1.2 ℓ) h)
      (fun ℓ h => mhcConn ((0 : Fin L → ℝ) ℓ) (g' ℓ) h) (x * θ.1)
      (fun ℓ h hh hℓ => by rw [hread ℓ h hh]; exact (hg ℓ).step_eq _ hh hℓ)
      (fun ℓ h hh => by rw [hread ℓ h hh]; exact (hg ℓ).sum_step_eq _ hh))

/-! ### mHC: the exact directions of the connection parameters -/

section Gate

variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup B]
  [NormedSpace ℝ B]

/-- **The change of the parameters `(φ, β, α)` of a gate** for the numbers `ζ = (k, b, a)`: the
scale `e^{s a} α`, the bias `β + s b` and the matrix `e^{-s a} (φ + s k)`. -/
noncomputable def gateCurve_ez (γ ζ : V × B × ℝ) (s : ℝ) : V × B × ℝ :=
  (Real.exp (s * -ζ.2.2) • (γ.1 + s • ζ.1), γ.2.1 + s • ζ.2.1, Real.exp (s * ζ.2.2) • γ.2.2)

/-- Its direction `(k - a φ, b, a α)`. -/
def gateDir_ez (γ : V × B × ℝ) : V × B × ℝ →ₗ[ℝ] V × B × ℝ where
  toFun ζ := (-ζ.2.2 • γ.1 + ζ.1, ζ.2.1, ζ.2.2 • γ.2.2)
  map_add' ζ ζ' := by
    refine Prod.ext ?_ (Prod.ext rfl (add_smul _ _ _))
    show -(ζ.2.2 + ζ'.2.2) • γ.1 + (ζ.1 + ζ'.1) = (-ζ.2.2 • γ.1 + ζ.1) + (-ζ'.2.2 • γ.1 + ζ'.1)
    rw [neg_add, add_smul]
    abel
  map_smul' c ζ := by
    refine Prod.ext ?_ (Prod.ext rfl (smul_assoc _ _ _))
    show -(c • ζ.2.2) • γ.1 + c • ζ.1 = c • (-ζ.2.2 • γ.1 + ζ.1)
    rw [smul_add, ← smul_neg, smul_assoc]

/-- At `s = 0` the parameters are the given ones. -/
theorem gateCurve_zero_ez (γ ζ : V × B × ℝ) : gateCurve_ez γ ζ 0 = γ := by
  simp only [gateCurve_ez, zero_mul, Real.exp_zero, one_smul, zero_smul, add_zero]

/-- The curve has this direction. -/
theorem hasDerivAt_gateCurve_ez (γ ζ : V × B × ℝ) :
    HasDerivAt (gateCurve_ez γ ζ) (gateDir_ez γ ζ) 0 := by
  have h1 := hasDerivAt_exp_smul_ez (-ζ.2.2) (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at h1
  refine ((h1.fun_smul (hasDerivAt_line_fd γ.1 ζ.1)).congr_deriv ?_).prodMk
    ((hasDerivAt_line_fd γ.2.1 ζ.2.1).prodMk (hasDerivAt_exp_smul_ez ζ.2.2 γ.2.2))
  rw [zero_mul, Real.exp_zero, one_smul, zero_smul, add_zero, add_comm]

/-- `α' φ' = α φ + s α k`: the change of the scale is invisible. -/
theorem smul_gateCurve_ez (γ ζ : V × B × ℝ) (s : ℝ) :
    (gateCurve_ez γ ζ s).2.2 • (gateCurve_ez γ ζ s).1 = γ.2.2 • γ.1 + (γ.2.2 * s) • ζ.1 := by
  show (Real.exp (s * ζ.2.2) • γ.2.2) • Real.exp (s * -ζ.2.2) • (γ.1 + s • ζ.1) = _
  have h : Real.exp (s * ζ.2.2) * γ.2.2 * Real.exp (s * -ζ.2.2) = γ.2.2 := by
    rw [mul_right_comm, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, one_mul]
  rw [smul_smul, smul_eq_mul, h, smul_add, smul_smul]

/-- The direction determines `(k, b, a)` if the scale does not vanish. -/
theorem eq_zero_of_gateDir_ez {γ ζ : V × B × ℝ} (hα : γ.2.2 ≠ 0)
    (h : gateDir_ez γ ζ = 0) : ζ = 0 := by
  have h1 : -ζ.2.2 • γ.1 + ζ.1 = 0 := congrArg (fun p => p.1) h
  have h2 : ζ.2.1 = 0 := congrArg (fun p => p.2.1) h
  have h3 : ζ.2.2 * γ.2.2 = 0 := congrArg (fun p => p.2.2) h
  have h4 : ζ.2.2 = 0 := (mul_eq_zero.1 h3).resolve_right hα
  rw [h4, neg_zero, zero_smul, zero_add] at h1
  exact Prod.ext h1 (Prod.ext h2 h4)

end Gate

omit [DecidableEq d] in
/-- **The redundant directions of a read or write gate give the same gate:** the blocks of `k` add
up to zero in the first layer, and `k = 0` in the others. -/
theorem sameGate_gateCurve_ez {first : Prop} [Decidable first]
    {γ ζ : Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ} (hζ : ζ ∈ gateRed_fd n d first) (s : ℝ) :
    SameGate first γ (gateCurve_ez γ ζ s) := by
  obtain ⟨h1, h2, h3⟩ := mem_gateRed_fd.1 hζ
  refine ⟨?_, fun hf a i => ?_, fun hf => ?_⟩
  · show γ.2.1 + s • ζ.2.1 = γ.2.1
    rw [h3, smul_zero, add_zero]
  · have hφ : ∀ p, (gateCurve_ez γ ζ s).2.2 * (gateCurve_ez γ ζ s).1 p i
        = γ.2.2 * γ.1 p i + γ.2.2 * s * ζ.1 p i := fun p =>
      congrFun (congrFun (smul_gateCurve_ez γ ζ s) p) i
    have h0 : ∑ r, ζ.1 (r, a) i = 0 := congrFun (congrFun (h1 hf) a) i
    simp only [hφ, Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero]
  · refine (smul_gateCurve_ez γ ζ s).trans ?_
    rw [h2 hf, smul_zero, add_zero]

omit [DecidableEq d] in
/-- **The redundant directions of the mixing matrix give the same doubly stochastic matrices.** -/
private theorem sameMixing_gateCurve_ez
    {γ ζ : Matrix (Fin n × d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ}
    (hk : ∀ x, logitRow ζ.1 x ∈ trivialLogits n) (hb : ζ.2.1 ∈ trivialLogits n) (s : ℝ) :
    SameMixing γ (gateCurve_ez γ ζ s) := by
  refine ⟨?_, fun x => ?_⟩
  · show γ.2.1 + s • ζ.2.1 - γ.2.1 ∈ trivialLogits n
    rw [add_sub_cancel_left]
    exact Submodule.smul_mem _ _ hb
  · -- the rows of `α' φ' - α φ` are those of `s α k`
    have e : (Matrix.of fun r m => (gateCurve_ez γ ζ s).2.2 * (gateCurve_ez γ ζ s).1 x (r, m)
        - γ.2.2 * γ.1 x (r, m) : Matrix (Fin n) (Fin n) ℝ) = (γ.2.2 * s) • logitRow ζ.1 x := by
      ext r m
      have h := congrFun (congrFun (smul_gateCurve_ez γ ζ s) x) (r, m)
      exact (congrArg (fun y => y - γ.2.2 * γ.1 x (r, m)) h).trans (add_sub_cancel_left _ _)
    rw [e]
    exact Submodule.smul_mem _ _ (hk x)

/-- **The redundant directions of the connection parameters** of the layer `ℓ` for `ε = 0`: those of
Theorem 5, and all directions of the read gate where the read weights are invisible. -/
private noncomputable def layerRed_ez (n : ℕ) (d : Type) (ℓ : Fin L) : Submodule ℝ (GateIn n d) :=
  (if ReadFree_ez n ℓ then ⊤ else gateRed_fd n d ((ℓ : ℕ) = 0)).prod
    ((gateRed_fd n d ((ℓ : ℕ) = 0)).prod
      ((rowsIn_fd (Fin n × d) (logitRed_fd n ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L))).prod
        ((logitRed_fd n ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L)).prod ⊤)))

omit [DecidableEq d] in
/-- **Their number:** `n (d + 1)` more than in Theorem 5 where the read weights are invisible. -/
private theorem finrank_layerRed_ez (hn : 1 ≤ n) (ℓ : Fin L) :
    Module.finrank ℝ (layerRed_ez n d ℓ) = layerRedundant n (Fintype.card d) L ℓ
      + if ReadFree_ez n ℓ then n * (Fintype.card d + 1) else 0 := by
  -- the two spaces differ only at the read gate
  let G := gateRed_fd n d ((ℓ : ℕ) = 0)
  let Q := (rowsIn_fd (Fin n × d) (logitRed_fd n ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L))).prod
    ((logitRed_fd n ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L)).prod (⊤ : Submodule ℝ ℝ))
  have h2 : Module.finrank ℝ (layerRed_ez n d ℓ) = Module.finrank ℝ
      (if ReadFree_ez n ℓ then ⊤ else G : Submodule ℝ _) + Module.finrank ℝ (G.prod Q) :=
    finrank_submodule_prod_fd _ _
  have h3 : Module.finrank ℝ (layerRed_fd n d ℓ) = Module.finrank ℝ G
      + Module.finrank ℝ (G.prod Q) := finrank_submodule_prod_fd _ _
  rw [← finrank_layerRed_fd hn ℓ, h2, h3, finrank_ite_fd]
  have h1 : Module.finrank ℝ (⊤ : Submodule ℝ (Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ))
      = n * Fintype.card d * n + (n + 1) := by
    rw [finrank_top, Module.finrank_prod, Module.finrank_prod, Module.finrank_matrix,
      Module.finrank_self, Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin, mul_one]
  by_cases hf : ReadFree_ez n ℓ
  · have h5 : Module.finrank ℝ G = _ := finrank_gateRed_fd hn _
    rw [ite_eq_left hf, ite_eq_left hf, h1, h5]
    rcases hf with h0 | rfl
    · rw [ite_eq_left h0]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    · have h4 : (if (ℓ : ℕ) = 0 then 1 * (1 - 1) * Fintype.card d else 0) = 0 := by
        split_ifs
        · rw [Nat.sub_self, Nat.mul_zero, Nat.zero_mul]
        · rfl
      rw [h4]
      ring
  · rw [ite_eq_right hf, ite_eq_right hf, add_zero]

/-- The direction of the connection parameters of a layer. -/
noncomputable def gatesDir_ez (g : GateIn n d) : GateIn n d →ₗ[ℝ] GateIn n d :=
  (gateDir_ez g.1).prodMap ((gateDir_ez g.2.1).prodMap (gateDir_ez g.2.2))

omit [DecidableEq d] in
/-- **These directions are exact.** -/
private theorem gatesDir_mem_ez {ℓ : Fin L} (g : GateIn n d) {ζ : GateIn n d}
    (hζ : ζ ∈ layerRed_ez n d ℓ) : gatesDir_ez g ζ ∈ still_ez (Same_ez ℓ g) g := by
  obtain ⟨k1, k2, k3, k4, -⟩ := hζ
  refine mem_still_ez (fun s => (gateCurve_ez g.1 ζ.1 s, gateCurve_ez g.2.1 ζ.2.1 s,
    gateCurve_ez g.2.2 ζ.2.2 s)) ?_ ?_ fun s => ⟨fun hf => ?_, sameGate_gateCurve_ez k2 s, ?_⟩
  · exact Prod.ext (gateCurve_zero_ez _ _) (Prod.ext (gateCurve_zero_ez _ _)
      (gateCurve_zero_ez _ _))
  · exact (hasDerivAt_gateCurve_ez _ _).prodMk ((hasDerivAt_gateCurve_ez _ _).prodMk
      (hasDerivAt_gateCurve_ez _ _))
  · rw [ite_eq_right hf] at k1
    exact sameGate_gateCurve_ez k1 s
  · by_cases h : (ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L
    · exact h.imp_right Or.inl
    · exact Or.inr (Or.inr (sameMixing_gateCurve_ez
        (fun x => mem_logitRed_fd.1 (k3 x) h) (mem_logitRed_fd.1 k4 h) s))

open scoped Kronecker in
/-- The change of basis of the connection parameters with `exp Y` is differentiable at `Y = 0`. -/
theorem differentiableAt_gates_ez (g : GateIn n d) :
    DifferentiableAt ℝ (fun Y : Matrix d d ℝ => g.changeBasis (NormedSpace.exp Y)) 0 := by
  -- `(I ⊗ G^⊤) φ` is linear in `G`
  have h : ∀ {c : Type} [Fintype c] (φ : Matrix (Fin n × d) c ℝ), DifferentiableAt ℝ
      (fun Y : Matrix d d ℝ => ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (NormedSpace.exp Y)ᵀ) * φ) 0 := by
    intro c _ φ
    let l : Matrix d d ℝ →ₗ[ℝ] Matrix (Fin n × d) c ℝ :=
      { toFun := fun G => ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Gᵀ) * φ
        map_add' := fun G G' => by
          rw [Matrix.transpose_add, Matrix.kronecker_add, Matrix.add_mul]
        map_smul' := fun c G => by
          rw [Matrix.transpose_smul, Matrix.kronecker_smul, Matrix.smul_mul, RingHom.id_apply] }
    exact ((LinearMap.toContinuousLinearMap l).hasFDerivAt.comp (0 : Matrix d d ℝ)
      Skips.hasStrictFDerivAt_matrix_exp_zero.hasFDerivAt).differentiableAt
  exact ((h _).prodMk (differentiableAt_const _)).prodMk (((h _).prodMk
    (differentiableAt_const _)).prodMk ((h _).prodMk (differentiableAt_const _)))

/-- The change of basis with the identity matrix leaves the connection parameters. -/
theorem gates_changeBasis_one_ez (g : GateIn n d) : g.changeBasis 1 = g := by
  simp only [GateIn.changeBasis, Matrix.transpose_one, Matrix.one_kronecker_one, Matrix.one_mul]

omit [DecidableEq T] in
/-- **mHC with `ε = 0`:** `n (d + 1)` more redundant connection parameters, `φ^pre` and `β^pre`, in
every layer in which the read weights are invisible. -/
private theorem ae_funDimOf_mhc_ez (κ : Fin L → LayerKind T) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n)
    (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).atZero.spec d) × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcFam (fun ℓ => (κ ℓ).atZero.spec d) (.rms 0) 0 n) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + 1
          + ∑ ℓ, ((κ ℓ).sym + (κ ℓ).latentScales)
          + (mhcRedundant n (Fintype.card d) L
            + ∑ ℓ : Fin L, if ReadFree_ez n ℓ then n * (Fintype.card d + 1) else 0))
      ≤ Module.finrank ℝ (NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).atZero.spec d) × (Fin L → GateIn n d))) := by
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  let κ₀ : Fin L → LayerSpec T d := fun ℓ => (κ ℓ).atZero.spec d
  let F := mhcFam (dIn := dIn) (dOut := dOut) κ₀ (.rms 0) 0 n
  -- the connection parameters of the layer `ℓ`
  let lg : ∀ _ : Fin L, NetParams d dIn dOut (LayerWts κ₀ × (Fin L → GateIn n d)) →ₗ[ℝ]
      GateIn n d := fun ℓ =>
    { toFun := fun θ => θ.2.1.2 ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hlg : ∀ ℓ, Function.Surjective (lg ℓ) := fun ℓ g => ⟨(0, (0, fun _ => g), 0), rfl⟩
  filter_upwards [(generically_net_ez (dOut := dOut) hIn
    (fun ℓ => generically_finrank_stillOut_ez (κ ℓ) hd t (hκ ℓ))
      (LinearMap.fst ℝ (LayerWts κ₀) (Fin L → GateIn n d)) LinearMap.fst_surjective).ae μ,
    (Generically.all fun ℓ => generically_coord_fd (generically_scales_fd (n := n) (d := d))
      (lg ℓ) (hlg ℓ)).ae μ] with θ hθ hα
  obtain ⟨hE, hw⟩ := hθ
  -- the change of basis
  obtain ⟨J₁, hJ₁⟩ := exists_cobDir_ez θ
    (N := fun Y => (fun ℓ => (κ ℓ).atZero.changeBasis (NormedSpace.exp Y) (θ.2.1.1 ℓ),
      fun ℓ => (θ.2.1.2 ℓ).changeBasis (NormedSpace.exp Y)))
    (R := fun q => F q = F θ)
    ((differentiableAt_pi.2 fun ℓ => differentiableAt_changeBasis_ez _ _).prodMk
      (differentiableAt_pi.2 fun ℓ => differentiableAt_gates_ez _))
    (Prod.ext (funext fun ℓ => by
      show (κ ℓ).atZero.changeBasis (NormedSpace.exp 0) (θ.2.1.1 ℓ) = θ.2.1.1 ℓ
      rw [NormedSpace.exp_zero, changeBasis_one_ez]) (funext fun ℓ => by
      show (θ.2.1.2 ℓ).changeBasis (NormedSpace.exp 0) = θ.2.1.2 ℓ
      rw [NormedSpace.exp_zero, gates_changeBasis_one_ez]))
    fun Y hY => funext fun x => mhcFam_changeBasis (fun ℓ => (κ ℓ).atZero) (.rms 0) 0
      (Skips.exp_mem_orthogonalGroup_of_transpose_eq_neg hY) θ x
  -- the scale of the network
  let S : NetParams d dIn dOut (LayerWts κ₀ × (Fin L → GateIn n d)) :=
    (θ.1, (fun ℓ => (0, (θ.2.1.1 ℓ).2), 0), 0)
  -- the layers
  let j : LayerWts κ₀ →ₗ[ℝ] NetParams d dIn dOut (LayerWts κ₀ × (Fin L → GateIn n d)) :=
    { toFun := fun v => (0, (v, 0), 0)
      map_add' := fun _ _ => Prod.ext (add_zero _).symm (Prod.ext (Prod.ext rfl
        (add_zero _).symm) (add_zero _).symm)
      map_smul' := fun c _ => Prod.ext (smul_zero c).symm (Prod.ext (Prod.ext rfl
        (smul_zero c).symm) (smul_zero c).symm) }
  let V : ∀ ℓ, Submodule ℝ (κ₀ ℓ).Wt := fun ℓ => stillOut_ez (κ₀ ℓ) (θ.2.1.1 ℓ)
  let j' : (∀ ℓ, V ℓ) →ₗ[ℝ] LayerWts κ₀ :=
    LinearMap.pi fun ℓ => (V ℓ).subtype ∘ₗ LinearMap.proj ℓ
  -- the connection parameters
  let i : (Fin L → GateIn n d) →ₗ[ℝ] NetParams d dIn dOut (LayerWts κ₀ × (Fin L → GateIn n d)) :=
    { toFun := fun g => (0, (0, g), 0)
      map_add' := fun _ _ => Prod.ext (add_zero _).symm (Prod.ext (Prod.ext
        (add_zero _).symm rfl) (add_zero _).symm)
      map_smul' := fun c _ => Prod.ext (smul_zero c).symm (Prod.ext (Prod.ext
        (smul_zero c).symm rfl) (smul_zero c).symm) }
  let i' : (∀ ℓ : Fin L, layerRed_ez n d ℓ) →ₗ[ℝ] (Fin L → GateIn n d) :=
    LinearMap.pi fun ℓ => gatesDir_ez (θ.2.1.2 ℓ) ∘ₗ (layerRed_ez n d ℓ).subtype
      ∘ₗ LinearMap.proj ℓ
  let J : (Skips.antisymmetric d × ℝ × (∀ ℓ, V ℓ) × ∀ ℓ : Fin L, layerRed_ez n d ℓ) →ₗ[ℝ]
      NetParams d dIn dOut (LayerWts κ₀ × (Fin L → GateIn n d)) :=
    J₁.coprod ((LinearMap.toSpanSingleton ℝ _ S).coprod ((j ∘ₗ j').coprod (i ∘ₗ i')))
  have hJ : ∀ p, J p = J₁ p.1 + (p.2.1 • S + ((j fun ℓ => (p.2.2.1 ℓ : (κ₀ ℓ).Wt))
      + i fun ℓ => gatesDir_ez (θ.2.1.2 ℓ) (p.2.2.2 ℓ : GateIn n d))) := fun p => rfl
  have key := funDimOf_add_finrank_ez (F := F) (θ := θ) J (fun p hp => ?_) fun p => ?_
  · -- the count
    have h1 : ∑ ℓ, ((κ ℓ).sym + (κ ℓ).latentScales) ≤ ∑ ℓ, Module.finrank ℝ (V ℓ) :=
      Finset.sum_le_sum fun ℓ _ => hw ℓ
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Skips.finrank_antisymmetric, Module.finrank_self, Module.finrank_pi_fintype,
      Module.finrank_pi_fintype] at key
    simp only [finrank_layerRed_ez hn] at key
    rw [Finset.sum_add_distrib, sum_layerRedundant n _ hL] at key
    show Skips.funDimOf F θ + _
      ≤ Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ₀ × (Fin L → GateIn n d)))
    omega
  · -- the embedding shows the change of basis and the scale; then the layers and the connection
    -- parameters are left
    rw [hJ] at hp
    have e1 : (J₁ p.1).1 + (p.2.1 • θ.1 + (0 + 0)) = 0 := congrArg (fun q => q.1) hp
    rw [(hJ₁ p.1).2, add_zero, add_zero] at e1
    obtain ⟨hY, hs⟩ := eq_zero_of_mul_add_smul_ez hE p.1.2 e1
    have hY' : p.1 = 0 := Subtype.ext hY
    rw [hY', hs, map_zero, zero_smul, zero_add, zero_add] at hp
    have e2 : ∀ ℓ, (p.2.2.1 ℓ : (κ₀ ℓ).Wt) = 0 := fun ℓ =>
      (add_zero _).symm.trans (congrArg (fun q => q.2.1.1 ℓ) hp)
    have e3 : ∀ ℓ, gatesDir_ez (θ.2.1.2 ℓ) (p.2.2.2 ℓ : GateIn n d) = 0 := fun ℓ =>
      (zero_add _).symm.trans (congrArg (fun q => q.2.1.2 ℓ) hp)
    refine Prod.ext hY' (Prod.ext hs (Prod.ext (funext fun ℓ => Subtype.ext (e2 ℓ))
      (funext fun ℓ => Subtype.ext ?_)))
    obtain ⟨a1, a2, a3⟩ := hα ℓ
    exact Prod.ext (eq_zero_of_gateDir_ez a1 (congrArg (fun g => g.1) (e3 ℓ)))
      (Prod.ext (eq_zero_of_gateDir_ez a2 (congrArg (fun g => g.2.1) (e3 ℓ)))
        (eq_zero_of_gateDir_ez a3 (congrArg (fun g => g.2.2) (e3 ℓ))))
  · -- all of them are exact
    rw [hJ]
    refine Submodule.add_mem _ (hJ₁ p.1).1 (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.add_mem _ ?_ ?_))
    · refine mem_still_ez (fun s : ℝ => (Real.exp (s * 1) • θ.1,
        (fun ℓ => ((θ.2.1.1 ℓ).1, Real.exp (s * 1) • (θ.2.1.1 ℓ).2), θ.2.1.2), θ.2.2)) ?_ ?_
        fun s => ?_
      · simp only [zero_mul, Real.exp_zero, one_smul]
        rfl
      · exact ((hasDerivAt_exp_smul_ez 1 θ.1).congr_deriv (one_smul ℝ _)).prodMk
          (((hasDerivAt_pi.2 fun ℓ => (hasDerivAt_const _ _).prodMk
            ((hasDerivAt_exp_smul_ez 1 (θ.2.1.1 ℓ).2).congr_deriv (one_smul ℝ _))).prodMk
              (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _))
      · exact mhcFam_scale_ez _ (Real.exp_pos _) θ
    · refine layers_mem_still_ez j (w := θ.2.1.1) (fun w' hw' => ?_) fun ℓ => (p.2.2.1 ℓ).2
      have e : θ + j (w' - θ.2.1.1) = (θ.1, (w', θ.2.1.2), θ.2.2) :=
        Prod.ext (add_zero _) (Prod.ext (Prod.ext (add_sub_cancel _ _) (add_zero _))
          (add_zero _))
      rw [e]
      funext x
      show streamEval (lyr _ w') _ (fun ℓ h => mhcConn ((0 : Fin L → ℝ) ℓ) (θ.2.1.2 ℓ) h) θ.1
        θ.2.2 x = _
      rw [hw']
      rfl
    · refine family_mem_still_ez i (a := θ.2.1.2) (R := fun ℓ => Same_ez ℓ (θ.2.1.2 ℓ))
        (fun ℓ => Same_ez.refl _ _) (fun g' hg' => ?_)
        fun ℓ => gatesDir_mem_ez _ (p.2.2.2 ℓ).2
      have e : θ + i (g' - θ.2.1.2) = (θ.1, (θ.2.1.1, g'), θ.2.2) :=
        Prod.ext (add_zero _) (Prod.ext (Prod.ext (add_zero _) (add_sub_cancel _ _))
          (add_zero _))
      rw [e]
      exact mhcFam_congr_ez κ₀ hn θ hg'

set_option linter.unusedSectionVars false in
/-- **mHC with `ε = 0`:** `n (d + 1)` more redundant connection parameters, `φ^pre` and `β^pre` of
the first layer. -/
theorem ae_funDimOf_mhc_zero_le (κ : Fin L → LayerKind T) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hn : 1 ≤ n)
    (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).atZero.spec d) × (Fin L → GateIn n d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcFam (fun ℓ => (κ ℓ).atZero.spec d) (.rms 0) 0 n) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + 1
          + ∑ ℓ, ((κ ℓ).sym + (κ ℓ).latentScales)
          + (mhcRedundant n (Fintype.card d) L + n * (Fintype.card d + 1)))
      ≤ Module.finrank ℝ (NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).atZero.spec d) × (Fin L → GateIn n d))) := by
  -- the read weights of the first layer are invisible
  have h1 : n * (Fintype.card d + 1)
      ≤ ∑ ℓ : Fin L, if ReadFree_ez n ℓ then n * (Fintype.card d + 1) else 0 := by
    refine le_trans (ite_eq_left (show ReadFree_ez n (⟨0, hL⟩ : Fin L) from Or.inl rfl)).ge
      (Finset.single_le_sum (f := fun ℓ : Fin L =>
        if ReadFree_ez n ℓ then n * (Fintype.card d + 1) else 0) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _))
  filter_upwards [ae_funDimOf_mhc_ez κ hd hIn t hκ hn hL μ] with θ hθ
  omega


set_option linter.unusedSectionVars false in
/-- **mHC with one stream and `ε = 0`:** `d + 1` more redundant connection parameters in every
layer. -/
theorem ae_funDimOf_mhc_one_stream_zero_le (κ : Fin L → LayerKind T) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t) (hL : 1 ≤ L)
    (μ : Measure (NetParams d dIn dOut
      ((LayerWts fun ℓ => (κ ℓ).atZero.spec d) × (Fin L → GateIn 1 d)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcFam (fun ℓ => (κ ℓ).atZero.spec d) (.rms 0) 0 1) θ
        + (Fintype.card d * (Fintype.card d - 1) / 2 + 1
          + ∑ ℓ, ((κ ℓ).sym + (κ ℓ).latentScales)
          + (mhcRedundant 1 (Fintype.card d) L + L * (Fintype.card d + 1)))
      ≤ Module.finrank ℝ (NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).atZero.spec d) × (Fin L → GateIn 1 d))) := by
  -- the read weights of every layer are invisible
  have h1 : ∑ ℓ : Fin L, (if ReadFree_ez 1 ℓ then 1 * (Fintype.card d + 1) else 0)
      = L * (Fintype.card d + 1) := by
    rw [Finset.sum_congr rfl fun ℓ _ => ite_eq_left (show ReadFree_ez 1 ℓ from Or.inr rfl),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul]
  filter_upwards [ae_funDimOf_mhc_ez κ hd hIn t hκ le_rfl hL μ] with θ hθ
  rwa [h1] at hθ

end HyperLatent
