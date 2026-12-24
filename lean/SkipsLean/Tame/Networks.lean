import SkipsLean.Tame.Closure
import SkipsLean.Lossless.Entries
import SkipsLean.Network.TransformerPos
import SkipsLean.Dimension.Functional
import SkipsLean.Activations.Analytic
import SkipsLean.Basic.RMSNorm
import SkipsLean.OneBlock.UnitsSwiGLU

/-!
# The outputs of the networks are Pfaffian functions of the weights

Paper (skips paper): Lemma A.21 (the outputs of the networks are definable) and the use of Lemma
A.23 in the proof of Lemma A.26 (ii). Here the outputs on a batch are Pfaffian functions of the
weights (`Tame/PfaffianChain.lean`), so the set of the outputs on a batch has the property that the
paper takes from o-minimal geometry (`closureNullOfNull_range_evalBatch`).

A map between matrices preserves Pfaffian functions if its entries are Pfaffian functions of the
variables `x` whenever the entries of its argument are. The fixed maps of `tanh`, GELU, SwiGLU,
GeGLU and attention blocks do, also with a position kernel and a bias on the scores, and so does
RMSNorm with `ε > 0`.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T : Type*}

/-- A map between matrices whose entries are Pfaffian functions of `x` whenever the entries of its
argument are Pfaffian functions of `x`. -/
def PreservesPfaffian {r w : Type*} (f : Matrix T r ℝ → Matrix T w ℝ) : Prop :=
  ∀ (n : ℕ) (M : (Fin n → ℝ) → Matrix T r ℝ), (∀ t i, IsPfaffian fun x => M x t i) →
    ∀ t j, IsPfaffian fun x => f (M x) t j

/-! ### Functions of one variable -/

/-- A function `σ : ℝ → ℝ` that is Pfaffian as a function of one variable. -/
def IsPfaffianOne (σ : ℝ → ℝ) : Prop := IsPfaffian fun x : Unit → ℝ => σ (x ())

theorem IsPfaffianOne.comp {σ : ℝ → ℝ} (hσ : IsPfaffianOne σ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : (ι → ℝ) → ℝ} (hg : IsPfaffian g) : IsPfaffian fun x => σ (g x) :=
  IsPfaffian.comp_one hσ hg

/-- `tanh z = 1 - 2 / (1 + e^{2z})`. -/
theorem isPfaffianOne_tanh : IsPfaffianOne Real.tanh := by
  have h1 : IsPfaffian fun x : Unit → ℝ => 1 + Real.exp (2 * x ()) :=
    (IsPfaffian.const 1).add (((IsPfaffian.const 2).mul (IsPfaffian.coord ())).exp)
  have h2 := (IsPfaffian.const 1).add ((IsPfaffian.const (-2)).mul (h1.inv fun x => by positivity))
  refine (congrArg IsPfaffian (funext fun x => ?_)).mp h2
  -- both sides are `(e^z - e^{-z}) / (e^z + e^{-z})`
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, two_mul, Real.exp_add, Real.exp_neg]
  have h3 := Real.exp_pos (x ())
  field_simp
  ring

/-- `silu z = z / (1 + e^{-z})`. -/
theorem isPfaffianOne_silu : IsPfaffianOne silu := by
  have h1 : IsPfaffian fun x : Unit → ℝ => 1 + Real.exp (-1 * x ()) :=
    (IsPfaffian.const 1).add (((IsPfaffian.const (-1)).mul (IsPfaffian.coord ())).exp)
  have h2 := (IsPfaffian.coord ()).mul (h1.inv fun x => by positivity)
  refine (congrArg IsPfaffian (funext fun x => ?_)).mp h2
  rw [silu, div_eq_mul_inv, neg_one_mul]

/-- The normal distribution function: its derivative is the density `φ`, and `φ' = -z φ`. -/
theorem isPfaffianOne_gaussCdf : IsPfaffianOne gaussCdf := by
  classical
  have hev : ∀ x : Unit → ℝ, HasFDerivAt (fun x : Unit → ℝ => x ())
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()) x := fun x =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()).hasFDerivAt
  -- the partial derivative of `x ↦ g (x ())` is `g'`
  have hpd : ∀ (g : ℝ → ℝ) (g' : ℝ) (x : Unit → ℝ) (i : Unit), HasDerivAt g g' (x ()) →
      fderiv ℝ (fun x : Unit → ℝ => g (x ())) x (Pi.single i 1) = g' := fun g g' x i hg => by
    have h : HasFDerivAt (fun x : Unit → ℝ => g (x ())) _ x := hg.hasFDerivAt.comp x (hev x)
    rw [h.fderiv]
    simp
  have han : ∀ g : ℝ → ℝ, AnalyticOnNhd ℝ g Set.univ →
      AnalyticOnNhd ℝ (fun x : Unit → ℝ => g (x ())) Set.univ := fun g hg =>
    hg.comp (ContinuousLinearMap.analyticOnNhd
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()) Set.univ)
      (Set.mapsTo_univ _ _)
  let c : PfaffianChain Unit 2 :=
    { y := ![fun x => gaussPdf (x ()), fun x => gaussCdf (x ())]
      D := ![fun _ => -(MvPolynomial.X (Sum.inl ()) * MvPolynomial.X (Sum.inr 0)),
        fun _ => MvPolynomial.X (Sum.inr 0)]
      triangular := by
        intro k i
        have h0 : ∀ k : Fin 2, (Sum.inr 0 : Unit ⊕ Fin 2) ∈
            {s : Unit ⊕ Fin 2 | ∀ j, s = Sum.inr j → j ≤ k} := by
          rintro k j hj
          rw [← Sum.inr.inj hj]
          exact Fin.zero_le _
        fin_cases k
        · exact neg_mem (mul_mem (MvPolynomial.X_mem_supported.2 fun j hj => by cases hj)
            (MvPolynomial.X_mem_supported.2 (h0 0)))
        · exact MvPolynomial.X_mem_supported.2 (h0 1)
      analytic := by
        intro k
        fin_cases k
        · exact han _ analyticOnNhd_gaussPdf
        · exact han _ analyticOnNhd_gaussCdf
      deriv_eq := by
        intro k x i
        fin_cases k
        · simpa using hpd gaussPdf _ x i (hasDerivAt_gaussPdf (x ()))
        · simpa using hpd gaussCdf _ x i (hasDerivAt_gaussCdf (x ())) }
  exact ⟨2, c, MvPolynomial.X (Sum.inr 1), funext fun x => by simp [PfaffianChain.fn, c]⟩

/-- `gelu z = z Φ(z)`. -/
theorem isPfaffianOne_gelu : IsPfaffianOne gelu :=
  (IsPfaffian.coord ()).mul isPfaffianOne_gaussCdf

/-! ### The fixed maps of the blocks -/

variable {d : Type*} {L : ℕ} {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ}

theorem preservesPfaffian_id : PreservesPfaffian (id : Matrix T d ℝ → Matrix T d ℝ) :=
  fun _ _ hM => hM

/-- An MLP block applies `σ` to every entry. -/
theorem preservesPfaffian_f_mlp (hσ : IsPfaffianOne σ) {hid : Fin L → Type}
    [∀ ℓ, Fintype (hid ℓ)] (ℓ : Fin L) :
    PreservesPfaffian ((Arch.mlp (T := T) (d := d) σ χ hid).f ℓ) :=
  fun _ _ hM t i => hσ.comp (hM t i)

/-- A gated block multiplies `σ` of the gate by the value. -/
theorem preservesPfaffian_f_gated (hσ : IsPfaffianOne σ) {hid : Fin L → Type}
    [∀ ℓ, Fintype (hid ℓ)] (ℓ : Fin L) :
    PreservesPfaffian ((Arch.gated (T := T) (d := d) σ χ hid).f ℓ) :=
  fun _ _ hM t i => (hσ.comp (hM t (Sum.inl i))).mul (hM t (Sum.inr i))

/-- Two kinds of block side by side. -/
theorem preservesPfaffian_f_sum {A B : Arch T d L} {ℓ : Fin L} (hA : PreservesPfaffian (A.f ℓ))
    (hB : PreservesPfaffian (B.f ℓ)) : PreservesPfaffian ((A.sum B).f ℓ) := by
  intro n M hM t p
  rcases p with p | p
  · exact hA n (fun x => (M x).submatrix id Sum.inl) (fun t i => hM t (Sum.inl i)) t p
  · exact hB n (fun x => (M x).submatrix id Sum.inr) (fun t i => hM t (Sum.inr i)) t p

/-- RMSNorm with `ε > 0`: the entry `(t, i)` is `(√(‖h_t‖² / d + ε))⁻¹ h_{ti}`. -/
theorem preservesPfaffian_rmsNorm [Fintype d] {ε : ℝ} (hε : 0 < ε) :
    PreservesPfaffian (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) := by
  intro n M hM t i
  have h1 : IsPfaffian fun x => (∑ j, M x t j * M x t j) * (Fintype.card d : ℝ)⁻¹ + ε :=
    ((IsPfaffian.sum Finset.univ fun j _ => (hM t j).mul (hM t j)).mul (IsPfaffian.const _)).add
      (IsPfaffian.const ε)
  have h2 := (h1.inv_sqrt fun x => add_pos_of_nonneg_of_pos
    (mul_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg _) (by positivity)) hε).mul (hM t i)
  refine (congrArg IsPfaffian (funext fun x => ?_)).mp h2
  show _ = (Real.sqrt ((M x t ⬝ᵥ M x t) / (Fintype.card d : ℝ) + ε))⁻¹ * M x t i
  rw [div_eq_mul_inv]
  rfl

/-- The attention weights are Pfaffian functions if the scores are. -/
theorem isPfaffian_attnWeights [Fintype T] (sees : T → T → Prop) [DecidableRel sees] {n : ℕ}
    {Z : (Fin n → ℝ) → Matrix T T ℝ} (hZ : ∀ t s, IsPfaffian fun x => Z x t s) (t s : T) :
    IsPfaffian fun x => attnWeights sees (Z x) t s := by
  by_cases hts : sees t s
  · -- the sum of the exponentials contains the term of `s`, so it is positive
    have h1 : IsPfaffian fun x => ∑ s', if sees t s' then Real.exp (Z x t s') else 0 := by
      refine IsPfaffian.sum Finset.univ fun s' _ => ?_
      by_cases h : sees t s'
      · simpa only [h, ite_true] using (hZ t s').exp
      · simpa only [h, ite_false] using IsPfaffian.const (0 : ℝ)
    have h2 : ∀ x, (∑ s', if sees t s' then Real.exp (Z x t s') else 0) ≠ 0 := fun x => by
      refine (Finset.sum_pos' (fun s' _ => ?_) ⟨s, Finset.mem_univ s, ?_⟩).ne'
      · split_ifs
        · exact (Real.exp_pos _).le
        · exact le_rfl
      · rw [ite_eq_left hts]
        exact Real.exp_pos _
    refine (congrArg IsPfaffian (funext fun x => ?_)).mp ((hZ t s).exp.mul (h1.inv h2))
    rw [attnWeights, Matrix.of_apply, ite_eq_left hts, div_eq_mul_inv]
  · refine (congrArg IsPfaffian (funext fun x => ?_)).mp (IsPfaffian.const (0 : ℝ))
    rw [attnWeights, Matrix.of_apply, ite_eq_right hts]

/-- An attention block, with any mask. -/
theorem preservesPfaffian_f_attention [Fintype T] (sees : T → T → Prop) [DecidableRel sees]
    {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] (ℓ : Fin L) :
    PreservesPfaffian ((Arch.attention (d := d) sees χ H dh).f ℓ) := by
  intro n M hM t p
  refine IsPfaffian.sum Finset.univ fun s _ => ?_
  refine (isPfaffian_attnWeights sees (fun t' s' => ?_) t s).mul (hM s _)
  exact (IsPfaffian.const _).mul (IsPfaffian.sum Finset.univ fun k _ => (hM t' _).mul (hM s' _))

/-- An attention block with a position kernel (rotary embeddings) and a bias on the scores. -/
theorem preservesPfaffian_f_attentionPos [Fintype T] (sees : T → T → Prop) [DecidableRel sees]
    {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
    (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ) (ℓ : Fin L) :
    PreservesPfaffian ((Arch.attentionPos (d := d) sees χ H dh K b).f ℓ) := by
  intro n M hM t p
  refine IsPfaffian.sum Finset.univ fun s _ => ?_
  refine (isPfaffian_attnWeights sees (fun t' s' => ?_) t s).mul (hM s _)
  exact ((IsPfaffian.const _).mul (IsPfaffian.sum Finset.univ fun k _ =>
    IsPfaffian.sum Finset.univ fun k' _ => ((hM t' _).mul (IsPfaffian.const _)).mul
      (hM s' _))).add (IsPfaffian.const _)

/-! ### The networks -/

variable {dIn dOut : Type*} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

omit [Fintype T] [Fintype dOut] in
/-- **The outputs of a network are Pfaffian functions of its weights,** if the fixed maps of the
blocks and the normalization preserve Pfaffian functions. The weights are linear functions of the
variables `v`. -/
theorem isPfaffian_eval (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, PreservesPfaffian (A.f ℓ)) (hχ : PreservesPfaffian A.χ) {n : ℕ}
    (θ : (Fin n → ℝ) →ₗ[ℝ] Params A dIn dOut) (x : Matrix T dIn ℝ) (t : T) (j : dOut) :
    IsPfaffian fun v => eval A S (θ v) x t j := by
  classical
  -- a linear function of the variables
  have hlin : ∀ l : (Fin n → ℝ) →ₗ[ℝ] ℝ, IsPfaffian fun v => l v := fun l => by
    refine (congrArg IsPfaffian (funext fun v => ?_)).mp (IsPfaffian.sum Finset.univ
      fun i _ => (IsPfaffian.coord i).mul (IsPfaffian.const (l (Pi.single i 1))))
    have hv : v = ∑ k, v k • (Pi.single k (1 : ℝ) : Fin n → ℝ) := by
      funext m
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  -- the entries of the weights
  have hent : ∀ e : Params.Entry A dIn dOut, IsPfaffian fun v => (θ v).entry e := fun e =>
    hlin ((LinearMap.proj e ∘ₗ Params.entryEquiv.toLinearMap) ∘ₗ θ)
  -- the hidden states, one after the other
  have hhid : ∀ (ℓ : Fin (L + 1)) (t : T) (i : d),
      IsPfaffian fun v => hidden A S (θ v) x ℓ t i := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      intro t i
      simp only [hidden_zero, Matrix.mul_apply]
      exact IsPfaffian.sum Finset.univ fun k _ =>
        (IsPfaffian.const _).mul (hent (.inl (k, i)))
    | succ ℓ ih =>
      intro t i
      simp only [hidden_succ, Matrix.add_apply, Matrix.mul_apply (M := hidden A S _ x _),
        Matrix.mul_apply (M := A.f ℓ _)]
      refine (IsPfaffian.sum Finset.univ fun k _ => (ih t k).mul (IsPfaffian.const _)).add
        (IsPfaffian.sum Finset.univ fun k _ => ?_)
      refine (hf ℓ n (fun v => A.χ (hidden A S (θ v) x ℓ.castSucc) * (θ v).read ℓ)
        (fun t' p => ?_) t k).mul (hent (.inr (.inr (.inl ⟨ℓ, k, i⟩))))
      simp only [Matrix.mul_apply]
      exact IsPfaffian.sum Finset.univ fun k' _ =>
        (hχ n _ ih t' k').mul (hent (.inr (.inl ⟨ℓ, k', p⟩)))
  simp only [eval, Matrix.mul_apply]
  exact IsPfaffian.sum Finset.univ fun k _ =>
    (hχ n _ (hhid (Fin.last L)) t k).mul (hent (.inr (.inr (.inr (k, j)))))

/-- **The set of the outputs of a network on a batch has the property of definable sets that the
skips paper uses,** if the fixed maps of its blocks and its normalization preserve Pfaffian
functions, with any fixed matrices on the skips: if a linear image of the set has measure zero,
then so has the closure of this image. -/
theorem closureNullOfNull_range_evalBatch (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, PreservesPfaffian (A.f ℓ)) (hχ : PreservesPfaffian A.χ) {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) :
    ClosureNullOfNull (Set.range (evalBatch (dOut := dOut) A S X)) := by
  classical
  intro r π h0
  -- numbered variables for the weights, and one index for the entries of the outputs
  let e := Fintype.equivFin (Params.Entry A dIn dOut)
  let θ : (Fin (Fintype.card (Params.Entry A dIn dOut)) → ℝ) ≃ₗ[ℝ] Params A dIn dOut :=
    (LinearEquiv.funCongrLeft ℝ ℝ e).trans Params.entryEquiv.symm
  let G : (Fin (Fintype.card (Params.Entry A dIn dOut)) → ℝ) → Fin n × T × dOut → ℝ :=
    fun v k => eval A S (θ v) (X k.1) k.2.1 k.2.2
  have hG : ClosureNullOfNull (Set.range G) := closureNullOfNull_range_of_isPfaffian fun k =>
    isPfaffian_eval A S hf hχ θ.toLinearMap (X k.1) k.2.1 k.2.2
  -- the outputs as a linear function of their entries
  let κ : (Fin n × T × dOut → ℝ) →ₗ[ℝ] (Fin n → Matrix T dOut ℝ) :=
    { toFun := fun y i t j => y (i, t, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have him : π '' Set.range (evalBatch (dOut := dOut) A S X)
      = (π.comp (LinearMap.toContinuousLinearMap κ)) '' Set.range G := by
    rw [← Set.range_comp, ← Set.range_comp]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨η, rfl⟩
      refine ⟨θ.symm η, ?_⟩
      show π (fun i => eval A S (θ (θ.symm η)) (X i)) = π (evalBatch A S X η)
      rw [LinearEquiv.apply_symm_apply]
      rfl
    · rintro _ ⟨v, rfl⟩
      exact ⟨θ v, rfl⟩
  rw [him] at h0 ⊢
  exact hG r _ h0

end Skips
