import SkipsLean.OMinimal.Frontier
import SkipsLean.Lossless.Entries
import SkipsLean.Network.TransformerPos
import SkipsLean.Dimension.Functional
import SkipsLean.Activations.Analytic
import SkipsLean.Basic.RMSNorm
import SkipsLean.OneBlock.UnitsSwiGLU

/-!
# The outputs of the networks are definable

Paper (skips paper): Lemma A.21 (the outputs of the networks are definable): "There is an o-minimal
structure on the real field in which the exponential and the error function are definable. In this
structure, for every network of attention, `tanh`, GELU, SwiGLU or GeGLU blocks, with or without
pre-RMSNorm with `ε > 0`, skipless or residual, and for every batch `X` of inputs, the map from the
weights to the outputs on `X` is definable, and so is the set of these outputs."

The first sentence is a theorem of the literature (P. Speissegger 1997) and is not proved here.
This file has the second one. The general theorems `defFun_eval` and `def_range_evalBatch` take the
fixed maps of the blocks and the normalization as maps that preserve definable functions. For the
networks of the paper this is proved from the definability of the exponential, and for GELU of the
normal distribution function `Φ(z) = (1 + erf(z / √2)) / 2`, in the structure `M`, which are the
hypotheses that are left (`def_range_evalBatch_attentionMlp` and the three theorems after it). This
is the paper's own route to the property `ClosureNullOfNull`
(`closureNullOfNull_range_evalBatch_of_definable`). `Tame/Networks.lean` proves the same property
with no hypothesis.

A map between matrices preserves definable functions if its entries are definable functions of the
variables `x` whenever the entries of its argument are. RMSNorm does for every real `ε`: for `ε = 0`
it is the total function of the library, with the value `0` at a zero row.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T : Type*} {M : OMinimalStructure}

/-- A definable function on the whole of `ℝ^n`. -/
def OMinimalStructure.DefFun (M : OMinimalStructure) {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Prop :=
  M.DefFunOn Set.univ g

/-- A function `σ : ℝ → ℝ` that is definable as a function of one variable. -/
def OMinimalStructure.DefFunOne (M : OMinimalStructure) (σ : ℝ → ℝ) : Prop :=
  M.DefFun fun x : Fin 1 → ℝ => σ (x 0)

/-- A map between matrices whose entries are definable functions of `x` whenever the entries of its
argument are definable functions of `x`. -/
def OMinimalStructure.PreservesDefinable (M : OMinimalStructure) {r w : Type*}
    (f : Matrix T r ℝ → Matrix T w ℝ) : Prop :=
  ∀ (n : ℕ) (N : (Fin n → ℝ) → Matrix T r ℝ), (∀ t i, M.DefFun fun x => N x t i) →
    ∀ t j, M.DefFun fun x => f (N x) t j

namespace OMinimalStructure

/-! ### Operations on definable functions -/

namespace DefFun

variable {n : ℕ} {g g' : (Fin n → ℝ) → ℝ}

theorem const (a : ℝ) : M.DefFun fun _ : Fin n → ℝ => a := DefFunOn.const (univ n) a

theorem coord (i : Fin n) : M.DefFun fun x : Fin n → ℝ => x i := DefFunOn.coord (univ n) i

theorem add (hg : M.DefFun g) (hg' : M.DefFun g') : M.DefFun fun x => g x + g' x :=
  DefFunOn.add hg hg'

theorem mul (hg : M.DefFun g) (hg' : M.DefFun g') : M.DefFun fun x => g x * g' x :=
  DefFunOn.mul hg hg'

theorem inv (hg : M.DefFun g) : M.DefFun fun x => (g x)⁻¹ := DefFunOn.inv hg

theorem sqrt (hg : M.DefFun g) : M.DefFun fun x => Real.sqrt (g x) := DefFunOn.sqrt hg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ}
    (hf : ∀ i ∈ s, M.DefFun (f i)) : M.DefFun fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (0 : ℝ)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end DefFun

theorem DefFunOne.comp {σ : ℝ → ℝ} (hσ : M.DefFunOne σ) {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : M.DefFun g) : M.DefFun fun x => σ (g x) :=
  DefFunOn.comp (C := Set.univ) (u := fun y : Fin 1 → ℝ => σ (y 0)) hσ
    (v := fun x _ => g x) (fun _ => hg) (univ n) fun _ _ => Set.mem_univ _

/-! ### Functions of one variable -/

/-- `tanh z = 1 - 2 / (1 + e^{2z})`. -/
theorem defFunOne_tanh (hexp : M.DefFunOne Real.exp) : M.DefFunOne Real.tanh := by
  have h1 : M.DefFun fun x : Fin 1 → ℝ => 1 + Real.exp (2 * x 0) :=
    (DefFun.const 1).add (hexp.comp ((DefFun.const 2).mul (DefFun.coord 0)))
  have h2 := (DefFun.const (n := 1) 1).add ((DefFun.const (-2)).mul h1.inv)
  refine (congrArg M.DefFun (funext fun x => ?_)).mp h2
  -- both sides are `(e^z - e^{-z}) / (e^z + e^{-z})`
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, two_mul, Real.exp_add, Real.exp_neg]
  have h3 := Real.exp_pos (x 0)
  field_simp
  ring

/-- `silu z = z / (1 + e^{-z})`. -/
theorem defFunOne_silu (hexp : M.DefFunOne Real.exp) : M.DefFunOne silu := by
  have h1 : M.DefFun fun x : Fin 1 → ℝ => 1 + Real.exp (-1 * x 0) :=
    (DefFun.const 1).add (hexp.comp ((DefFun.const (-1)).mul (DefFun.coord 0)))
  have h2 := (DefFun.coord (n := 1) 0).mul h1.inv
  refine (congrArg M.DefFun (funext fun x => ?_)).mp h2
  rw [silu, div_eq_mul_inv, neg_one_mul]

/-- `gelu z = z Φ(z)`. -/
theorem defFunOne_gelu (hcdf : M.DefFunOne gaussCdf) : M.DefFunOne gelu :=
  (DefFun.coord 0).mul hcdf

/-! ### The fixed maps of the blocks -/

variable {d : Type*} {L : ℕ} {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ}

/-- No normalization. -/
theorem preservesDefinable_id : M.PreservesDefinable (id : Matrix T d ℝ → Matrix T d ℝ) :=
  fun _ _ hN => hN

/-- An MLP block applies `σ` to every entry. -/
theorem preservesDefinable_f_mlp (hσ : M.DefFunOne σ) {hid : Fin L → Type}
    [∀ ℓ, Fintype (hid ℓ)] (ℓ : Fin L) :
    M.PreservesDefinable ((Arch.mlp (T := T) (d := d) σ χ hid).f ℓ) :=
  fun _ _ hN t i => hσ.comp (hN t i)

/-- A gated block multiplies `σ` of the gate by the value. -/
theorem preservesDefinable_f_gated (hσ : M.DefFunOne σ) {hid : Fin L → Type}
    [∀ ℓ, Fintype (hid ℓ)] (ℓ : Fin L) :
    M.PreservesDefinable ((Arch.gated (T := T) (d := d) σ χ hid).f ℓ) :=
  fun _ _ hN t i => (hσ.comp (hN t (Sum.inl i))).mul (hN t (Sum.inr i))

/-- Two kinds of block side by side. -/
theorem preservesDefinable_f_sum {A B : Arch T d L} {ℓ : Fin L}
    (hA : M.PreservesDefinable (A.f ℓ)) (hB : M.PreservesDefinable (B.f ℓ)) :
    M.PreservesDefinable ((A.sum B).f ℓ) := by
  intro n N hN t p
  rcases p with p | p
  · exact hA n (fun x => (N x).submatrix id Sum.inl) (fun t i => hN t (Sum.inl i)) t p
  · exact hB n (fun x => (N x).submatrix id Sum.inr) (fun t i => hN t (Sum.inr i)) t p

/-- RMSNorm: the entry `(t, i)` is `(√(‖h_t‖² / d + ε))⁻¹ h_{ti}`. -/
theorem preservesDefinable_rmsNorm [Fintype d] (ε : ℝ) :
    M.PreservesDefinable (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) := by
  intro n N hN t i
  have h1 : M.DefFun fun x => (∑ j, N x t j * N x t j) * (Fintype.card d : ℝ)⁻¹ + ε :=
    ((DefFun.sum Finset.univ fun j _ => (hN t j).mul (hN t j)).mul (DefFun.const _)).add
      (DefFun.const ε)
  refine (congrArg M.DefFun (funext fun x => ?_)).mp (h1.sqrt.inv.mul (hN t i))
  show _ = (Real.sqrt ((N x t ⬝ᵥ N x t) / (Fintype.card d : ℝ) + ε))⁻¹ * N x t i
  rw [div_eq_mul_inv]
  rfl

/-- The attention weights are definable functions if the scores are. -/
theorem defFun_attnWeights [Fintype T] (hexp : M.DefFunOne Real.exp) (sees : T → T → Prop)
    [DecidableRel sees] {n : ℕ} {Z : (Fin n → ℝ) → Matrix T T ℝ}
    (hZ : ∀ t s, M.DefFun fun x => Z x t s) (t s : T) :
    M.DefFun fun x => attnWeights sees (Z x) t s := by
  by_cases hts : sees t s
  · have h1 : M.DefFun fun x => ∑ s', if sees t s' then Real.exp (Z x t s') else 0 := by
      refine DefFun.sum Finset.univ fun s' _ => ?_
      by_cases h : sees t s'
      · simpa only [h, ite_true] using hexp.comp (hZ t s')
      · simpa only [h, ite_false] using DefFun.const (0 : ℝ)
    refine (congrArg M.DefFun (funext fun x => ?_)).mp ((hexp.comp (hZ t s)).mul h1.inv)
    rw [attnWeights, Matrix.of_apply, ite_eq_left hts, div_eq_mul_inv]
  · refine (congrArg M.DefFun (funext fun x => ?_)).mp (DefFun.const (0 : ℝ))
    rw [attnWeights, Matrix.of_apply, ite_eq_right hts]

/-- An attention block, with any mask. -/
theorem preservesDefinable_f_attention [Fintype T] (hexp : M.DefFunOne Real.exp)
    (sees : T → T → Prop) [DecidableRel sees] {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)]
    [∀ ℓ, Fintype (dh ℓ)] (ℓ : Fin L) :
    M.PreservesDefinable ((Arch.attention (d := d) sees χ H dh).f ℓ) := by
  intro n N hN t p
  refine DefFun.sum Finset.univ fun s _ => ?_
  refine (defFun_attnWeights hexp sees (fun t' s' => ?_) t s).mul (hN s _)
  exact (DefFun.const _).mul (DefFun.sum Finset.univ fun k _ => (hN t' _).mul (hN s' _))

/-- An attention block with a position kernel (rotary embeddings) and a bias on the scores. -/
theorem preservesDefinable_f_attentionPos [Fintype T] (hexp : M.DefFunOne Real.exp)
    (sees : T → T → Prop) [DecidableRel sees] {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)]
    [∀ ℓ, Fintype (dh ℓ)] (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (ℓ : Fin L) :
    M.PreservesDefinable ((Arch.attentionPos (d := d) sees χ H dh K b).f ℓ) := by
  intro n N hN t p
  refine DefFun.sum Finset.univ fun s _ => ?_
  refine (defFun_attnWeights hexp sees (fun t' s' => ?_) t s).mul (hN s _)
  exact ((DefFun.const _).mul (DefFun.sum Finset.univ fun k _ =>
    DefFun.sum Finset.univ fun k' _ => ((hN t' _).mul (DefFun.const _)).mul
      (hN s' _))).add (DefFun.const _)

/-! ### The networks -/

variable {dIn dOut : Type*} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

omit [Fintype T] [Fintype dOut] in
/-- **Lemma A.21 of the skips paper, one output:** the outputs of a network are definable functions
of its weights, if the fixed maps of the blocks and the normalization preserve definable functions.
The weights are linear functions of the variables `v`. -/
theorem defFun_eval (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, M.PreservesDefinable (A.f ℓ)) (hχ : M.PreservesDefinable A.χ) {n : ℕ}
    (θ : (Fin n → ℝ) →ₗ[ℝ] Params A dIn dOut) (x : Matrix T dIn ℝ) (t : T) (j : dOut) :
    M.DefFun fun v => eval A S (θ v) x t j := by
  classical
  -- a linear function of the variables
  have hlin : ∀ l : (Fin n → ℝ) →ₗ[ℝ] ℝ, M.DefFun fun v => l v := fun l => by
    refine (congrArg M.DefFun (funext fun v => ?_)).mp (DefFun.sum Finset.univ
      fun i _ => (DefFun.coord i).mul (DefFun.const (l (Pi.single i 1))))
    have hv : v = ∑ k, v k • (Pi.single k (1 : ℝ) : Fin n → ℝ) := by
      funext m
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  -- the entries of the weights
  have hent : ∀ e : Params.Entry A dIn dOut, M.DefFun fun v => (θ v).entry e := fun e =>
    hlin ((LinearMap.proj e ∘ₗ Params.entryEquiv.toLinearMap) ∘ₗ θ)
  -- the hidden states, one after the other
  have hhid : ∀ (ℓ : Fin (L + 1)) (t : T) (i : d),
      M.DefFun fun v => hidden A S (θ v) x ℓ t i := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      intro t i
      simp only [hidden_zero, Matrix.mul_apply]
      exact DefFun.sum Finset.univ fun k _ => (DefFun.const _).mul (hent (.inl (k, i)))
    | succ ℓ ih =>
      intro t i
      simp only [hidden_succ, Matrix.add_apply, Matrix.mul_apply (M := hidden A S _ x _),
        Matrix.mul_apply (M := A.f ℓ _)]
      refine (DefFun.sum Finset.univ fun k _ => (ih t k).mul (DefFun.const _)).add
        (DefFun.sum Finset.univ fun k _ => ?_)
      refine (hf ℓ n (fun v => A.χ (hidden A S (θ v) x ℓ.castSucc) * (θ v).read ℓ)
        (fun t' p => ?_) t k).mul (hent (.inr (.inr (.inl ⟨ℓ, k, i⟩))))
      simp only [Matrix.mul_apply]
      exact DefFun.sum Finset.univ fun k' _ =>
        (hχ n _ ih t' k').mul (hent (.inr (.inl ⟨ℓ, k', p⟩)))
  simp only [eval, Matrix.mul_apply]
  exact DefFun.sum Finset.univ fun k _ =>
    (hχ n _ (hhid (Fin.last L)) t k).mul (hent (.inr (.inr (.inr (k, j)))))

omit [Fintype T] in
/-- **Lemma A.21 of the skips paper, the set of outputs on a batch,** in coordinates: `e` numbers
the entries of the outputs. -/
theorem def_range_evalBatch (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, M.PreservesDefinable (A.f ℓ)) (hχ : M.PreservesDefinable A.χ) {n m : ℕ}
    (X : Fin n → Matrix T dIn ℝ) (e : Fin m ≃ Fin n × T × dOut) :
    M.Def m ((fun (y : Fin n → Matrix T dOut ℝ) k => y (e k).1 (e k).2.1 (e k).2.2) ''
      Set.range (evalBatch (dOut := dOut) A S X)) := by
  classical
  let e' := Fintype.equivFin (Params.Entry A dIn dOut)
  let θ : (Fin (Fintype.card (Params.Entry A dIn dOut)) → ℝ) ≃ₗ[ℝ] Params A dIn dOut :=
    (LinearEquiv.funCongrLeft ℝ ℝ e').trans Params.entryEquiv.symm
  -- the image of all weights under a map with definable entries
  have h := image (M := M) (univ _) fun k : Fin m =>
    defFun_eval A S hf hχ θ.toLinearMap (X (e k).1) (e k).2.1 (e k).2.2
  refine (congrArg (M.Def m) ?_).mp h
  rw [Set.image_univ, ← Set.range_comp]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨θ v, rfl⟩
  · rintro _ ⟨η, rfl⟩
    refine ⟨θ.symm η, ?_⟩
    show (fun k => eval A S (θ (θ.symm η)) (X (e k).1) (e k).2.1 (e k).2.2) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl

/-- **The paper's route to the property of the set of outputs on a batch:** in an o-minimal
structure in which the outputs are definable, if a linear image of the set of outputs has measure
zero, then so has the closure of this image. -/
theorem closureNullOfNull_range_evalBatch_of_definable (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, M.PreservesDefinable (A.f ℓ)) (hχ : M.PreservesDefinable A.χ) {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) :
    ClosureNullOfNull (Set.range (evalBatch (dOut := dOut) A S X)) := by
  classical
  intro r π h0
  -- numbered variables for the weights and for the entries of the outputs
  let e' := Fintype.equivFin (Params.Entry A dIn dOut)
  let θ : (Fin (Fintype.card (Params.Entry A dIn dOut)) → ℝ) ≃ₗ[ℝ] Params A dIn dOut :=
    (LinearEquiv.funCongrLeft ℝ ℝ e').trans Params.entryEquiv.symm
  let e := Fintype.equivFin (Fin n × T × dOut)
  let G : (Fin (Fintype.card (Params.Entry A dIn dOut)) → ℝ) →
      Fin (Fintype.card (Fin n × T × dOut)) → ℝ :=
    fun v k => eval A S (θ v) (X (e.symm k).1) (e.symm k).2.1 (e.symm k).2.2
  have hG : ClosureNullOfNull (Set.range G) := closureNullOfNull_range fun k =>
    defFun_eval A S hf hχ θ.toLinearMap (X (e.symm k).1) (e.symm k).2.1 (e.symm k).2.2
  -- the outputs as a linear function of their entries
  let κ : (Fin (Fintype.card (Fin n × T × dOut)) → ℝ) →ₗ[ℝ] (Fin n → Matrix T dOut ℝ) :=
    { toFun := fun y i t j => y (e (i, t, j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hκ : ∀ v, κ (G v) = evalBatch A S X (θ v) := fun v => by
    funext i t j
    show eval A S (θ v) (X (e.symm (e (i, t, j))).1) (e.symm (e (i, t, j))).2.1
      (e.symm (e (i, t, j))).2.2 = _
    rw [Equiv.symm_apply_apply]
    rfl
  have him : π '' Set.range (evalBatch (dOut := dOut) A S X)
      = (π.comp (LinearMap.toContinuousLinearMap κ)) '' Set.range G := by
    rw [← Set.range_comp, ← Set.range_comp]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨η, rfl⟩
      refine ⟨θ.symm η, ?_⟩
      show π (κ (G (θ.symm η))) = π (evalBatch A S X η)
      rw [hκ, LinearEquiv.apply_symm_apply]
    · rintro _ ⟨v, rfl⟩
      refine ⟨θ v, ?_⟩
      show π (evalBatch A S X (θ v)) = π (κ (G v))
      rw [hκ]
  rw [him] at h0 ⊢
  exact hG r _ h0

/-! ### The networks of the paper -/

section Named

variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)]

/-- **Lemma A.21 of the skips paper for attention blocks and tanh or GELU blocks,** without
normalization or under pre-RMSNorm: in a structure in which the exponential is definable, and for
GELU the normal distribution function too, the set of the outputs on a batch is definable. -/
theorem def_range_evalBatch_attentionMlp (hexp : M.DefFunOne Real.exp)
    (hσ : σ = Real.tanh ∨ σ = gelu ∧ M.DefFunOne gaussCdf) (hχ : χ = id ∨ ∃ ε, χ = rmsNorm ε)
    (sees : T → T → Prop) [DecidableRel sees] (S : Fin L → Matrix d d ℝ)
    {n m : ℕ} (X : Fin n → Matrix T dIn ℝ) (e : Fin m ≃ Fin n × T × dOut) :
    M.Def m ((fun (y : Fin n → Matrix T dOut ℝ) k => y (e k).1 (e k).2.1 (e k).2.2) ''
      Set.range (evalBatch (dOut := dOut)
        (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) S X)) := by
  have h1 : M.DefFunOne σ := by
    rcases hσ with rfl | ⟨rfl, hcdf⟩
    · exact defFunOne_tanh hexp
    · exact defFunOne_gelu hcdf
  have h2 : M.PreservesDefinable χ := by
    rcases hχ with rfl | ⟨ε, rfl⟩
    · exact preservesDefinable_id
    · exact preservesDefinable_rmsNorm ε
  exact def_range_evalBatch _ S (fun ℓ => preservesDefinable_f_sum
    (preservesDefinable_f_attention hexp sees ℓ) (preservesDefinable_f_mlp h1 ℓ)) h2 X e

/-- **Lemma A.21 of the skips paper for attention blocks and SwiGLU or GeGLU blocks,** without
normalization or under pre-RMSNorm: in a structure in which the exponential is definable, and for
GeGLU the normal distribution function too, the set of the outputs on a batch is definable. -/
theorem def_range_evalBatch_attentionGated (hexp : M.DefFunOne Real.exp)
    (hσ : σ = silu ∨ σ = gelu ∧ M.DefFunOne gaussCdf) (hχ : χ = id ∨ ∃ ε, χ = rmsNorm ε)
    (sees : T → T → Prop) [DecidableRel sees] (S : Fin L → Matrix d d ℝ)
    {n m : ℕ} (X : Fin n → Matrix T dIn ℝ) (e : Fin m ≃ Fin n × T × dOut) :
    M.Def m ((fun (y : Fin n → Matrix T dOut ℝ) k => y (e k).1 (e k).2.1 (e k).2.2) ''
      Set.range (evalBatch (dOut := dOut)
        (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) S X)) := by
  have h1 : M.DefFunOne σ := by
    rcases hσ with rfl | ⟨rfl, hcdf⟩
    · exact defFunOne_silu hexp
    · exact defFunOne_gelu hcdf
  have h2 : M.PreservesDefinable χ := by
    rcases hχ with rfl | ⟨ε, rfl⟩
    · exact preservesDefinable_id
    · exact preservesDefinable_rmsNorm ε
  exact def_range_evalBatch _ S (fun ℓ => preservesDefinable_f_sum
    (preservesDefinable_f_attention hexp sees ℓ) (preservesDefinable_f_gated h1 ℓ)) h2 X e

/-- **Lemma A.21 of the skips paper for attention blocks with a position kernel and a bias and tanh
or GELU blocks,** without normalization or under pre-RMSNorm: in a structure in which the
exponential is definable, and for GELU the normal distribution function too, the set of the outputs
on a batch is definable. -/
theorem def_range_evalBatch_attentionPosMlp (hexp : M.DefFunOne Real.exp)
    (hσ : σ = Real.tanh ∨ σ = gelu ∧ M.DefFunOne gaussCdf) (hχ : χ = id ∨ ∃ ε, χ = rmsNorm ε)
    (sees : T → T → Prop) [DecidableRel sees]
    (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ) (S : Fin L → Matrix d d ℝ)
    {n m : ℕ} (X : Fin n → Matrix T dIn ℝ) (e : Fin m ≃ Fin n × T × dOut) :
    M.Def m ((fun (y : Fin n → Matrix T dOut ℝ) k => y (e k).1 (e k).2.1 (e k).2.2) ''
      Set.range (evalBatch (dOut := dOut)
        (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) S X)) := by
  have h1 : M.DefFunOne σ := by
    rcases hσ with rfl | ⟨rfl, hcdf⟩
    · exact defFunOne_tanh hexp
    · exact defFunOne_gelu hcdf
  have h2 : M.PreservesDefinable χ := by
    rcases hχ with rfl | ⟨ε, rfl⟩
    · exact preservesDefinable_id
    · exact preservesDefinable_rmsNorm ε
  exact def_range_evalBatch _ S (fun ℓ => preservesDefinable_f_sum
    (preservesDefinable_f_attentionPos hexp sees K b ℓ) (preservesDefinable_f_mlp h1 ℓ)) h2 X e

/-- **Lemma A.21 of the skips paper for attention blocks with a position kernel and a bias and
SwiGLU or GeGLU blocks,** without normalization or under pre-RMSNorm: in a structure in which the
exponential is definable, and for GeGLU the normal distribution function too, the set of the outputs
on a batch is definable. -/
theorem def_range_evalBatch_attentionPosGated (hexp : M.DefFunOne Real.exp)
    (hσ : σ = silu ∨ σ = gelu ∧ M.DefFunOne gaussCdf) (hχ : χ = id ∨ ∃ ε, χ = rmsNorm ε)
    (sees : T → T → Prop) [DecidableRel sees]
    (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ) (S : Fin L → Matrix d d ℝ)
    {n m : ℕ} (X : Fin n → Matrix T dIn ℝ) (e : Fin m ≃ Fin n × T × dOut) :
    M.Def m ((fun (y : Fin n → Matrix T dOut ℝ) k => y (e k).1 (e k).2.1 (e k).2.2) ''
      Set.range (evalBatch (dOut := dOut)
        (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) S X)) := by
  have h1 : M.DefFunOne σ := by
    rcases hσ with rfl | ⟨rfl, hcdf⟩
    · exact defFunOne_silu hexp
    · exact defFunOne_gelu hcdf
  have h2 : M.PreservesDefinable χ := by
    rcases hχ with rfl | ⟨ε, rfl⟩
    · exact preservesDefinable_id
    · exact preservesDefinable_rmsNorm ε
  exact def_range_evalBatch _ S (fun ℓ => preservesDefinable_f_sum
    (preservesDefinable_f_attentionPos hexp sees K b ℓ) (preservesDefinable_f_gated h1 ℓ)) h2 X e

end Named

end OMinimalStructure

end Skips
