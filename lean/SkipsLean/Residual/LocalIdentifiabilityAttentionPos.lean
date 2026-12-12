import SkipsLean.Residual.LocalIdentifiabilityAttentionRMS
import SkipsLean.Residual.DepthAttentionRotary
import SkipsLean.Residual.DepthAttentionRotaryRMS

/-!
# Residual networks of attention blocks with a position kernel: local identifiability

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 2, last sentence: "So the network is locally identifiable up to its
symmetries (Corollary 4.9)". Skips paper, Proposition 4.5: "A network satisfies the equality
condition if and only if, at generic parameters, it is locally identifiable up to its
symmetries. Every symmetry that is needed is then close to the identity."

Here, for residual networks of attention blocks with a position kernel
(`Arch.attentionPos sees χ H dh K b`, the parameters of `Arch.attention` carried by
`Params.toPos`), in the form of `Dimension/LocalIdentifiabilityAttention.lean` and
`Residual/LocalIdentifiabilityAttentionRMS.lean`: every `θ'` near `θ` with the same function is
`θ` after changes of basis inside the heads, near the identity, the one of the queries and keys
commuting with `R ℓ`, and the change of basis by one invertible (under pre-RMSNorm: orthogonal)
matrix near the identity at all hidden states.

* `exists_cob_heads_of_eval_eq_residual_attentionPos`, `…_rmsNorm`: at one parameter, from the
  equality `fd(θ) = P − dim G − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)` and the rank conditions;
* `ae_exists_cob_heads_of_eval_eq_attentionPos_residual`, `…_rmsNorm`: at almost every
  parameter, under the hypotheses of `ae_funDim_attentionPos_residual` (`…_rmsNorm`);
* `ae_exists_cob_heads_of_eval_eq_attentionRotary_residual`, `…_rmsNorm`: for rotary embeddings
  with orthogonal matrices `R ℓ`.
Not stated here: the networks with MLP blocks or gated blocks.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] {ε : ℝ}
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-- Helper (the private `cancel_left_of_rank_lia` of
`Dimension/LocalIdentifiabilityAttention.lean`): a matrix `M` of rank equal to its number of
columns cancels on the left, `M X = M Y → X = Y` (its kernel is `0` by rank–nullity). -/
private theorem cancel_left_of_rank_lip {m n k : Type*} [Fintype n] (M : Matrix m n ℝ)
    (hM : M.rank = Fintype.card n) {X Y : Matrix n k ℝ} (h : M * X = M * Y) : X = Y := by
  -- `v ↦ M v` is injective: `rank M + dim ker M = card n`
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at this
    rw [Matrix.rank] at hM
    omega
  -- compare `X` and `Y` column by column
  ext i j
  have hcol : M.mulVecLin (fun l => X l j) = M.mulVecLin (fun l => Y l j) := by
    funext p
    have := congrFun (congrFun h p) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  exact congrFun (hinj hcol) i

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (the private `headDir_injective_lia` of `Dimension/LocalIdentifiabilityAttention.lean`):
if the query and the value matrix of every head have rank `d_h`, the direction
`headDirQK θ Γ + headDirVO θ Γ'` determines `Γ` and `Γ'`. -/
private theorem headDir_injective_lip {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    {Γ Γ' Δ Δ' : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ}
    (h : headDirQK θ Γ + headDirVO θ Γ' = headDirQK θ Δ + headDirVO θ Δ') :
    Γ = Δ ∧ Γ' = Δ' := by
  -- the entry `(a, p)` of the read of block `ℓ`
  have hr : ∀ ℓ a p, (headDirQK θ Γ + headDirVO θ Γ').read ℓ a p
      = (headDirQK θ Δ + headDirVO θ Δ').read ℓ a p := fun ℓ a p => by rw [h]
  refine ⟨?_, ?_⟩ <;> funext ℓ i
  · -- the query columns of head `i`: `W_{Q,i} Γ_i = W_{Q,i} Δ_i`, and `W_{Q,i}` has rank `d_h`
    refine cancel_left_of_rank_lip _ (hQ ℓ i) (Matrix.ext fun a k => ?_)
    have := hr ℓ a (i, Sum.inl k)
    simp only [Params.add_read, Matrix.add_apply, headDirQK, headDirVO, Matrix.of_apply,
      add_zero] at this
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id] using this
  · -- the value columns of head `i`: `W_{V,i} Γ'_i = W_{V,i} Δ'_i`
    refine cancel_left_of_rank_lip _ (hV ℓ i) (Matrix.ext fun a k => ?_)
    have := hr ℓ a (i, Sum.inr (Sum.inr k))
    simp only [Params.add_read, Matrix.add_apply, headDirQK, headDirVO, Matrix.of_apply,
      zero_add] at this
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id] using this

/-- Helper (the private `commIncl_ubp` of `Dimension/UpperBoundAttentionPos.lean`, continuous):
the inclusion of the families of matrices `Γ ℓ i` of the commutants `C(R ℓ)` into all families
of `d_h × d_h` matrices. -/
private noncomputable def commIncl_lip (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    (∀ ℓ, H ℓ → commutant (R ℓ)) →L[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Γ ℓ i => (Γ ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the inclusion of the commuting families is injective. -/
private theorem commIncl_injective_lip (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    Function.Injective (commIncl_lip (H := H) R) :=
  fun _ _ h => funext fun ℓ => funext fun i => Subtype.ext (congrFun (congrFun h ℓ) i)

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (the private `finrank_heads_ubp` of `Dimension/UpperBoundAttentionPos.lean`): the
head directions `(Γ, Γ')`, with `Γ ℓ i ∈ C(R ℓ)`, form a space of dimension
`∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
private theorem finrank_heads_lip (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    Module.finrank ℝ ((∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ))
      = ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
  -- `∑_ℓ H_ℓ c_ℓ` for the first factor and `∑_ℓ H_ℓ d_{h,ℓ}²` for the second
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self, mul_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, sq, mul_add, Finset.sum_add_distrib]

/-- Helper: if `Γ` commutes with `R`, so does `exp Γ`. -/
private theorem expGL_comm_lip {n : Type*} [Fintype n] [DecidableEq n] {Γ R : Matrix n n ℝ}
    (hΓ : Γ * R = R * Γ) : (expGL Γ : Matrix n n ℝ) * R = R * (expGL Γ : Matrix n n ℝ) :=
  -- `exp Γ` is a limit of polynomials in `Γ`
  ((show Commute Γ R from hΓ).exp_left).eq

omit [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the change of basis at the hidden states commutes with reading the parameters with
the kernel. -/
private theorem cob_toPos_lip {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (G G' : Fin (L + 1) → GL d ℝ) :
    (θ.cob G G').toPos K b = (θ.toPos K b).cob G G' := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
    simp only [Params.cob, Params.toPos_E, Params.toPos_read, Params.toPos_write, Params.toPos_D]

/-- **The argument common to the statements with a position kernel** (the private
`exists_cobExpHeads_of_eval_eq_lir` of `Residual/LocalIdentifiabilityAttentionRMS.lean`, with the
function read through `Params.toPos`). Let `ι` be linear with
`m ↦ cobDir θ (ι m).1 + headDirQK θ (ι m).2.1 + headDirVO θ (ι m).2.2` injective, such that the
changes of basis `cobExpHeads θ (ι m)` preserve the function with the kernel. If
`fd(θ) + dim M = P`, then every `θ'` near `θ` with the same function with the kernel is
`cobExpHeads θ (ι m)` with `exp (ι m).1 ∈ V`, `exp (ι m).2.1 ∈ W` and `exp (ι m).2.2 ∈ W`. -/
private theorem exists_cobExpHeads_of_eval_eq_lip {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hχ : AnalyticOnNhd ℝ χ Set.univ) (S : Fin L → Matrix d d ℝ)
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    (ι : M →L[ℝ] (Fin (L + 1) → Matrix d d ℝ) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ))
    (hinj : Function.Injective fun m : M =>
      cobDir θ (ι m).1 + headDirQK θ (ι m).2.1 + headDirVO θ (ι m).2.2)
    (hfd : funDim (Arch.attentionPos sees χ H dh K b) S (θ.toPos K b) + Module.finrank ℝ M
      = Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees χ H dh K b) dIn dOut))
    (hpres : ∀ (m : M) (x : Matrix T dIn ℝ),
      eval (Arch.attentionPos sees χ H dh K b) S ((cobExpHeads θ (ι m)).toPos K b) x
        = eval (Arch.attentionPos sees χ H dh K b) S (θ.toPos K b) x) :
    ∀ V ∈ 𝓝 (1 : Fin (L + 1) → Matrix d d ℝ),
      ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ), ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ, eval (Arch.attentionPos sees χ H dh K b) S (θ'.toPos K b) x
        = eval (Arch.attentionPos sees χ H dh K b) S (θ.toPos K b) x) →
        ∃ m : M, (fun ℓ => NormedSpace.exp ((ι m).1 ℓ)) ∈ V
          ∧ (fun ℓ i => NormedSpace.exp ((ι m).2.1 ℓ i)) ∈ W
          ∧ (fun ℓ i => NormedSpace.exp ((ι m).2.2 ℓ i)) ∈ W
          ∧ θ' = cobExpHeads θ (ι m) := by
  intro V hVn W hWn
  -- reading the parameters with the kernel, a continuous linear map
  let P : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut
      →L[ℝ] Params (Arch.attentionPos (T := T) (d := d) sees χ H dh K b) dIn dOut :=
    LinearMap.toContinuousLinearMap (Params.posEquiv K b).toLinearMap
  have hP : ∀ θ₁, P θ₁ = θ₁.toPos K b := fun _ => rfl
  -- the orbit map `m ↦ (cobExpHeads θ (ι m)).toPos K b`, strictly differentiable at `0`
  obtain ⟨Φ', hΦ', hΦ'v⟩ := hasStrictFDerivAt_cobExpHeads θ
  have hΦ'0 : HasStrictFDerivAt (cobExpHeads θ) Φ' (ι 0) := by
    rw [map_zero]
    exact hΦ'
  have hΦ1 := hΦ'0.comp (0 : M) ι.hasStrictFDerivAt
  have hΦ := P.hasStrictFDerivAt.comp (0 : M) hΦ1
  -- its derivative is injective: `toPos` is injective, and so is the derivative without it
  have hinj' : Function.Injective (P.comp (Φ'.comp ι)) := by
    intro m₁ m₂ h
    refine hinj ?_
    have h' : Φ' (ι m₁) = Φ' (ι m₂) := (Params.posEquiv K b).injective h
    show cobDir θ (ι m₁).1 + headDirQK θ (ι m₁).2.1 + headDirVO θ (ι m₁).2.2
      = cobDir θ (ι m₂).1 + headDirQK θ (ι m₂).2.1 + headDirVO θ (ι m₂).2.2
    rw [← hΦ'v, ← hΦ'v]
    exact h'
  -- it passes through `θ` and keeps the function
  have hΦ0 : (P ∘ (cobExpHeads θ ∘ ι)) 0 = θ.toPos K b := by
    rw [Function.comp_apply, Function.comp_apply, map_zero, cobExpHeads_zero]
    exact hP θ
  have hconst : ∀ᶠ m in 𝓝 (0 : M), ∀ x : Matrix T dIn ℝ,
      eval (Arch.attentionPos sees χ H dh K b) S ((P ∘ (cobExpHeads θ ∘ ι)) m) x
        = eval (Arch.attentionPos sees χ H dh K b) S (θ.toPos K b) x :=
    Eventually.of_forall fun m x => hpres m x
  -- the `m` with `exp (ι m).1 ∈ V` form a neighborhood of `0`
  have hV' : (fun m : M => fun ℓ => NormedSpace.exp ((ι m).1 ℓ)) ⁻¹' V ∈ 𝓝 (0 : M) := by
    have hexp : ContinuousAt (fun Y : Matrix d d ℝ => NormedSpace.exp Y) 0 :=
      hasStrictFDerivAt_matrix_exp_zero.continuousAt
    have hc : ContinuousAt (fun m : M => fun ℓ => NormedSpace.exp ((ι m).1 ℓ)) 0 :=
      continuousAt_pi.2 fun ℓ => ContinuousAt.comp_of_eq (f := fun m : M => (ι m).1 ℓ) hexp
        ((continuous_apply ℓ).comp (continuous_fst.comp ι.continuous)).continuousAt
        (by simp only [map_zero, Prod.fst_zero, Pi.zero_apply])
    refine hc.preimage_mem_nhds ?_
    have h1 : (fun ℓ => NormedSpace.exp ((ι (0 : M)).1 ℓ))
        = (1 : Fin (L + 1) → Matrix d d ℝ) := by
      funext ℓ
      simp only [map_zero, Prod.fst_zero, Pi.zero_apply, NormedSpace.exp_zero, Pi.one_apply]
    rw [h1]
    exact hVn
  -- likewise for the changes of basis inside the heads
  have hhead : ∀ g : M → ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ, Continuous g → g 0 = 0 →
      (fun m : M => fun ℓ i => NormedSpace.exp (g m ℓ i)) ⁻¹' W ∈ 𝓝 (0 : M) := by
    intro g hg hg0
    have hc : ContinuousAt (fun m : M => fun ℓ i => NormedSpace.exp (g m ℓ i)) 0 :=
      continuousAt_pi.2 fun ℓ => continuousAt_pi.2 fun i =>
        ContinuousAt.comp_of_eq (f := fun m : M => g m ℓ i)
          (hasStrictFDerivAt_matrix_exp_zero (d := dh ℓ)).continuousAt
          ((continuous_apply i).comp ((continuous_apply ℓ).comp hg)).continuousAt
          (by simp only [hg0, Pi.zero_apply])
    refine hc.preimage_mem_nhds ?_
    have h1 : (fun ℓ (i : H ℓ) => NormedSpace.exp (g 0 ℓ i))
        = (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) := by
      funext ℓ i
      simp only [hg0, Pi.zero_apply, NormedSpace.exp_zero, Pi.one_apply]
    rw [h1]
    exact hWn
  have hW1 := hhead (fun m => (ι m).2.1) (continuous_fst.comp (continuous_snd.comp ι.continuous))
    (by simp only [map_zero, Prod.snd_zero, Prod.fst_zero])
  have hW2 := hhead (fun m => (ι m).2.2) (continuous_snd.comp (continuous_snd.comp ι.continuous))
    (by simp only [map_zero, Prod.snd_zero])
  -- the orbit fills the level set near `θ.toPos K b`, among the parameters with the kernel
  obtain ⟨U, hU, hUV⟩ := exists_mem_orbit_of_eval_eq (Arch.attentionPos sees χ H dh K b) S
    (fun ℓ => analyticOnNhd_f_attentionPos sees χ H dh K b ℓ) hχ (θ.toPos K b) hΦ hΦ0 hinj'
    hconst hfd _ (inter_mem hV' (inter_mem hW1 hW2))
  -- pull the neighborhood back along the continuous map `toPos`
  have hU' : P ⁻¹' U ∈ 𝓝 θ := P.continuous.continuousAt.preimage_mem_nhds (by rw [hP]; exact hU)
  refine ⟨P ⁻¹' U, hU', fun θ' hθ' heq => ?_⟩
  obtain ⟨m, ⟨hmV, hmW1, hmW2⟩, hmθ⟩ := hUV (θ'.toPos K b) hθ' heq
  refine ⟨m, hmV, hmW1, hmW2, ?_⟩
  -- `toPos` is injective
  have h2 : (cobExpHeads θ (ι m)).toPos K b = θ'.toPos K b := hmθ
  have h3 := congrArg (Params.ofPos (K := K) (b := b)) h2
  rw [Params.ofPos_toPos, Params.ofPos_toPos] at h3
  exact h3.symm

/-- **From the equality condition to local identifiability, attention blocks with a position
kernel, without normalization, at one parameter:** if `E` has rank `d`, the query and value
matrices of every head have rank `d_h`, every matrix that commutes with `R ℓ` commutes with
`K ℓ t' s'` whenever `t'` sees `s'`, and `fd(θ) = P − d² − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`, then
every `θ'` near `θ` with the same function is `θ` after changes of basis inside the heads, near
the identity, with the one of the queries and keys commuting with `R ℓ`, and the change of
basis by one invertible `G` near the identity at all hidden states. -/
theorem exists_cob_heads_of_eval_eq_residual_attentionPos
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hE : θ.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    (hfd : funDim (Arch.attentionPos sees id H dh K b) 1 (θ.toPos K b)
        + (Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut)) :
    ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ, eval (Arch.attentionPos sees id H dh K b) 1 (θ'.toPos K b) x
        = eval (Arch.attentionPos sees id H dh K b) 1 (θ.toPos K b) x) →
        ∃ (G : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          (G : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = ((θ.headsQK Kq).headsVO Kv).cob (fun _ => G) (fun _ => G) := by
  intro V hVn W hWn
  -- the embedding `(m, Γ, Γ') ↦ (fun _ => m, Γ, Γ')` with `Γ ℓ i ∈ C(R ℓ)`: the same matrix at
  -- every hidden state
  let ι : (Matrix d d ℝ × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)) →L[ℝ] (Fin (L + 1) → Matrix d d ℝ)
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :=
    (ContinuousLinearMap.pi fun _ : Fin (L + 1) =>
      ContinuousLinearMap.fst ℝ (Matrix d d ℝ) _).prod
      (((commIncl_lip R).prodMap (ContinuousLinearMap.id ℝ _)).comp
        (ContinuousLinearMap.snd ℝ _ _))
  -- they form a space of dimension `d² + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`
  have hdimM : Module.finrank ℝ (Matrix d d ℝ × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ))
      = Fintype.card d ^ 2 + ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
    rw [Module.finrank_prod, finrank_heads_lip, Module.finrank_matrix, Module.finrank_self,
      mul_one, sq]
  -- the derivative `(m, Γ, Γ') ↦ cobDir θ (fun _ => m) + headDirQK θ Γ + headDirVO θ Γ'` is
  -- injective: the `E` component `E m` gives `m`, then the heads give `Γ` and `Γ'`
  have hinj : Function.Injective fun p : Matrix d d ℝ × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) =>
      cobDir θ (ι p).1 + headDirQK θ (ι p).2.1 + headDirVO θ (ι p).2.2 := by
    rintro ⟨m, Γ, Γ'⟩ ⟨m', Δ, Δ'⟩ h
    have h' : cobDir θ (fun _ => m) + headDirQK θ (commIncl_lip R Γ) + headDirVO θ Γ'
        = cobDir θ (fun _ => m') + headDirQK θ (commIncl_lip R Δ) + headDirVO θ Δ' := h
    have h0 : θ.E * m = θ.E * m' := by
      have hE0 := congrArg Params.E h'
      change θ.E * m + 0 + 0 = θ.E * m' + 0 + 0 at hE0
      simpa only [add_zero] using hE0
    obtain rfl : m = m' := cancel_left_of_rank_lip θ.E hE h0
    rw [add_assoc, add_assoc] at h'
    obtain ⟨h1, rfl⟩ := headDir_injective_lip θ hQ hV (add_left_cancel h')
    obtain rfl := commIncl_injective_lip R h1
    rfl
  -- the changes of basis inside the heads (the one of the queries and keys commutes with the
  -- kernel) and then one change of basis at all hidden states preserve the function
  have hpres : ∀ (p : Matrix d d ℝ × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)) (x : Matrix T dIn ℝ),
      eval (Arch.attentionPos sees id H dh K b) 1 ((cobExpHeads θ (ι p)).toPos K b) x
        = eval (Arch.attentionPos sees id H dh K b) 1 (θ.toPos K b) x := by
    intro p x
    have h1 : cobExpHeads θ (ι p)
        = ((θ.headsQK fun ℓ i => expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)).headsVO
            fun ℓ i => expGL (p.2.2 ℓ i)).cob (fun _ => expGL p.1) (fun _ => expGL p.1) := rfl
    rw [h1, cob_toPos_lip]
    exact (eval_cob_residual _ x rfl _).trans
      ((eval_headsVO_toPos K b (θ.headsQK _) _ 1 x).trans
        (eval_headsQK_toPos K b θ _ (fun ℓ i t s hts =>
          hcomm ℓ _ (expGL_comm_lip (p.2.1 ℓ i).2) t s hts) 1 x))
  -- `V` is a neighborhood of `1` in the matrices, so the families with first member in `V` form
  -- a neighborhood of `1`
  have hV0 : (fun Y : Fin (L + 1) → Matrix d d ℝ => Y 0) ⁻¹' V
      ∈ 𝓝 (1 : Fin (L + 1) → Matrix d d ℝ) :=
    (continuous_apply (0 : Fin (L + 1))).continuousAt.preimage_mem_nhds hVn
  -- the orbit fills the level set near `θ`
  obtain ⟨U, hU, hUV⟩ := exists_cobExpHeads_of_eval_eq_lip K b analyticOnNhd_id 1 θ ι hinj
    (by rw [hdimM]; exact hfd) hpres _ hV0 W hWn
  refine ⟨U, hU, fun θ' hθ' heq => ?_⟩
  -- `G = exp m`, `Kq_{ℓ,i} = exp Γ_{ℓ,i}` (it commutes with `R ℓ`), `Kv_{ℓ,i} = exp Γ'_{ℓ,i}`
  obtain ⟨p, hpV, hpW1, hpW2, rfl⟩ := hUV θ' hθ' heq
  exact ⟨expGL p.1, fun ℓ i => expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ),
    fun ℓ i => expGL (p.2.2 ℓ i), hpV, hpW1, hpW2,
    fun ℓ i => expGL_comm_lip (p.2.1 ℓ i).2, rfl⟩

/-- Helper (the private `ae_rank_E_lia` of `Dimension/LocalIdentifiabilityAttention.lean`): at
generic parameters `E` has rank `d`, when `d_in ≥ d`. -/
private theorem ae_rank_E_lip {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, θ.E.rank = Fintype.card d := by
  -- `d` rows `ρ` of `E`, invertible at generic parameters
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hdIn
  filter_upwards [ae_isUnit_det_submatrix μ] with θ hθ
  have h1 : (θ.E.submatrix ρ id).rank = Fintype.card d :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (hθ.2.2.1 ρ))
  have h2 := Matrix.rank_submatrix_le θ.E ρ id
  have h3 := Matrix.rank_le_card_width θ.E
  omega

/-- **Theorem 2 of the note, local identifiability, attention blocks with a position kernel,
without normalization:** under the hypotheses of `ae_funDim_attentionPos_residual`, at
almost every parameter `θ`, every `θ'` near `θ` with the same function is `θ` after changes of
basis inside the heads, near the identity, with the one of the queries and keys commuting with
`R ℓ`, and the change of basis by one invertible `G` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPos_residual [DecidableEq T]
    (μ : Measure (Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ, eval (Arch.attentionPos sees id H dh K b) 1 (θ'.toPos K b) x
        = eval (Arch.attentionPos sees id H dh K b) 1 (θ.toPos K b) x) →
        ∃ (G : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          (G : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = ((θ.headsQK Kq).headsVO Kv).cob (fun _ => G) (fun _ => G) := by
  -- the continuous linear equivalence `toPos` maps `μ` to an additive Haar measure, so the
  -- equality `fd = P - d² - s_R` holds at `θ.toPos K b` for almost every `θ`
  let e : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut
      ≃L[ℝ] Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut :=
    (Params.posEquiv K b).toContinuousLinearEquiv
  have hfd := ae_of_ae_map e.continuous.measurable.aemeasurable
    (ae_funDim_attentionPos_residual K b (μ.map e) hd hdIn hdOut hdh hdh0 t s₁ s₂ h1 h2 htt ht1
      ht2 R hR hK1 hK2 hcomm)
  -- at generic parameters `E` has rank `d` and the query and value matrices have rank `d_h`
  filter_upwards [ae_rank_E_lip μ hdIn, ae_rank_QV_uba μ hdh, hfd] with θ hE hQV hθ
  -- the pointwise statement at `θ`
  exact exists_cob_heads_of_eval_eq_residual_attentionPos K b R hcomm θ hE hQV.1 hQV.2 hθ


/-- **From the equality condition to local identifiability, attention blocks with a position
kernel, under pre-RMSNorm with `ε > 0`, at one parameter:** if `E` has rank `d`, the query and value
matrices of every head have rank `d_h`, every matrix that commutes with `R ℓ` commutes with
`K ℓ t' s'` whenever `t'` sees `s'`, and `fd(θ) = P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`, then
every `θ'` near `θ` with the same function is `θ` after changes of basis inside the heads, near
the identity, with the one of the queries and keys commuting with `R ℓ`, and the change of
basis by one orthogonal `Q` near the identity at all hidden states. -/
theorem exists_cob_heads_of_eval_eq_residual_attentionPos_rmsNorm (hε : 0 < ε)
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ)
    (θ : Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut)
    (hE : θ.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    (hfd : funDim (Arch.attentionPos sees (rmsNorm ε) H dh K b) 1 (θ.toPos K b)
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut)) :
    ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ, eval (Arch.attentionPos sees (rmsNorm ε) H dh K b) 1 (θ'.toPos K b) x
        = eval (Arch.attentionPos sees (rmsNorm ε) H dh K b) 1 (θ.toPos K b) x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = ((θ.headsQK Kq).headsVO Kv).cob (fun _ => Q) (fun _ => Q) := by
  intro V hVn W hWn
  -- the embedding `(m, Γ, Γ') ↦ (fun _ => m, Γ, Γ')` of the antisymmetric `m` and of the
  -- `Γ ℓ i ∈ C(R ℓ)`: the same matrix at every hidden state
  let ι : (antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)) →L[ℝ] (Fin (L + 1) → Matrix d d ℝ)
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :=
    (ContinuousLinearMap.pi fun _ : Fin (L + 1) =>
      (antisymmetric d).subtypeL.comp (ContinuousLinearMap.fst ℝ (antisymmetric d) _)).prod
      (((commIncl_lip R).prodMap (ContinuousLinearMap.id ℝ _)).comp
        (ContinuousLinearMap.snd ℝ _ _))
  -- they form a space of dimension `d (d - 1) / 2 + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`
  have hdimM : Module.finrank ℝ (antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ))
      = Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
    rw [Module.finrank_prod, finrank_heads_lip, finrank_antisymmetric]
  -- the derivative `(m, Γ, Γ') ↦ cobDir θ (fun _ => m) + headDirQK θ Γ + headDirVO θ Γ'` is
  -- injective: the `E` component `E m` gives `m`, then the heads give `Γ` and `Γ'`
  have hinj : Function.Injective fun p : antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) =>
      cobDir θ (ι p).1 + headDirQK θ (ι p).2.1 + headDirVO θ (ι p).2.2 := by
    rintro ⟨m, Γ, Γ'⟩ ⟨m', Δ, Δ'⟩ h
    have h' : cobDir θ (fun _ => (m : Matrix d d ℝ)) + headDirQK θ (commIncl_lip R Γ)
          + headDirVO θ Γ'
        = cobDir θ (fun _ => (m' : Matrix d d ℝ)) + headDirQK θ (commIncl_lip R Δ)
          + headDirVO θ Δ' := h
    have h0 : θ.E * (m : Matrix d d ℝ) = θ.E * (m' : Matrix d d ℝ) := by
      have hE0 := congrArg Params.E h'
      change θ.E * (m : Matrix d d ℝ) + 0 + 0 = θ.E * (m' : Matrix d d ℝ) + 0 + 0 at hE0
      simpa only [add_zero] using hE0
    have hm : (m : Matrix d d ℝ) = m' := cancel_left_of_rank_lip θ.E hE h0
    rw [hm, add_assoc, add_assoc] at h'
    obtain ⟨h1, rfl⟩ := headDir_injective_lip θ hQ hV (add_left_cancel h')
    obtain rfl := commIncl_injective_lip R h1
    rw [Subtype.ext hm]
  -- the change of basis `exp m`, `m` antisymmetric, is orthogonal
  have horth : ∀ m : antisymmetric d,
      ((expGL (m : Matrix d d ℝ) : GL d ℝ) : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ :=
    fun m => exp_mem_orthogonalGroup_of_transpose_eq_neg m.2
  -- the changes of basis inside the heads (the one of the queries and keys commutes with the
  -- kernel) and then one orthogonal change of basis at all hidden states preserve the function
  have hpres : ∀ (p : antisymmetric d × (∀ ℓ, H ℓ → commutant (R ℓ))
      × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)) (x : Matrix T dIn ℝ),
      eval (Arch.attentionPos sees (rmsNorm ε) H dh K b) 1 ((cobExpHeads θ (ι p)).toPos K b) x
        = eval (Arch.attentionPos sees (rmsNorm ε) H dh K b) 1 (θ.toPos K b) x := by
    intro p x
    have h1 : cobExpHeads θ (ι p)
        = ((θ.headsQK fun ℓ i => expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)).headsVO
            fun ℓ i => expGL (p.2.2 ℓ i)).cob (fun _ => expGL (p.1 : Matrix d d ℝ))
            (fun _ => expGL (p.1 : Matrix d d ℝ)) := rfl
    rw [h1, cob_toPos_lip]
    exact (eval_cob_residual_rmsNorm _ x ε rfl _ (horth p.1)).trans
      ((eval_headsVO_toPos K b (θ.headsQK _) _ 1 x).trans
        (eval_headsQK_toPos K b θ _ (fun ℓ i t s hts =>
          hcomm ℓ _ (expGL_comm_lip (p.2.1 ℓ i).2) t s hts) 1 x))
  -- `V` is a neighborhood of `1` in the matrices, so the families with first member in `V` form
  -- a neighborhood of `1`
  have hV0 : (fun Y : Fin (L + 1) → Matrix d d ℝ => Y 0) ⁻¹' V
      ∈ 𝓝 (1 : Fin (L + 1) → Matrix d d ℝ) :=
    (continuous_apply (0 : Fin (L + 1))).continuousAt.preimage_mem_nhds hVn
  -- the orbit fills the level set near `θ`
  obtain ⟨U, hU, hUV⟩ := exists_cobExpHeads_of_eval_eq_lip K b (analyticOnNhd_rmsNorm hε) 1 θ ι
    hinj (by rw [hdimM]; exact hfd) hpres _ hV0 W hWn
  refine ⟨U, hU, fun θ' hθ' heq => ?_⟩
  -- `Q = exp m`, `Kq_{ℓ,i} = exp Γ_{ℓ,i}` (it commutes with `R ℓ`), `Kv_{ℓ,i} = exp Γ'_{ℓ,i}`
  obtain ⟨p, hpV, hpW1, hpW2, rfl⟩ := hUV θ' hθ' heq
  exact ⟨expGL (p.1 : Matrix d d ℝ), fun ℓ i => expGL (p.2.1 ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ),
    fun ℓ i => expGL (p.2.2 ℓ i), horth p.1, hpV, hpW1, hpW2,
    fun ℓ i => expGL_comm_lip (p.2.1 ℓ i).2, rfl⟩

/-- **Theorem 2 of the note, local identifiability, attention blocks with a position kernel, under
pre-RMSNorm with `ε > 0`:** under the hypotheses of `ae_funDim_attentionPos_residual_rmsNorm`, at
almost every parameter `θ`, every `θ'` near `θ` with the same function is `θ` after changes of
basis inside the heads, near the identity, with the one of the queries and keys commuting with `R
ℓ`, and the change of basis by one orthogonal `Q` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionPos_residual_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (μ : Measure (Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ, eval (Arch.attentionPos sees (rmsNorm ε) H dh K b) 1 (θ'.toPos K b) x
        = eval (Arch.attentionPos sees (rmsNorm ε) H dh K b) 1 (θ.toPos K b) x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = ((θ.headsQK Kq).headsVO Kv).cob (fun _ => Q) (fun _ => Q) := by
  -- the continuous linear equivalence `toPos` maps `μ` to an additive Haar measure, so the
  -- equality `fd = P - d(d-1)/2 - s_R` holds at `θ.toPos K b` for almost every `θ`
  let e : Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut
      ≃L[ℝ] Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut :=
    (Params.posEquiv K b).toContinuousLinearEquiv
  have hfd := ae_of_ae_map e.continuous.measurable.aemeasurable
    (ae_funDim_attentionPos_residual_rmsNorm K b hε (μ.map e) hd hdIn hdOut hdh hdh0 t s₁ s₂ h1
      h2 htt ht1 ht2 R hR hK1 hK2 hcomm)
  -- at generic parameters `E` has rank `d` and the query and value matrices have rank `d_h`
  filter_upwards [ae_rank_E_lip μ hdIn, ae_rank_QV_uba μ hdh, hfd] with θ hE hQV hθ
  -- the pointwise statement at `θ`
  exact exists_cob_heads_of_eval_eq_residual_attentionPos_rmsNorm K b hε R hcomm θ hE hQV.1
    hQV.2 hθ

end Skips

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

/-! ### Rotary embeddings with orthogonal matrices -/

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] {ε : ℝ}

/-- **Theorem 2 of the note, local identifiability, rotary embeddings, without normalization:**
`L` attention blocks with rotary embeddings (an orthogonal `R ℓ` in block `ℓ`, positions `pos`)
and any position bias. If token `t` sees itself, a token one position before it and a token two
positions before it, then at almost every parameter `θ` of the residual network, every `θ'`
near `θ` with the same function is `θ` after changes of basis inside the heads, near the
identity, with the one of the queries and keys commuting with the rotation, and the change of
basis by one invertible `G` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionRotary_residual [DecidableEq T]
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = 1) (pos : T → ℕ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure (Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    (hp1 : pos t = pos s₁ + 1) (hp2 : pos t = pos s₂ + 2) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPos sees id H dh (fun ℓ => rotKernel (R ℓ) pos) b) 1
          (θ'.toPos (fun ℓ => rotKernel (R ℓ) pos) b) x
        = eval (Arch.attentionPos sees id H dh (fun ℓ => rotKernel (R ℓ) pos) b) 1
          (θ.toPos (fun ℓ => rotKernel (R ℓ) pos) b) x) →
        ∃ (G : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          (G : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = ((θ.headsQK Kq).headsVO Kv).cob (fun _ => G) (fun _ => G) := by
  -- every `R ℓ` is invertible: `R ℓ * (R ℓ)ᵀ = 1`
  have hdet : ∀ ℓ, IsUnit (R ℓ).det := fun ℓ => Matrix.isUnit_det_of_right_inverse (hR ℓ)
  -- `s₁`, `s₂` lie one and two positions before `t`, so they differ from `t`
  have h1 : s₁ ≠ t := by rintro rfl; omega
  have h2 : s₂ ≠ t := by rintro rfl; omega
  -- the kernel of block `ℓ` at `(t, s₁)` is `R ℓ`, at `(t, s₂)` it is `R ℓ * R ℓ`
  have hK1 : ∀ ℓ, rotKernel (R ℓ) pos t s₁ = R ℓ := fun ℓ =>
    (rotKernel_eq_pow (R ℓ) (hR ℓ) pos t s₁ 1 hp1).trans (pow_one _)
  have hK2 : ∀ ℓ, rotKernel (R ℓ) pos t s₂ = R ℓ * R ℓ := fun ℓ =>
    (rotKernel_eq_pow (R ℓ) (hR ℓ) pos t s₂ 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R ℓ` commutes with every kernel of block `ℓ`
  have hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (R ℓ) pos t' s' = rotKernel (R ℓ) pos t' s' * Γ :=
    fun ℓ Γ hΓ t' s' _ => commute_rotKernel (R ℓ) (hR ℓ) Γ hΓ pos t' s'
  -- the statement for a position kernel
  exact ae_exists_cob_heads_of_eval_eq_attentionPos_residual (fun ℓ => rotKernel (R ℓ) pos) b μ
    hd hdIn hdOut hdh hdh0 t s₁ s₂ h1 h2 htt ht1 ht2 R hdet hK1 hK2 hcomm

/-- **Theorem 2 of the note, local identifiability, rotary embeddings, under pre-RMSNorm with `ε >
0`:** `L` attention blocks with rotary embeddings (an orthogonal `R ℓ` in block `ℓ`, positions
`pos`) and any position bias. If token `t` sees itself, a token one position before it and a token
two positions before it, then at almost every parameter `θ` of the residual network, every `θ'`
near `θ` with the same function is `θ` after changes of basis inside the heads, near the identity,
with the one of the queries and keys commuting with the rotation, and the change of basis by one
orthogonal `Q` near the identity at all hidden states. -/
theorem ae_exists_cob_heads_of_eval_eq_attentionRotary_residual_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, R ℓ * (R ℓ)ᵀ = 1) (pos : T → ℕ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (μ : Measure (Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    (hp1 : pos t = pos s₁ + 1) (hp2 : pos t = pos s₂ + 2) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPos sees (rmsNorm ε) H dh (fun ℓ => rotKernel (R ℓ) pos) b) 1
          (θ'.toPos (fun ℓ => rotKernel (R ℓ) pos) b) x
        = eval (Arch.attentionPos sees (rmsNorm ε) H dh (fun ℓ => rotKernel (R ℓ) pos) b) 1
          (θ.toPos (fun ℓ => rotKernel (R ℓ) pos) b) x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ θ' = ((θ.headsQK Kq).headsVO Kv).cob (fun _ => Q) (fun _ => Q) := by
  -- every `R ℓ` is invertible: `R ℓ * (R ℓ)ᵀ = 1`
  have hdet : ∀ ℓ, IsUnit (R ℓ).det := fun ℓ => Matrix.isUnit_det_of_right_inverse (hR ℓ)
  -- `s₁`, `s₂` lie one and two positions before `t`, so they differ from `t`
  have h1 : s₁ ≠ t := by rintro rfl; omega
  have h2 : s₂ ≠ t := by rintro rfl; omega
  -- the kernel of block `ℓ` at `(t, s₁)` is `R ℓ`, at `(t, s₂)` it is `R ℓ * R ℓ`
  have hK1 : ∀ ℓ, rotKernel (R ℓ) pos t s₁ = R ℓ := fun ℓ =>
    (rotKernel_eq_pow (R ℓ) (hR ℓ) pos t s₁ 1 hp1).trans (pow_one _)
  have hK2 : ∀ ℓ, rotKernel (R ℓ) pos t s₂ = R ℓ * R ℓ := fun ℓ =>
    (rotKernel_eq_pow (R ℓ) (hR ℓ) pos t s₂ 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R ℓ` commutes with every kernel of block `ℓ`
  have hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (R ℓ) pos t' s' = rotKernel (R ℓ) pos t' s' * Γ :=
    fun ℓ Γ hΓ t' s' _ => commute_rotKernel (R ℓ) (hR ℓ) Γ hΓ pos t' s'
  -- the statement for a position kernel
  exact ae_exists_cob_heads_of_eval_eq_attentionPos_residual_rmsNorm
    (fun ℓ => rotKernel (R ℓ) pos) b hε μ hd hdIn hdOut hdh hdh0 t s₁ s₂ h1 h2 htt ht1 ht2 R hdet
    hK1 hK2 hcomm

end Skips
