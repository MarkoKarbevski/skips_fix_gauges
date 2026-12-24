import SkipsLean.PositionDepth.MixedOrbit
import SkipsLean.PositionDepth.MixedTheorem
import SkipsLean.Dimension.OrbitNetwork
import SkipsLean.Dimension.LocalIdentifiability

/-!
# Local identifiability of networks that mix all kinds of block

Paper (dimension paper), Corollary 5.3 (Local identifiability): "Without normalization or under
pre-RMSNorm with `ε > 0`, for the networks of Theorem 5.2, let `θ` be generic parameters. Every
`θ'` near `θ` with the same function is obtained from `θ` by matrices `G_0, …, G_L ∈ 𝒢` close to
the identity, one per hidden state, as in Proposition 3.1, by a rescaling of the value of each
hidden unit of a SwiGLU or GeGLU block, close to `1`, and by changes of basis inside the attention
heads, close to the identity."

It is stated for the networks of Theorem D.1 (`PositionDepth/MixedSpec.lean`): all kinds of block in
any order, each attention block with its own mask, position kernel and position bias. "Close to the
identity" means: for every `ρ > 0` there is a neighborhood of `θ` in which the matrices and numbers
can be chosen closer to the identity than `ρ`, in every entry.
-/

namespace Skips

open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Elementwise Topology

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Nonempty T] [Fintype d]
  [DecidableEq d] [Fintype dIn] [Fintype dOut]
variable {ε : ℝ} {κ : Fin L → PosBlockSpec T}

/-! ### Helpers: the blocks are real-analytic and their writes have at least `d` rows -/

omit [Nonempty T] in
/-- Helper: the map of every kind of block is real-analytic. -/
private theorem analyticOnNhd_f_mxi (s : PosBlockSpec T) : AnalyticOnNhd ℝ s.f Set.univ := by
  -- the named architectures with one block, and with `d = Unit` (not used by the map of a block)
  cases s with
  | attention sees H dh K b R =>
    exact analyticOnNhd_f_attentionPos (d := Unit) sees id (fun _ : Fin 1 => H) (fun _ => dh)
      (fun _ => K) (fun _ => b) 0
  | tanh hid =>
    exact analyticOnNhd_f_mlp (d := Unit) (χ := id) (hid := fun _ : Fin 1 => hid)
      analyticOnNhd_tanh 0
  | gelu hid =>
    exact analyticOnNhd_f_mlp (d := Unit) (χ := id) (hid := fun _ : Fin 1 => hid)
      analyticOnNhd_gelu 0
  | swiglu hid =>
    exact analyticOnNhd_f_gated (d := Unit) (χ := id) (hid := fun _ : Fin 1 => hid)
      analyticOnNhd_silu 0
  | geglu hid =>
    exact analyticOnNhd_f_gated (d := Unit) (χ := id) (hid := fun _ : Fin 1 => hid)
      analyticOnNhd_gelu 0

omit [Fintype T] [Nonempty T] [DecidableEq d] in
/-- Helper: a wide block has a write with at least `d` rows. -/
private theorem card_le_w_mxi (s : PosBlockSpec T) (h : s.Wide d) :
    Fintype.card d ≤ Fintype.card s.w := by
  cases s with
  | attention sees H dh K b R =>
    have h1 : Fintype.card (PosBlockSpec.attention sees H dh K b R).w
        = Fintype.card H * Fintype.card dh :=
      Fintype.card_prod H dh
    rw [h1]
    exact h.2
  | tanh hid => exact h
  | gelu hid => exact h
  | swiglu hid => exact h
  | geglu hid => exact h

omit [Fintype T] [Nonempty T] [DecidableEq d] [Fintype dOut] in
/-- Helper: two parameters with the same `E`, the same `D` and the same output of every block on
every hidden state compute the same function (induction along the hidden states). -/
private theorem eval_eq_of_blocks_mxi {A : Arch T d L} (θ₁ θ₂ : Params A dIn dOut)
    (hE : θ₂.E = θ₁.E) (hD : θ₂.D = θ₁.D)
    (hb : ∀ ℓ (n : Matrix T d ℝ),
      A.f ℓ (n * θ₂.read ℓ) * θ₂.write ℓ = A.f ℓ (n * θ₁.read ℓ) * θ₁.write ℓ)
    (S : Fin L → Matrix d d ℝ) (x : Matrix T dIn ℝ) : eval A S θ₂ x = eval A S θ₁ x := by
  have hh : ∀ ℓ : Fin (L + 1), hidden A S θ₂ x ℓ = hidden A S θ₁ x ℓ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rw [hidden_zero, hidden_zero, hE]
    | succ ℓ ih => rw [hidden_succ, hidden_succ, ih, hb]
  rw [eval, eval, hh, hD]

/-! ### Helpers: the derivative of the family of symmetries -/

/-- Helper: matrix multiplication as a continuous bilinear map. -/
private noncomputable def mulB_mxi (m n p : Type*) [Fintype m] [Fintype n] [Fintype p] :
    Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
        Matrix.mul_add (fun c a b => Matrix.mul_smul a c b))

/-- Helper: the product rule for matrix-valued maps, strict form, with the value of the
derivative, `(f g)' v = f' v g + f g' v`. -/
private theorem hasStrictFDerivAt_mul_mxi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] {f : E → Matrix m n ℝ}
    {g : E → Matrix n p ℝ} {f' : E →L[ℝ] Matrix m n ℝ} {g' : E →L[ℝ] Matrix n p ℝ} {y : E}
    (hf : HasStrictFDerivAt f f' y) (hg : HasStrictFDerivAt g g' y) :
    ∃ h' : E →L[ℝ] Matrix m p ℝ, HasStrictFDerivAt (fun z => f z * g z) h' y ∧
      ∀ v, h' v = f' v * g y + f y * g' v := by
  -- the derivative of the bilinear map `(a, b) ↦ a b` along `(f, g)`
  have h := (mulB_mxi m n p).hasStrictFDerivAt_of_bilinear hf hg
  refine ⟨_, h, fun v => ?_⟩
  show f y * g' v + f' v * g y = _
  exact add_comm _ _

/-- Helper: `exp` along a continuous linear map `g` has the derivative `g` at `0`. -/
private theorem hasStrictFDerivAt_exp_mxi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E →L[ℝ] Matrix d d ℝ) : HasStrictFDerivAt (fun p => NormedSpace.exp (g p)) g 0 := by
  have hg : HasStrictFDerivAt (fun Y : Matrix d d ℝ => NormedSpace.exp Y)
      (ContinuousLinearMap.id ℝ (Matrix d d ℝ)) (g 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_matrix_exp_zero
  have hc := hg.comp (0 : E) g.hasStrictFDerivAt
  exact hc

omit [Fintype T] [Nonempty T] in
/-- Helper: **the derivative of a family of parameters `p ↦ (E, R(p), W(p), D).cob (exp g(p))
(exp g(p))` through `θ`,** for a linear map `g` into the families of matrices: its `E` component is
`E g(v)_0`, the read of block `ℓ` is `-g(v)_{ℓ-1} W_read^ℓ + R'_ℓ v`, the write `W'_ℓ v + W_write^ℓ
g(v)_ℓ`. -/
private theorem hasStrictFDerivAt_family_mxi {A : Arch T d L} (θ : Params A dIn dOut)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E →L[ℝ] (Fin (L + 1) → Matrix d d ℝ))
    {R : ∀ ℓ, E → Matrix d (A.r ℓ) ℝ} {W : ∀ ℓ, E → Matrix (A.w ℓ) d ℝ}
    {R' : ∀ ℓ, E →L[ℝ] Matrix d (A.r ℓ) ℝ} {W' : ∀ ℓ, E →L[ℝ] Matrix (A.w ℓ) d ℝ}
    (hR : ∀ ℓ, HasStrictFDerivAt (R ℓ) (R' ℓ) 0) (hW : ∀ ℓ, HasStrictFDerivAt (W ℓ) (W' ℓ) 0)
    (hR0 : ∀ ℓ, R ℓ 0 = θ.read ℓ) (hW0 : ∀ ℓ, W ℓ 0 = θ.write ℓ) :
    ∃ Φ' : E →L[ℝ] Params A dIn dOut,
      HasStrictFDerivAt
        (fun p => cobExp (A := A) ⟨θ.E, fun ℓ => R ℓ p, fun ℓ => W ℓ p, θ.D⟩ (g p)) Φ' 0 ∧
      ∀ v, (Φ' v).E = θ.E * g v 0 ∧
        (∀ ℓ, (Φ' v).read ℓ = -(g v ℓ.castSucc) * θ.read ℓ + R' ℓ v) ∧
        ∀ ℓ, (Φ' v).write ℓ = W' ℓ v + θ.write ℓ * g v ℓ.succ := by
  -- the matrix of hidden state `ℓ`, and its negative
  let π : Fin (L + 1) → E →L[ℝ] Matrix d d ℝ := fun ℓ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (L + 1) => Matrix d d ℝ) ℓ).comp g
  have h1 := fun ℓ => hasStrictFDerivAt_exp_mxi (π ℓ)
  have h2 := fun ℓ => hasStrictFDerivAt_exp_mxi (-π ℓ)
  have e1 : ∀ ℓ, NormedSpace.exp ((π ℓ) 0) = 1 := fun ℓ => by
    rw [map_zero, NormedSpace.exp_zero]
  have e2 : ∀ ℓ, NormedSpace.exp ((-π ℓ) 0) = 1 := fun ℓ => by
    rw [map_zero, NormedSpace.exp_zero]
  -- the four components, by the product rule
  obtain ⟨DE, hE, hEv⟩ := hasStrictFDerivAt_mul_mxi (hasStrictFDerivAt_const θ.E (0 : E)) (h1 0)
  choose DR hDR hDRv using fun ℓ : Fin L => hasStrictFDerivAt_mul_mxi (h2 ℓ.castSucc) (hR ℓ)
  choose DW hDW hDWv using fun ℓ : Fin L => hasStrictFDerivAt_mul_mxi (hW ℓ) (h1 ℓ.succ)
  obtain ⟨DD, hD, -⟩ :=
    hasStrictFDerivAt_mul_mxi (h2 (Fin.last L)) (hasStrictFDerivAt_const θ.D (0 : E))
  -- the tuple of the components, hence the map into `Params`
  have key :=
    hE.prodMk ((hasStrictFDerivAt_pi.2 hDR).prodMk ((hasStrictFDerivAt_pi.2 hDW).prodMk hD))
  let e := (Params.linearEquivProd (A := A) (dIn := dIn) (dOut := dOut)).toContinuousLinearEquiv
  have hc := e.symm.hasStrictFDerivAt.comp (0 : E) key
  refine ⟨_, hc, fun v => ⟨?_, fun ℓ => ?_, fun ℓ => ?_⟩⟩
  · refine (hEv v).trans ?_
    show (0 : Matrix dIn d ℝ) * _ + θ.E * g v 0 = _
    rw [Matrix.zero_mul, zero_add]
  · refine (hDRv ℓ v).trans ?_
    rw [e2, hR0, Matrix.one_mul]
    rfl
  · refine (hDWv ℓ v).trans ?_
    rw [e1, hW0, Matrix.mul_one]
    rfl

/-- Helper: a matrix `M` of rank equal to its number of columns cancels on the left,
`M X = 0 → X = 0` (its kernel is `0` by rank–nullity). -/
private theorem eq_zero_of_rank_mxi {m n k : Type*} [Fintype n] (M : Matrix m n ℝ)
    (hM : M.rank = Fintype.card n) {X : Matrix n k ℝ} (h : M * X = 0) : X = 0 := by
  -- `v ↦ M v` is injective: `rank M + dim ker M = card n`
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at this
    rw [Matrix.rank] at hM
    omega
  -- column by column
  ext i j
  have hcol : M.mulVecLin (fun l => X l j) = M.mulVecLin 0 := by
    rw [map_zero]
    funext p
    have := congrFun (congrFun h p) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  exact congrFun (hinj hcol) i

/-! ### The argument common to the two cases -/

omit [Nonempty T] in
/-- Helper: **the argument common to the two cases,** at one parameter `θ`: let `χ` be
real-analytic, `E` and the writes of rank `d`, `o_ℓ` a smooth family of the symmetries inside block
`ℓ`, and `ι₀` an injective linear map from a space `N` into the families of `L + 1` matrices whose
changes of basis `exp (ι₀ n)` preserve the function. If `fd(θ) + dim N + ∑ s_ℓ = P`, then every `θ'`
near `θ` with the same function is the image of `θ` under maps inside the blocks and a change of
basis `exp (ι₀ n)`, all closer to the identity than `ρ`. The derivative of this family of symmetries
at the identity is injective: `E` gives `(ι₀ n)_0 = 0`, then, block by block, the read gives
`y_ℓ = 0` and the write gives `(ι₀ n)_ℓ = 0`. -/
private theorem exists_orbit_mxi {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hχ : AnalyticOnNhd ℝ χ Set.univ) (hc : ∀ ℓ, (κ ℓ).Commutes)
    (θ : Params (Arch.ofPosBlocks (d := d) χ κ) dIn dOut)
    (hE : θ.E.rank = Fintype.card d) (hw : ∀ ℓ, (θ.write ℓ).rank = Fintype.card d)
    (o : ∀ ℓ, (κ ℓ).Orbit (θ.read ℓ) (θ.write ℓ))
    {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (ι₀ : N →L[ℝ] (Fin (L + 1) → Matrix d d ℝ)) (hι₀ : Function.Injective ι₀)
    (hfd : funDim (Arch.ofPosBlocks χ κ) 0 θ + (Module.finrank ℝ N + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (Params (Arch.ofPosBlocks (d := d) χ κ) dIn dOut))
    (hpres : ∀ (n : N) (η : Params (Arch.ofPosBlocks (d := d) χ κ) dIn dOut) (x : Matrix T dIn ℝ),
      eval (Arch.ofPosBlocks χ κ) 0
        (η.cob (fun ℓ => expGL (ι₀ n ℓ)) (fun ℓ => expGL (ι₀ n ℓ))) x
        = eval (Arch.ofPosBlocks χ κ) 0 η x)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ, eval (Arch.ofPosBlocks χ κ) 0 θ' x
        = eval (Arch.ofPosBlocks χ κ) 0 θ x) →
      ∃ (n : N) (R : ∀ ℓ, Matrix d (κ ℓ).r ℝ) (W : ∀ ℓ, Matrix (κ ℓ).w d ℝ),
        (∀ ℓ, ‖NormedSpace.exp (ι₀ n ℓ) - 1‖ < ρ) ∧
        (∀ ℓ, (κ ℓ).InsideNear ρ (θ.read ℓ) (θ.write ℓ) (R ℓ) (W ℓ)) ∧
        θ' = Params.cob (A := Arch.ofPosBlocks χ κ) ⟨θ.E, R, W, θ.D⟩
          (fun ℓ => expGL (ι₀ n ℓ)) (fun ℓ => expGL (ι₀ n ℓ)) := by
  -- the coordinates `n` and `y_ℓ` of `p = (n, y)`
  let πN : (N × ∀ ℓ, Fin (κ ℓ).sym → ℝ) →L[ℝ] N := ContinuousLinearMap.fst ℝ _ _
  let πY : ∀ ℓ, (N × ∀ ℓ, Fin (κ ℓ).sym → ℝ) →L[ℝ] (Fin (κ ℓ).sym → ℝ) := fun ℓ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => Fin (κ ℓ).sym → ℝ) ℓ).comp
      (ContinuousLinearMap.snd ℝ _ _)
  -- the reads and the writes `φ_ℓ(y_ℓ)` are strictly differentiable at `0`
  have hφ : ∀ ℓ, HasStrictFDerivAt (fun p => (o ℓ).φ (πY ℓ p)) ((o ℓ).φ'.comp (πY ℓ)) 0 := by
    intro ℓ
    have h : HasStrictFDerivAt (o ℓ).φ (o ℓ).φ' (πY ℓ 0) := by
      rw [map_zero]
      exact (o ℓ).deriv
    exact h.comp (0 : N × ∀ ℓ, Fin (κ ℓ).sym → ℝ) (πY ℓ).hasStrictFDerivAt
  have hφ0 : ∀ ℓ, (o ℓ).φ (πY ℓ 0) = (θ.read ℓ, θ.write ℓ) := fun ℓ => by
    rw [map_zero]
    exact (o ℓ).zero
  -- the family of the symmetries, and its derivative
  obtain ⟨Φ', hΦ, hΦv⟩ := hasStrictFDerivAt_family_mxi θ (ι₀.comp πN)
    (R := fun ℓ p => ((o ℓ).φ (πY ℓ p)).1) (W := fun ℓ p => ((o ℓ).φ (πY ℓ p)).2)
    (fun ℓ => (hφ ℓ).fst) (fun ℓ => (hφ ℓ).snd)
    (fun ℓ => congrArg Prod.fst (hφ0 ℓ)) (fun ℓ => congrArg Prod.snd (hφ0 ℓ))
  -- it passes through `θ`
  have hΦ0 : cobExp (A := Arch.ofPosBlocks χ κ) ⟨θ.E, fun ℓ => ((o ℓ).φ (πY ℓ 0)).1,
      fun ℓ => ((o ℓ).φ (πY ℓ 0)).2, θ.D⟩ ((ι₀.comp πN) 0) = θ := by
    rw [map_zero, cobExp_zero]
    exact Params.ext' rfl (fun ℓ => congrArg Prod.fst (hφ0 ℓ))
      (fun ℓ => congrArg Prod.snd (hφ0 ℓ)) rfl
  -- the derivative is injective
  have hinj : Function.Injective Φ' := by
    refine (injective_iff_map_eq_zero Φ').2 fun v hv => ?_
    obtain ⟨hvE, hvR, hvW⟩ := hΦv v
    rw [hv] at hvE hvR hvW
    -- if `(ι₀ n)_{ℓ-1} = 0`, the read of block `ℓ` gives `y_ℓ = 0`
    have hy : ∀ ℓ : Fin L, ι₀ v.1 ℓ.castSucc = 0 → v.2 ℓ = 0 := by
      intro ℓ h0
      have h1 : (0 : Matrix d (κ ℓ).r ℝ)
          = -(ι₀ v.1 ℓ.castSucc) * θ.read ℓ + ((o ℓ).φ' (v.2 ℓ)).1 := hvR ℓ
      rw [h0, neg_zero, Matrix.zero_mul, zero_add] at h1
      exact (o ℓ).injective _ h1.symm
    -- block by block, `(ι₀ n)_ℓ = 0`
    have hn : ∀ ℓ, ι₀ v.1 ℓ = 0 := by
      intro ℓ
      induction ℓ using Fin.induction with
      | zero => exact eq_zero_of_rank_mxi θ.E hE hvE.symm
      | succ ℓ ih =>
        have h1 : (0 : Matrix (κ ℓ).w d ℝ)
            = ((o ℓ).φ' (v.2 ℓ)).2 + θ.write ℓ * ι₀ v.1 ℓ.succ := hvW ℓ
        rw [hy ℓ ih, map_zero, Prod.snd_zero, zero_add] at h1
        exact eq_zero_of_rank_mxi (θ.write ℓ) (hw ℓ) h1.symm
    refine Prod.ext (hι₀ ?_) (funext fun ℓ => hy ℓ (hn _))
    rw [Prod.fst_zero, map_zero]
    exact funext hn
  -- near `0` the maps inside the blocks are near the identity
  have hnear : ∀ ρ' : ℝ, 0 < ρ' → ∀ᶠ p in 𝓝 (0 : N × ∀ ℓ, Fin (κ ℓ).sym → ℝ), ∀ ℓ,
      (κ ℓ).InsideNear ρ' (θ.read ℓ) (θ.write ℓ) ((o ℓ).φ (πY ℓ p)).1 ((o ℓ).φ (πY ℓ p)).2 := by
    intro ρ' hρ'
    refine eventually_all.2 fun ℓ => ?_
    have h : Tendsto (πY ℓ) (𝓝 0) (𝓝 0) := by
      have h' := (πY ℓ).continuous.tendsto 0
      rwa [map_zero] at h'
    exact h.eventually ((o ℓ).near ρ' hρ')
  -- and so are the changes of basis `exp (ι₀ n)`
  have hexp : ∀ᶠ p in 𝓝 (0 : N × ∀ ℓ, Fin (κ ℓ).sym → ℝ), ∀ ℓ,
      ‖NormedSpace.exp (ι₀ p.1 ℓ) - 1‖ < ρ := by
    refine eventually_all.2 fun ℓ => ?_
    have h1 : ContinuousAt (fun p : N × ∀ ℓ, Fin (κ ℓ).sym → ℝ =>
        NormedSpace.exp (ι₀ p.1 ℓ)) 0 :=
      (hasStrictFDerivAt_exp_mxi ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (L + 1) => Matrix d d ℝ) ℓ).comp (ι₀.comp πN))).continuousAt
    have h2 : ContinuousAt (fun p : N × ∀ ℓ, Fin (κ ℓ).sym → ℝ =>
        ‖NormedSpace.exp (ι₀ p.1 ℓ) - 1‖) 0 := (h1.sub continuousAt_const).norm
    refine h2.eventually_lt continuousAt_const ?_
    simpa only [Prod.fst_zero, map_zero, Pi.zero_apply, NormedSpace.exp_zero, sub_self,
      norm_zero] using hρ
  -- the symmetries keep the function
  have hconst : ∀ᶠ p in 𝓝 (0 : N × ∀ ℓ, Fin (κ ℓ).sym → ℝ), ∀ x : Matrix T dIn ℝ,
      eval (Arch.ofPosBlocks χ κ) 0 (cobExp (A := Arch.ofPosBlocks χ κ)
        ⟨θ.E, fun ℓ => ((o ℓ).φ (πY ℓ p)).1, fun ℓ => ((o ℓ).φ (πY ℓ p)).2, θ.D⟩
        ((ι₀.comp πN) p)) x = eval (Arch.ofPosBlocks χ κ) 0 θ x := by
    filter_upwards [hnear 1 one_pos] with p hp x
    -- every block keeps its map
    have hb : ∀ ℓ (n : Matrix T d ℝ), (κ ℓ).f (n * ((o ℓ).φ (πY ℓ p)).1) * ((o ℓ).φ (πY ℓ p)).2
        = (κ ℓ).f (n * θ.read ℓ) * θ.write ℓ := fun ℓ n => (hp ℓ).f_mul_write (hc ℓ) n
    have h1 := eval_eq_of_blocks_mxi (A := Arch.ofPosBlocks χ κ) θ
      ⟨θ.E, fun ℓ => ((o ℓ).φ (πY ℓ p)).1, fun ℓ => ((o ℓ).φ (πY ℓ p)).2, θ.D⟩ rfl rfl hb 0 x
    exact (hpres p.1 _ x).trans h1
  -- the pairs `(n, y)` form a space of dimension `dim N + ∑ s_ℓ`
  have hdim : Module.finrank ℝ (N × ∀ ℓ, Fin (κ ℓ).sym → ℝ)
      = Module.finrank ℝ N + ∑ ℓ, (κ ℓ).sym := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hfd' : funDim (Arch.ofPosBlocks χ κ) 0 θ
      + Module.finrank ℝ (N × ∀ ℓ, Fin (κ ℓ).sym → ℝ)
      = Module.finrank ℝ (Params (Arch.ofPosBlocks (d := d) χ κ) dIn dOut) := by
    rw [hdim]
    exact hfd
  -- the family fills the level set near `θ`
  have hfill := exists_mem_orbit_of_eval_eq (Arch.ofPosBlocks χ κ) 0
    (fun ℓ => analyticOnNhd_f_mxi (κ ℓ)) hχ θ hΦ hΦ0 hinj hconst hfd'
  obtain ⟨U, hU, hUV⟩ := hfill _ (hexp.and (hnear ρ hρ))
  refine ⟨U, hU, fun θ' hθ' heq => ?_⟩
  obtain ⟨p, ⟨hp1, hp2⟩, hpθ⟩ := hUV θ' hθ' heq
  exact ⟨p.1, fun ℓ => ((o ℓ).φ (πY ℓ p)).1, fun ℓ => ((o ℓ).φ (πY ℓ p)).2, hp1, hp2, hpθ.symm⟩

/-- **Corollary 5.3 without normalization:** the changes of basis at the hidden states are by
invertible matrices. -/
theorem ae_exists_cob_of_eval_eq_ofPosBlocks (hκ : ∀ ℓ, (κ ℓ).Wide d) (ht : ∀ ℓ, (κ ℓ).Tokens)
    (μ : Measure (Params (Arch.ofPosBlocks (d := d) id κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∀ᵐ θ ∂μ, ∀ ρ : ℝ, 0 < ρ → ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ, eval (Arch.ofPosBlocks id κ) 0 θ' x
        = eval (Arch.ofPosBlocks id κ) 0 θ x) →
      ∃ (G : Fin (L + 1) → GL d ℝ) (R : ∀ ℓ, Matrix d (κ ℓ).r ℝ) (W : ∀ ℓ, Matrix (κ ℓ).w d ℝ),
        (∀ ℓ, ‖(G ℓ : Matrix d d ℝ) - 1‖ < ρ) ∧
        (∀ ℓ, (κ ℓ).InsideNear ρ (θ.read ℓ) (θ.write ℓ) (R ℓ) (W ℓ)) ∧
        θ' = Params.cob (A := Arch.ofPosBlocks id κ) ⟨θ.E, R, W, θ.D⟩ G G := by
  -- the families of `L + 1` matrices `d × d` form a space of dimension `(L + 1) d²`
  have hdim : Module.finrank ℝ (Fin (L + 1) → Matrix d d ℝ) = (L + 1) * Fintype.card d ^ 2 := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_matrix, Module.finrank_self, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]
  filter_upwards [ae_rank_E_write μ hdIn fun ℓ => card_le_w_mxi (κ ℓ) (hκ ℓ),
    ae_nonempty_orbit (by omega) hκ μ, ae_funDim_ofPosBlocks hκ ht μ hd hdIn hdOut]
    with θ hθ ho hfd ρ hρ
  -- the changes of basis `exp m_ℓ` for all families `m` of matrices
  obtain ⟨U, hU, hUV⟩ := exists_orbit_mxi analyticOnNhd_id (fun ℓ => (ht ℓ).commutes) θ hθ.1 hθ.2
    (fun ℓ => (ho ℓ).some) (ContinuousLinearMap.id ℝ (Fin (L + 1) → Matrix d d ℝ))
    (fun _ _ h => h) (by rw [hdim]; exact hfd)
    (fun _ η x => eval_cob_skipless (A := Arch.ofPosBlocks id κ) η _ x rfl) ρ hρ
  refine ⟨U, hU, fun θ' hθ' heq => ?_⟩
  obtain ⟨m, R, W, hm, hRW, h⟩ := hUV θ' hθ' heq
  exact ⟨fun ℓ => expGL (m ℓ), R, W, hm, hRW, h⟩

/-- **Corollary 5.3 under pre-RMSNorm with `ε > 0`:** the changes of basis at the hidden states are
by orthogonal matrices. -/
theorem ae_exists_cob_of_eval_eq_ofPosBlocks_rmsNorm (hε : 0 < ε) (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (ht : ∀ ℓ, (κ ℓ).Tokens)
    (μ : Measure (Params (Arch.ofPosBlocks (d := d) (rmsNorm ε) κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∀ᵐ θ ∂μ, ∀ ρ : ℝ, 0 < ρ → ∃ U ∈ 𝓝 θ, ∀ θ' ∈ U,
      (∀ x : Matrix T dIn ℝ, eval (Arch.ofPosBlocks (rmsNorm ε) κ) 0 θ' x
        = eval (Arch.ofPosBlocks (rmsNorm ε) κ) 0 θ x) →
      ∃ (Q : Fin (L + 1) → GL d ℝ) (R : ∀ ℓ, Matrix d (κ ℓ).r ℝ) (W : ∀ ℓ, Matrix (κ ℓ).w d ℝ),
        (∀ ℓ, (Q ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) ∧
        (∀ ℓ, ‖(Q ℓ : Matrix d d ℝ) - 1‖ < ρ) ∧
        (∀ ℓ, (κ ℓ).InsideNear ρ (θ.read ℓ) (θ.write ℓ) (R ℓ) (W ℓ)) ∧
        θ' = Params.cob (A := Arch.ofPosBlocks (rmsNorm ε) κ) ⟨θ.E, R, W, θ.D⟩ Q Q := by
  -- the families of `L + 1` antisymmetric matrices, inside all the families of matrices
  let ι₀ : (Fin (L + 1) → antisymmetric d) →L[ℝ] (Fin (L + 1) → Matrix d d ℝ) :=
    ContinuousLinearMap.pi fun ℓ =>
      (antisymmetric d).subtypeL.comp (ContinuousLinearMap.proj ℓ)
  have hι₀ : Function.Injective ι₀ := fun a b h => funext fun ℓ => Subtype.ext (congrFun h ℓ)
  -- they form a space of dimension `(L + 1) d (d - 1) / 2`
  have hdim : Module.finrank ℝ (Fin (L + 1) → antisymmetric d)
      = (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) := by
    rw [Module.finrank_pi_fintype, finrank_antisymmetric, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  -- the changes of basis `exp a_ℓ`, `a_ℓ` antisymmetric, are orthogonal
  have horth : ∀ (a : Fin (L + 1) → antisymmetric d) ℓ,
      ((expGL (ι₀ a ℓ) : GL d ℝ) : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ :=
    fun a ℓ => exp_mem_orthogonalGroup_of_transpose_eq_neg (a ℓ).2
  filter_upwards [ae_rank_E_write μ hdIn fun ℓ => card_le_w_mxi (κ ℓ) (hκ ℓ),
    ae_nonempty_orbit (by omega) hκ μ, ae_funDim_ofPosBlocks_rmsNorm hε hκ ht μ hd hdIn hdOut]
    with θ hθ ho hfd ρ hρ
  obtain ⟨U, hU, hUV⟩ := exists_orbit_mxi (analyticOnNhd_rmsNorm hε) (fun ℓ => (ht ℓ).commutes)
    θ hθ.1 hθ.2 (fun ℓ => (ho ℓ).some) ι₀ hι₀ (by rw [hdim]; exact hfd)
    (fun a η x => eval_cob_rmsNorm (A := Arch.ofPosBlocks (rmsNorm ε) κ) η x ε rfl _ (horth a))
    ρ hρ
  refine ⟨U, hU, fun θ' hθ' heq => ?_⟩
  obtain ⟨a, R, W, ha, hRW, h⟩ := hUV θ' hθ' heq
  exact ⟨fun ℓ => expGL (ι₀ a ℓ), R, W, horth a, ha, hRW, h⟩

end Skips
