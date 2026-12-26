import HyperLatent.Consequences

/-!
# Theorems 2, 4 and 5 with the widths and the counts of the paper

The theorems of `HyperLatent/Main.lean` are for layers with any position kernel, for masks that may
differ between the layers, and for index types in the place of widths. Here are the same theorems
for the layers of the paper: all widths are numbers, the tokens are `0, …, T - 1`, all attention and
MLA layers have the same mask, and the scope, the layer symmetries and the numbers of parameters are
written out. To read these statements it is enough to know the definitions of the networks
(`residualFam`, `staticFam`, `dsFam`, `mhcFam`), of the layers (`HyperLatent/Layers/Kinds.lean`) and
of the functional dimension `Skips.funDimOf`.

* `PaperLayer`: the layers "MLA, attention, `tanh`, GELU, SwiGLU or GeGLU" with their widths.
* `PaperLayer.InScope`: the scope of Appendix A.
* `PaperLayer.sym`: the *layer symmetries*; `PaperLayer.params`: the number of parameters.
* `funDim_residual_none`, `funDim_residual_rms`: Theorem 2.
* `funDim_static_none`, `funDim_static_rms`: Theorem 4; `funDim_doublyStochastic_none`,
  `funDim_doublyStochastic_rms`: its last sentence, for the connections of `dsRegion`.
* `funDim_mhc`: Theorem 5.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-- Helper: a comparison of widths as one of the numbers of indices. -/
private theorem card_fin_le {k m : ℕ} (h : k ≤ m) :
    Fintype.card (Fin k) ≤ Fintype.card (Fin m) := by
  rwa [Fintype.card_fin, Fintype.card_fin]

/-- Helper: a lower bound on a width as one on the number of indices. -/
private theorem card_fin_le' {k m : ℕ} (h : k ≤ m) : k ≤ Fintype.card (Fin m) := by
  rwa [Fintype.card_fin]

/-- **The layers of Theorem 2,** with their widths. A rotation turns `p` pairs of coordinates by the
angles `ϑ`, so its width is `2 p`. -/
inductive PaperLayer : Type
  /-- Attention with `H` heads of width `d_h`, without rotary embeddings. -/
  | attention (H dh : ℕ)
  /-- Attention with `H` heads of width `d_h = 2 p` and with rotary embeddings. -/
  | rotary (H p : ℕ) (ϑ : Fin p → ℝ)
  /-- A `tanh` layer with `m` hidden units. -/
  | tanh (m : ℕ)
  /-- A GELU layer with `m` hidden units. -/
  | gelu (m : ℕ)
  /-- A SwiGLU layer with `m` hidden units. -/
  | swiglu (m : ℕ)
  /-- A GeGLU layer with `m` hidden units. -/
  | geglu (m : ℕ)
  /-- MLA with `H` heads of width `d_h`, latents of the widths `d_c` and `d_c'` with the
  normalizations `ν` and `ν'` (RMSNorm or none), and rotary parts of width `d_R = 2 p`. -/
  | mla (H dh dc dc' p : ℕ) (ϑ : Fin p → ℝ) (ν ν' : Normalization)
  /-- MLA without query compression, with one latent. -/
  | mlaDirect (H dh dc p : ℕ) (ϑ : Fin p → ℝ) (ν : Normalization)

namespace PaperLayer

variable {T : ℕ}

/-- The position of a token. -/
def pos (t : Fin T) : ℤ := ((t : ℕ) : ℤ)

/-- The layer on `T` tokens with the mask `sees`, as a kind of `HyperLatent/Layers/Kinds.lean`. -/
noncomputable def kind (sees : Fin T → Fin T → Prop) [DecidableRel sees] :
    PaperLayer → LayerKind (Fin T)
  | attention H dh => .plainAttention sees (Fin H) (Fin dh)
  | rotary H p ϑ => .rotaryAttention sees (Fin H) (Fin p) ϑ pos
  | tanh m => .tanh (Fin m)
  | gelu m => .gelu (Fin m)
  | swiglu m => .swiglu (Fin m)
  | geglu m => .geglu (Fin m)
  | mla H dh dc dc' p ϑ ν ν' =>
      .latentAttention sees (Fin H) (Fin dh) (Fin dc) (Fin dc') (Fin p) ϑ pos ν ν'
  | mlaDirect H dh dc p ϑ ν =>
      .directLatentAttention sees (Fin H) (Fin dh) (Fin dc) (Fin p) ϑ pos ν

/-- **The layer symmetries.** Section 2, (F3): "`2 d_h²` for an attention head of width `d_h`, or
`d_h² + d_h` with rotary embeddings, and `1` for a hidden unit of a SwiGLU or GeGLU layer." For MLA
they are the numbers of Proposition 1: `ν.dim d_c` is `d_c²` for a latent without normalization and
`d_c (d_c - 1)/2` for a latent with RMSNorm. -/
def sym : PaperLayer → ℕ
  | attention H dh => H * (2 * dh ^ 2)
  | rotary H p _ => H * ((2 * p) ^ 2 + 2 * p)
  | tanh _ => 0
  | gelu _ => 0
  | swiglu m => m
  | geglu m => m
  | mla H dh dc dc' p _ ν ν' => ν.dim dc + ν'.dim dc' + 2 * H * dh ^ 2 + 2 * p
  | mlaDirect H dh dc p _ ν => ν.dim dc + 2 * H * dh ^ 2 + 2 * p

/-- **The number of parameters of a layer** in a network of width `d`: the number of the entries of
its matrices. -/
def params (d : ℕ) : PaperLayer → ℕ
  | attention H dh => H * (4 * d * dh)
  | rotary H p _ => H * (4 * d * (2 * p))
  | tanh m => 2 * d * m
  | gelu m => 2 * d * m
  | swiglu m => 3 * d * m
  | geglu m => 3 * d * m
  | mla H dh dc dc' p _ _ _ => d * (dc + dc' + 2 * p)
      + H * (dc' * dh + 2 * (dc * dh) + dc' * (2 * p) + dh * d)
  | mlaDirect H dh dc p _ _ => d * (dc + 2 * p)
      + H * (d * dh + 2 * (dc * dh) + d * (2 * p) + dh * d)

/-- The token `t` attends to itself and to the two tokens before it. -/
def SeesTwo (sees : Fin T → Fin T → Prop) (t : Fin T) : Prop :=
  sees t t ∧ (∃ s : Fin T, (s : ℕ) + 1 = t ∧ sees t s) ∧ ∃ s : Fin T, (s : ℕ) + 2 = t ∧ sees t s

/-- **The scope of Appendix A** for a layer in a network of width `d`: an MLP layer has at least `d`
hidden units. "The heads of an attention or MLA layer satisfy `d_h ≤ d ≤ H d_h`." The token `t`
"attends to itself and to another token, and with rotary embeddings and in MLA to itself and to the
two tokens before it. Every rotation `𝓡` turns disjoint pairs of coordinates by distinct angles in
`(0, π)` […]." The widths of MLA satisfy `d_h ≤ min(d_c, d_c')`, `2 ≤ d_R ≤ d_c' ≤ d`,
`d_c + d_R ≤ d`, with `d_c' = d` without query compression. -/
def InScope (d : ℕ) (sees : Fin T → Fin T → Prop) (t : Fin T) : PaperLayer → Prop
  | attention H dh => dh ≤ d ∧ d ≤ H * dh ∧ sees t t ∧ ∃ s, s ≠ t ∧ sees t s
  | rotary H p ϑ => 2 * p ≤ d ∧ d ≤ H * (2 * p) ∧ Angles ϑ ∧ SeesTwo sees t
  | tanh m => d ≤ m
  | gelu m => d ≤ m
  | swiglu m => d ≤ m
  | geglu m => d ≤ m
  | mla H dh dc dc' p ϑ ν ν' => dh ≤ d ∧ d ≤ H * dh ∧ dh ≤ min dc dc' ∧ 2 ≤ 2 * p ∧ 2 * p ≤ dc'
      ∧ dc' ≤ d ∧ dc + 2 * p ≤ d ∧ ν.Pos ∧ ν'.Pos ∧ Angles ϑ ∧ SeesTwo sees t
  | mlaDirect H dh dc p ϑ ν => dh ≤ d ∧ d ≤ H * dh ∧ dh ≤ dc ∧ 2 ≤ 2 * p ∧ dc + 2 * p ≤ d
      ∧ ν.Pos ∧ Angles ϑ ∧ SeesTwo sees t

/-! ### The general theorems apply -/

variable {sees : Fin T → Fin T → Prop} [DecidableRel sees] {t : Fin T} {d : ℕ}

omit [DecidableRel sees] in
/-- The two tokens before `t` in the form of `HyperLatent/Layers/Rotary.lean`. -/
theorem SeesTwo.seesTwoBefore (h : SeesTwo sees t) : SeesTwoBefore sees pos t := by
  obtain ⟨h0, ⟨s, hs, h1⟩, s', hs', h2⟩ := h
  refine ⟨h0, ⟨s, ?_, h1⟩, s', ?_, h2⟩ <;> simp only [pos] <;> omega

/-- The scope written out is the scope of `HyperLatent/Layers/Kinds.lean`. -/
theorem InScope.scope {κ : PaperLayer} (h : κ.InScope d sees t) (hd : 2 ≤ d) :
    (κ.kind sees).Scope (Fin d) t := by
  have hd' : 2 ≤ Fintype.card (Fin d) := card_fin_le' hd
  cases κ with
  | attention H dh =>
    exact LayerKind.scope_plainAttention hd' (by simpa using h.1) (by simpa using h.2.1) h.2.2.1
      h.2.2.2
  | rotary H p ϑ =>
    exact LayerKind.scope_rotaryAttention hd' (by simpa using h.1) (by simpa using h.2.1)
      h.2.2.2.seesTwoBefore
  | tanh m => exact card_fin_le h
  | gelu m => exact card_fin_le h
  | swiglu m => exact card_fin_le h
  | geglu m => exact card_fin_le h
  | mla H dh dc dc' p ϑ ν ν' =>
    obtain ⟨-, h1, h2, h3, h4, h5, h6, hν, hν', hϑ, ht⟩ := h
    exact LayerKind.scope_latentAttention hϑ (by simpa using h2.trans (min_le_left _ _))
      (by simpa using h2.trans (min_le_right _ _)) (by simpa using h3) (by simpa using h4)
      (by simpa using h5) (by simpa using h6) (by simpa using h1) hν hν' ht.seesTwoBefore
  | mlaDirect H dh dc p ϑ ν =>
    obtain ⟨-, h1, h2, h3, h6, hν, hϑ, ht⟩ := h
    exact LayerKind.scope_directLatentAttention hϑ (by simpa using h2) (by simpa using h3)
      (by simpa using h6) (by simpa using h1) hν ht.seesTwoBefore

/-- The layer symmetries written out are those of `HyperLatent/Layers/Kinds.lean`. -/
theorem InScope.sym_kind {κ : PaperLayer} (h : κ.InScope d sees t) :
    (κ.kind sees).sym = κ.sym := by
  cases κ with
  | attention H dh =>
    exact LayerKind.sym_plainAttention.trans (by simp only [sym, Fintype.card_fin])
  | rotary H p ϑ =>
    refine (LayerKind.sym_rotaryAttention h.2.2.1).trans ?_
    simp only [sym, Fintype.card_fin, Nat.add_comm]
  | tanh m => rfl
  | gelu m => rfl
  | swiglu m => exact Fintype.card_fin m
  | geglu m => exact Fintype.card_fin m
  | mla H dh dc dc' p ϑ ν ν' =>
    exact (LayerKind.sym_latentAttention h.2.2.2.2.2.2.2.2.2.1).trans
      (by simp only [sym, Fintype.card_fin])
  | mlaDirect H dh dc p ϑ ν =>
    exact (LayerKind.sym_directLatentAttention h.2.2.2.2.2.2.1).trans
      (by simp only [sym, Fintype.card_fin])

/-- The number of parameters of a layer is the dimension of the space of its weights. -/
theorem finrank_wt (κ : PaperLayer) (d : ℕ) :
    Module.finrank ℝ ((κ.kind sees).spec (Fin d)).Wt = κ.params d := by
  cases κ with
  | attention H dh =>
    show Module.finrank ℝ (((Fin H → Matrix (Fin d) (Fin dh) ℝ)
      × (Fin H → Matrix (Fin d) (Fin dh) ℝ) × (Fin H → Matrix (Fin d) (Fin dh) ℝ))
      × Matrix (Fin H × Fin dh) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_matrix,
      Module.finrank_self, Fintype.card_fin, Fintype.card_prod, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, params]
    ring
  | rotary H p ϑ =>
    show Module.finrank ℝ (((Fin H → Matrix (Fin d) (Fin p × Fin 2) ℝ)
      × (Fin H → Matrix (Fin d) (Fin p × Fin 2) ℝ) × (Fin H → Matrix (Fin d) (Fin p × Fin 2) ℝ))
      × Matrix (Fin H × (Fin p × Fin 2)) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_matrix,
      Module.finrank_self, Fintype.card_fin, Fintype.card_prod, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, params]
    ring
  | tanh m =>
    show Module.finrank ℝ (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin,
      mul_one, params]
    ring
  | gelu m =>
    show Module.finrank ℝ (Matrix (Fin d) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin,
      mul_one, params]
    ring
  | swiglu m =>
    show Module.finrank ℝ ((Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ)
      × Matrix (Fin m) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin,
      mul_one, params]
    ring
  | geglu m =>
    show Module.finrank ℝ ((Matrix (Fin d) (Fin m) ℝ × Matrix (Fin d) (Fin m) ℝ)
      × Matrix (Fin m) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin,
      mul_one, params]
    ring
  | mla H dh dc dc' p ϑ ν ν' =>
    show Module.finrank ℝ (MlaIn (Fin d) (Fin H) (Fin dh) (Fin dc) (Fin dc') (Fin p × Fin 2)
      × Matrix (Fin H × Fin dh) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_matrix,
      Module.finrank_self, Fintype.card_fin, Fintype.card_prod, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, params]
    ring
  | mlaDirect H dh dc p ϑ ν =>
    show Module.finrank ℝ (DirectIn (Fin d) (Fin H) (Fin dh) (Fin dc) (Fin p × Fin 2)
      × Matrix (Fin H × Fin dh) (Fin d) ℝ) = _
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_matrix,
      Module.finrank_self, Fintype.card_fin, Fintype.card_prod, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, params]
    ring

end PaperLayer

/-! ### The numbers of parameters of the networks -/

section Count

variable {T d dIn dOut n L : ℕ} (sees : Fin T → Fin T → Prop) [DecidableRel sees]
  (κ : Fin L → PaperLayer)

/-- The layers of a network of width `d` on `T` tokens with the mask `sees`. -/
noncomputable abbrev paperSpec (d : ℕ) : Fin L → LayerSpec (Fin T) (Fin d) :=
  fun ℓ => ((κ ℓ).kind sees).spec (Fin d)

/-- The parameters of a network are the entries of `E`, its middle part and the entries of `D`. -/
theorem finrank_netParams (Mid : Type) [NormedAddCommGroup Mid] [NormedSpace ℝ Mid]
    [FiniteDimensional ℝ Mid] :
    Module.finrank ℝ (NetParams (Fin d) (Fin dIn) (Fin dOut) Mid)
      = dIn * d + Module.finrank ℝ Mid + d * dOut := by
  show Module.finrank ℝ (Matrix (Fin dIn) (Fin d) ℝ × Mid × Matrix (Fin d) (Fin dOut) ℝ) = _
  simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin,
    mul_one, add_assoc]

/-- The weights of the layers. -/
theorem finrank_layerWts :
    Module.finrank ℝ (LayerWts (paperSpec sees κ d)) = ∑ ℓ, (κ ℓ).params d := by
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun ℓ _ => (κ ℓ).finrank_wt d

/-- The connections of static hyper-connections are `n² + 2n` numbers for every layer. -/
theorem finrank_staticConn : Module.finrank ℝ (StaticConn n L) = L * (n ^ 2 + 2 * n) := by
  show Module.finrank ℝ ((Fin L → Fin n → ℝ) × (Fin L → Matrix (Fin n) (Fin n) ℝ)
    × (Fin L → Fin n → ℝ)) = _
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  ring

/-- The connection parameters of a layer of mHC: "each logit is an affine function of `ĥ_{ℓ-1}` with
`n d + 1` coefficients", and there are `n² + 2n` logits and three scales. -/
theorem finrank_gateIn : Module.finrank ℝ (GateIn n (Fin d))
    = (n ^ 2 + 2 * n) * (n * d + 1) + 3 := by
  show Module.finrank ℝ ((Matrix (Fin n × Fin d) (Fin n) ℝ × (Fin n → ℝ) × ℝ)
    × (Matrix (Fin n × Fin d) (Fin n) ℝ × (Fin n → ℝ) × ℝ)
    × (Matrix (Fin n × Fin d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ)) = _
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, Fintype.card_prod, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]
  ring

end Count

/-! ### Theorem 2 -/

section Theorems

variable {T d dIn dOut n L : ℕ} {sees : Fin T → Fin T → Prop} [DecidableRel sees]
  {κ : Fin L → PaperLayer} {t : Fin T}

/-- Helper: the sum of the layer symmetries. -/
private theorem sum_sym_kind (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) :
    ∑ ℓ, ((κ ℓ).kind sees).sym = ∑ ℓ, (κ ℓ).sym :=
  Finset.sum_congr rfl fun ℓ _ => (hκ ℓ).sym_kind

/-- **Theorem 2 without normalization.** "For almost all weights, its functional dimension is
`Params - d² - layer symmetries` without normalization […]." The right side is `Params`, the number
of parameters. -/
theorem funDim_residual_none (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (paperSpec sees κ d) .none) θ + d ^ 2 + ∑ ℓ, (κ ℓ).sym
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  filter_upwards [functionalDimension_residual (fun ℓ => (κ ℓ).kind sees) .none
    (fun _ => trivial) (card_fin_le' hd) (card_fin_le hIn) (card_fin_le hOut) t
    (fun ℓ => (hκ ℓ).scope hd) μ] with θ h
  have h1 : Skips.funDimOf (residualFam (paperSpec sees κ d) .none) θ
      + (Fintype.card (Fin d) ^ 2 + ∑ ℓ, ((κ ℓ).kind sees).sym)
      = Module.finrank ℝ (NetParams (Fin d) (Fin dIn) (Fin dOut)
        (LayerWts (paperSpec sees κ d))) := h
  rw [finrank_netParams, finrank_layerWts, sum_sym_kind hκ, Fintype.card_fin] at h1
  omega

/-- **Theorem 2 under pre-RMSNorm.** "For almost all weights, its functional dimension is […]
`Params - d (d - 1)/2 - layer symmetries` under pre-RMSNorm." Every RMSNorm has its own constant:
`ε ℓ` on the hidden state `ℓ`, which the next layer or the readout reads. -/
theorem funDim_residual_rms {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hd : 2 ≤ d) (hIn : d ≤ dIn)
    (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope d sees t)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam (paperSpec sees κ d) (.rms ε)) θ + d * (d - 1) / 2
        + ∑ ℓ, (κ ℓ).sym
      = dIn * d + ∑ ℓ, (κ ℓ).params d + d * dOut := by
  filter_upwards [functionalDimension_residual (fun ℓ => (κ ℓ).kind sees) (.rms ε) hε
    (card_fin_le' hd) (card_fin_le hIn) (card_fin_le hOut) t (fun ℓ => (hκ ℓ).scope hd) μ] with θ h
  have h1 : Skips.funDimOf (residualFam (paperSpec sees κ d) (.rms ε)) θ
      + (Fintype.card (Fin d) * (Fintype.card (Fin d) - 1) / 2 + ∑ ℓ, ((κ ℓ).kind sees).sym)
      = Module.finrank ℝ (NetParams (Fin d) (Fin dIn) (Fin dOut)
        (LayerWts (paperSpec sees κ d))) := h
  rw [finrank_netParams, finrank_layerWts, sum_sym_kind hκ, Fintype.card_fin] at h1
  omega

/-! ### Theorem 4 -/

/-- **Theorem 4 without normalization.** "For almost all weights, static hyper-connections with `n`
streams raise the functional dimension of the residual network (1) with the same layers by
`e(n, L)`": `(n - 1)(2L - 2n + 1)` if `2n ≤ L + 1`, and `L (L - 1)/2` if `2n ≥ L + 1`. -/
theorem funDim_static_none (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      (LayerWts (paperSpec sees κ d) × StaticConn n L))) [μ.IsAddHaarMeasure]
    (μ' : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d))))
    [μ'.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᵐ θ' ∂μ', Skips.funDimOf (staticFam (paperSpec sees κ d) .none n) θ
      = Skips.funDimOf (residualFam (paperSpec sees κ d) .none) θ'
        + if 2 * n ≤ L + 1 then (n - 1) * (2 * L - 2 * n + 1) else L * (L - 1) / 2 :=
  functionalDimension_static_eq_add (fun ℓ => (κ ℓ).kind sees) .none (fun _ => trivial)
    (card_fin_le' hd) (card_fin_le hIn) (card_fin_le hOut) t (fun ℓ => (hκ ℓ).scope hd) hn hL μ μ'

/-- **Theorem 4 under pre-RMSNorm:** "by `e(n, L) + L`". -/
theorem funDim_static_rms {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hd : 2 ≤ d) (hIn : d ≤ dIn)
    (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      (LayerWts (paperSpec sees κ d) × StaticConn n L))) [μ.IsAddHaarMeasure]
    (μ' : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d))))
    [μ'.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᵐ θ' ∂μ', Skips.funDimOf (staticFam (paperSpec sees κ d) (.rms ε) n) θ
      = Skips.funDimOf (residualFam (paperSpec sees κ d) (.rms ε)) θ'
        + ((if 2 * n ≤ L + 1 then (n - 1) * (2 * L - 2 * n + 1) else L * (L - 1) / 2) + L) :=
  functionalDimension_static_eq_add (fun ℓ => (κ ℓ).kind sees) (.rms ε) hε (card_fin_le' hd)
    (card_fin_le hIn) (card_fin_le hOut) t (fun ℓ => (hκ ℓ).scope hd) hn hL μ μ'

/-- **The connections of the last sentence of Theorem 4,** in the space `DSConn n L` of the read
weights, the matrices `A_ℓ - 𝟏𝟏^⊤/n` with zero sums, and the write weights: "`A_ℓ` are doubly
stochastic matrices with positive entries, `a_ℓ ∈ (0, 1)^{1 × n}` and `b_ℓ ∈ (0, 2)^{n × 1}`". -/
def dsRegion (n L : ℕ) : Set (DSConn n L) :=
  {c | (∀ ℓ i, c.1 ℓ i ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ ℓ i j, 0 < (dsToStatic c).2.1 ℓ i j)
    ∧ ∀ ℓ i, c.2.2 ℓ i ∈ Set.Ioo (0 : ℝ) 2}

/-- These connections are an open set of the space `DSConn n L`, so what holds for almost all of its
points holds for almost all of them. -/
theorem isOpen_dsRegion (n L : ℕ) : IsOpen (dsRegion n L) := by
  have h1 : ∀ ℓ i, Continuous fun c : DSConn n L => c.1 ℓ i := fun ℓ i =>
    (continuous_apply i).comp ((continuous_apply ℓ).comp continuous_fst)
  have h2 : ∀ ℓ i j, Continuous fun c : DSConn n L => (dsToStatic c).2.1 ℓ i j := fun ℓ i j => by
    have h : Continuous fun c : DSConn n L => (c.2.1 ℓ : Matrix (Fin n) (Fin n) ℝ) :=
      continuous_subtype_val.comp ((continuous_apply ℓ).comp (continuous_fst.comp continuous_snd))
    exact continuous_const.add (h.matrix_elem i j)
  have h3 : ∀ ℓ i, Continuous fun c : DSConn n L => c.2.2 ℓ i := fun ℓ i =>
    (continuous_apply i).comp ((continuous_apply ℓ).comp (continuous_snd.comp continuous_snd))
  have o1 : IsOpen {c : DSConn n L | ∀ ℓ i, c.1 ℓ i ∈ Set.Ioo (0 : ℝ) 1} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun ℓ => isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (h1 ℓ i)
  have o2 : IsOpen {c : DSConn n L | ∀ ℓ i j, 0 < (dsToStatic c).2.1 ℓ i j} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun ℓ => isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (h2 ℓ i j)
  have o3 : IsOpen {c : DSConn n L | ∀ ℓ i, c.2.2 ℓ i ∈ Set.Ioo (0 : ℝ) 2} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun ℓ => isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (h3 ℓ i)
  exact o1.and (o2.and o3)

/-- It is not empty: `a_ℓ = (1/2, …, 1/2)`, `A_ℓ = 𝟏𝟏^⊤/n`, `b_ℓ = 𝟏`. -/
theorem dsRegion_nonempty (hn : 1 ≤ n) : (dsRegion n L).Nonempty := by
  refine ⟨(fun _ _ => 1 / 2, 0, fun _ _ => 1), fun _ _ => ⟨by norm_num, by norm_num⟩,
    fun ℓ i j => ?_, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  show 0 < (n : ℝ)⁻¹ + 0
  rw [add_zero]
  exact inv_pos.2 hn'

/-- **The points of `dsRegion n L` are the connections of the sentence:** the triples `(a, A, b)`
with doubly stochastic matrices `A_ℓ` with positive entries, `a_ℓ ∈ (0, 1)^n` and
`b_ℓ ∈ (0, 2)^n`. -/
theorem exists_dsRegion_iff (hn : 1 ≤ n) (c : StaticConn n L) :
    (∃ c' ∈ dsRegion n L, dsToStatic c' = c) ↔
      (∀ ℓ i, c.1 ℓ i ∈ Set.Ioo (0 : ℝ) 1)
        ∧ (∀ ℓ, c.2.1 ℓ ∈ doublyStochastic ℝ (Fin n) ∧ ∀ i j, 0 < c.2.1 ℓ i j)
        ∧ ∀ ℓ i, c.2.2 ℓ i ∈ Set.Ioo (0 : ℝ) 2 := by
  constructor
  · rintro ⟨c', ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨h1, fun ℓ => ⟨?_, h2 ℓ⟩, h3⟩
    exact mem_doublyStochastic.2 ⟨fun i j => (h2 ℓ i j).le, dsToStatic_mulVec_one hn c' ℓ,
      one_vecMul_dsToStatic hn c' ℓ⟩
  · rintro ⟨h1, h2, h3⟩
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    -- the matrix `𝟏𝟏^⊤/n` has rows and columns that add up to one
    have h4 : (Matrix.of fun _ _ => (n : ℝ)⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ 1 = 1 := by
      funext i
      simp [Matrix.mulVec, dotProduct, hn']
    have h5 : 1 ᵥ* (Matrix.of fun _ _ => (n : ℝ)⁻¹ : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      funext i
      simp [Matrix.vecMul, dotProduct, hn']
    let c' : DSConn n L := (c.1, fun ℓ => ⟨c.2.1 ℓ - Matrix.of fun _ _ => (n : ℝ)⁻¹, by
      obtain ⟨-, h6, h7⟩ := mem_doublyStochastic.1 (h2 ℓ).1
      exact ⟨by rw [Matrix.sub_mulVec, h6, h4, sub_self],
        by rw [Matrix.vecMul_sub, h7, h5, sub_self]⟩⟩, c.2.2)
    have h6 : dsToStatic c' = c :=
      Prod.ext rfl (Prod.ext (funext fun ℓ => add_sub_cancel _ _) rfl)
    exact ⟨c', ⟨h1, fun ℓ i j => by rw [h6]; exact (h2 ℓ).2 i j, h3⟩, h6⟩

/-- **Theorem 4, the last sentence, without normalization:** the same for almost all parameters
whose connections are those of the sentence, the open set `dsRegion n L`. In fact it holds for
almost all mixing matrices whose rows and columns add up to one and for almost all `a_ℓ` and `b_ℓ`
(`functionalDimension_doublyStochastic`). -/
theorem funDim_doublyStochastic_none (hd : 2 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      (LayerWts (paperSpec sees κ d) × DSConn n L))) [μ.IsAddHaarMeasure]
    (μ' : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d))))
    [μ'.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ.restrict {θ | θ.2.1.2 ∈ dsRegion n L}, ∀ᵐ θ' ∂μ',
      Skips.funDimOf (dsFam (paperSpec sees κ d) .none n) θ
      = Skips.funDimOf (residualFam (paperSpec sees κ d) .none) θ'
        + if 2 * n ≤ L + 1 then (n - 1) * (2 * L - 2 * n + 1) else L * (L - 1) / 2 := by
  refine ae_restrict_of_ae ?_
  filter_upwards [functionalDimension_doublyStochastic (fun ℓ => (κ ℓ).kind sees) .none
    (fun _ => trivial) (card_fin_le' hd) (card_fin_le hIn) (card_fin_le hOut) t
    (fun ℓ => (hκ ℓ).scope hd) hn μ] with θ h
  filter_upwards [functionalDimension_residual (fun ℓ => (κ ℓ).kind sees) .none
    (fun _ => trivial) (card_fin_le' hd) (card_fin_le hIn) (card_fin_le hOut) t
    (fun ℓ => (hκ ℓ).scope hd) μ'] with θ' h'
  exact Nat.add_right_cancel (h.trans (by rw [← h']; exact Nat.add_right_comm _ _ _))

/-- **Theorem 4, the last sentence, under pre-RMSNorm.** -/
theorem funDim_doublyStochastic_rms {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hd : 2 ≤ d)
    (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      (LayerWts (paperSpec sees κ d) × DSConn n L))) [μ.IsAddHaarMeasure]
    (μ' : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d))))
    [μ'.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ.restrict {θ | θ.2.1.2 ∈ dsRegion n L}, ∀ᵐ θ' ∂μ',
      Skips.funDimOf (dsFam (paperSpec sees κ d) (.rms ε) n) θ
      = Skips.funDimOf (residualFam (paperSpec sees κ d) (.rms ε)) θ'
        + ((if 2 * n ≤ L + 1 then (n - 1) * (2 * L - 2 * n + 1) else L * (L - 1) / 2) + L) := by
  refine ae_restrict_of_ae ?_
  filter_upwards [functionalDimension_doublyStochastic (fun ℓ => (κ ℓ).kind sees) (.rms ε) hε
    (card_fin_le' hd) (card_fin_le hIn) (card_fin_le hOut) t (fun ℓ => (hκ ℓ).scope hd) hn μ]
    with θ h
  filter_upwards [functionalDimension_residual (fun ℓ => (κ ℓ).kind sees) (.rms ε) hε
    (card_fin_le' hd) (card_fin_le hIn) (card_fin_le hOut) t (fun ℓ => (hκ ℓ).scope hd) μ']
    with θ' h'
  exact Nat.add_right_cancel (h.trans (by rw [← h']; exact Nat.add_right_comm _ _ _))

/-! ### Theorem 5 -/

/-- **Theorem 5 (Functional dimension of mHC).** "Let the layers be those of Theorem 2, under
pre-RMSNorm, with `L ≥ 2` and the connections (7). For almost all weights, the functional dimension
is `Params - d (d - 1)/2 - layer symmetries - R`", where `R` is the sum of
`(L - 2) [(2n - 1)(n d + 1) + 3]` for the layers `2, …, L - 1`, `n² (n d + 1) + 2n (n - 1) d + 3`
for the first layer and `n² (n d + 1) + 3` for the last layer. The right side is `Params`. Every
RMSNorm has its own constant: `ε ℓ` on the hidden state `ℓ`, which the next layer or the readout
reads, and `εg ℓ` in the gates of the layer `ℓ`. -/
theorem funDim_mhc {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hεg : ∀ ℓ, 0 < εg ℓ) (hd : 2 ≤ d) (hIn : d ≤ dIn)
    (hOut : d ≤ dOut) (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n) (hL : 2 ≤ L)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      (LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (mhcFam (paperSpec sees κ d) (.rms ε) εg n) θ + d * (d - 1) / 2
        + ∑ ℓ, (κ ℓ).sym
        + ((L - 2) * ((2 * n - 1) * (n * d + 1) + 3)
          + (n ^ 2 * (n * d + 1) + 2 * n * (n - 1) * d + 3) + (n ^ 2 * (n * d + 1) + 3))
      = dIn * d + (∑ ℓ, (κ ℓ).params d + L * ((n ^ 2 + 2 * n) * (n * d + 1) + 3)) + d * dOut := by
  filter_upwards [functionalDimension_mhc (fun ℓ => (κ ℓ).kind sees) hε hεg (card_fin_le' hd)
    (card_fin_le hIn) (card_fin_le hOut) t (fun ℓ => (hκ ℓ).scope hd) hn (by omega) μ] with θ h
  have h1 : Skips.funDimOf (mhcFam (paperSpec sees κ d) (.rms ε) εg n) θ
      + (Fintype.card (Fin d) * (Fintype.card (Fin d) - 1) / 2 + ∑ ℓ, ((κ ℓ).kind sees).sym
        + mhcRedundant n (Fintype.card (Fin d)) L)
      = Module.finrank ℝ (NetParams (Fin d) (Fin dIn) (Fin dOut)
        (LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d)))) := h
  rw [finrank_netParams, Module.finrank_prod, finrank_layerWts, Module.finrank_pi_fintype,
    Finset.sum_congr rfl fun _ _ => finrank_gateIn, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul, sum_sym_kind hκ, mhcRedundant,
    ite_eq_right (by omega)] at h1
  omega

end Theorems

end HyperLatent
