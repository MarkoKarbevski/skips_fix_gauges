import HyperLatent.Layers.Units
import HyperLatent.Layers.Attention
import HyperLatent.Latent.FreeForm
import HyperLatent.Latent.Direct
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The numbers of a layer, and the layer at free numbers

Paper, Appendix B.2. The numbers of a layer are "(a) the attention weights of all heads of an
attention or MLA layer" and "(b) for all hidden units of an MLP layer and all `t`, with
`z = v(u_t) g_j`, the number `ϰ = tanh(z)` for `tanh` layers, `ϰ = σ(z)` for SwiGLU layers, and the
values `ϰ` and `ϰ'` at `z` of the distribution function and of the density of the normal law for
GELU and GeGLU layers". The rows `v(u_t)` that the layer reads are the rows of `v` here. Lemma 6
(Free variables) puts independent numbers in their place. Then they "take all values: (A) the
attention weights of every token in every head, with sum `1` over the tokens that the mask allows.
If the scores move by `ṡ_ts`, the weights move by `π_ts (ṡ_ts - ∑_r π_tr ṡ_tr)`; (U) the numbers `ϰ`
and `ϰ'` of every hidden unit and token. They give the value `ρ_j` and the derivative `ρ'_j` of the
activation at `z`: `(ρ_j, ρ'_j)` is `(ϰ, 1 - ϰ²)` for `tanh`, `(zϰ, ϰ + zϰ(1 - ϰ))` for SiLU, and
`(zϰ, ϰ + zϰ')` for GELU." "We write `𝓛(v; w)` for the output of a layer at free numbers `w`, and
`D𝓛(v; w)[p]` for its derivative at `v` along `p`, which is a polynomial in `w`."

This file has these definitions for every kind of layer, written out:

* `LayerKind.Num`, `LayerKind.IsFree`, `LayerKind.num`: the space of the numbers, the values that
  free numbers take, and the numbers of the layer at the input `v`;
* `LayerKind.freeOut`, `LayerKind.freeDeriv`: `𝓛(v; w)` and `D𝓛(v; w)[p]`;
* `LayerKind.seesMatrix`: the matrix `B` of Lemma 10;
* `LayerKind.scaled`, `LayerKind.PositiveAt`: the scale `λ` and the condition on `u°` of Lemma 6.

`HyperLatent/Layers/Sees.lean` proves that `𝓛(v; w)` and `D𝓛(v; w)[p]` at the numbers of the layer
are the output of the layer and its derivative, and Lemmas 10 and 11 for almost all weights;
`HyperLatent/Layers/FreeVariables.lean` proves Lemma 6 for almost all weights. The proofs of
Theorems 2, 4 and 5 use `FreeForm` (`HyperLatent/Layers/FreeForm.lean`) instead, one interface for
all kinds of layers, at weights that they choose.
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

/-! ### Layers of heads and layers of hidden units at given numbers -/

section Formulas

variable {T d H hid : Type} [Fintype T] [Fintype d] [Fintype H] [Fintype hid]

/-- **(A), the values of free attention weights:** `π i r s` is the weight that the token `r` gives
to the token `s` in the head `i`. It is zero if the mask does not allow the pair, and the weights of
a token that attends to some token add up to `1`. -/
def IsWeights (sees : T → T → Prop) (π : H → T → T → ℝ) : Prop :=
  ∀ i r, (∀ s, ¬ sees r s → π i r s = 0) ∧ ((∃ s, sees r s) → ∑ s, π i r s = 1)

/-- **The output of a layer of heads** with the values `val_i` at the attention weights `π`: "Token
`t` receives `∑_i ∑_s π^i_ts val_i(v_s)`" (Appendix A). -/
def headsOut (val : H → (d → ℝ) → d → ℝ) (v : Matrix T d ℝ) (π : H → T → T → ℝ) :
    Matrix T d ℝ :=
  Matrix.of fun r => ∑ i, ∑ s, π i r s • val i (v s)

/-- The change `ṡ_rs` of the score `sc_i(v_r, v_s)` when the input moves along `p`. -/
noncomputable def scoreDir (sc : H → T → T → (d → ℝ) → (d → ℝ) → ℝ) (v p : Matrix T d ℝ) (i : H)
    (r s : T) : ℝ :=
  fderiv ℝ (fun x : (d → ℝ) × (d → ℝ) => sc i r s x.1 x.2) (v r, v s) (p r, p s)

/-- **The derivative of a layer of heads** along the direction `p` of the input, at the attention
weights `π`: the values move, and "If the scores move by `ṡ_ts`, the weights move by
`π_ts (ṡ_ts - ∑_r π_tr ṡ_tr)`". -/
noncomputable def headsDeriv (val : H → (d → ℝ) → d → ℝ)
    (sc : H → T → T → (d → ℝ) → (d → ℝ) → ℝ) (v : Matrix T d ℝ) (π : H → T → T → ℝ)
    (p : Matrix T d ℝ) : Matrix T d ℝ :=
  Matrix.of fun r => ∑ i, ∑ s, (π i r s • fderiv ℝ (val i) (v s) (p s)
    + (π i r s * (scoreDir sc v p i r s - ∑ s', π i r s' * scoreDir sc v p i r s'))
      • val i (v s))

/-- **The output of a layer of hidden units** with the values `ρ_j` of the activation and the
numbers `z'_j = v e_j` of a gated layer: unit `j` adds `ρ_j z'_j ω_j`. -/
def unitsOut (ρ z' : Matrix T hid ℝ) (W : Matrix hid d ℝ) : Matrix T d ℝ :=
  (Matrix.of fun r j => ρ r j * z' r j) * W

/-- **Its derivative** when `z_j` moves by `ż_j` and `z'_j` by `ż'_j`: unit `j` adds
`(ρ'_j ż_j z'_j + ρ_j ż'_j) ω_j`. -/
def unitsDeriv (ρ ρ' z' dz dz' : Matrix T hid ℝ) (W : Matrix hid d ℝ) : Matrix T d ℝ :=
  (Matrix.of fun r j => ρ' r j * dz r j * z' r j + ρ r j * dz' r j) * W

/-- The value `ρ = z ϰ` of SiLU and GELU at `z`. -/
def rhoGate (z ϰ : Matrix T hid ℝ) : Matrix T hid ℝ := Matrix.of fun r j => z r j * ϰ r j

/-- The derivative `ρ' = ϰ + z ϰ (1 - ϰ)` of SiLU at `z`. -/
def rhoSilu' (z ϰ : Matrix T hid ℝ) : Matrix T hid ℝ :=
  Matrix.of fun r j => ϰ r j + z r j * ϰ r j * (1 - ϰ r j)

/-- The derivative `ρ' = ϰ + z ϰ'` of GELU at `z`. -/
def rhoGelu' (z ϰ ϰ' : Matrix T hid ℝ) : Matrix T hid ℝ :=
  Matrix.of fun r j => ϰ r j + z r j * ϰ' r j

/-- The derivative `ρ' = 1 - ϰ²` of `tanh`. -/
def rhoTanh' (ϰ : Matrix T hid ℝ) : Matrix T hid ℝ := Matrix.of fun r j => 1 - ϰ r j ^ 2

/-- The matrix with all entries `1`, the numbers `z'_j` of a layer without gates. -/
def onesMat (T hid : Type) : Matrix T hid ℝ := Matrix.of fun _ _ => 1

end Formulas

namespace LayerKind

variable {T : Type} [Fintype T]

/-! ### The numbers of a layer -/

/-- **The space of the numbers of a layer** for all tokens: the attention weights `π i r s` of all
heads, the numbers `ϰ` of all hidden units of a `tanh` or SwiGLU layer, and the pairs `(ϰ, ϰ')` of
those of a GELU or GeGLU layer. -/
def Num : LayerKind T → Type
  | attention _sees H _dh _K _b _Rot => H → T → T → ℝ
  | tanh hid => Matrix T hid ℝ
  | gelu hid => Matrix T hid ℝ × Matrix T hid ℝ
  | swiglu hid => Matrix T hid ℝ
  | geglu hid => Matrix T hid ℝ × Matrix T hid ℝ
  | mla _sees H _dh _dc _dq _dR _K _Rot _ν _ν' => H → T → T → ℝ
  | mlaDirect _sees H _dh _dc _dR _K _Rot _ν => H → T → T → ℝ

/-- The numbers of a layer form a normed space. -/
noncomputable instance : (κ : LayerKind T) → NormedAddCommGroup κ.Num
  | attention _sees H _dh _K _b _Rot => inferInstanceAs (NormedAddCommGroup (H → T → T → ℝ))
  | tanh hid => inferInstanceAs (NormedAddCommGroup (Matrix T hid ℝ))
  | gelu hid => inferInstanceAs (NormedAddCommGroup (Matrix T hid ℝ × Matrix T hid ℝ))
  | swiglu hid => inferInstanceAs (NormedAddCommGroup (Matrix T hid ℝ))
  | geglu hid => inferInstanceAs (NormedAddCommGroup (Matrix T hid ℝ × Matrix T hid ℝ))
  | mla _sees H _dh _dc _dq _dR _K _Rot _ν _ν' =>
      inferInstanceAs (NormedAddCommGroup (H → T → T → ℝ))
  | mlaDirect _sees H _dh _dc _dR _K _Rot _ν =>
      inferInstanceAs (NormedAddCommGroup (H → T → T → ℝ))

noncomputable instance : (κ : LayerKind T) → NormedSpace ℝ κ.Num
  | attention _sees H _dh _K _b _Rot => inferInstanceAs (NormedSpace ℝ (H → T → T → ℝ))
  | tanh hid => inferInstanceAs (NormedSpace ℝ (Matrix T hid ℝ))
  | gelu hid => inferInstanceAs (NormedSpace ℝ (Matrix T hid ℝ × Matrix T hid ℝ))
  | swiglu hid => inferInstanceAs (NormedSpace ℝ (Matrix T hid ℝ))
  | geglu hid => inferInstanceAs (NormedSpace ℝ (Matrix T hid ℝ × Matrix T hid ℝ))
  | mla _sees H _dh _dc _dq _dR _K _Rot _ν _ν' => inferInstanceAs (NormedSpace ℝ (H → T → T → ℝ))
  | mlaDirect _sees H _dh _dc _dR _K _Rot _ν => inferInstanceAs (NormedSpace ℝ (H → T → T → ℝ))

/-- **The values that free numbers take:** attention weights have the sum `1` over the tokens that
the mask allows, (A); the numbers of the hidden units are arbitrary, (U). -/
def IsFree : (κ : LayerKind T) → κ.Num → Prop
  | attention sees _H _dh _K _b _Rot => fun π => IsWeights sees π
  | tanh _hid => fun _ => True
  | gelu _hid => fun _ => True
  | swiglu _hid => fun _ => True
  | geglu _hid => fun _ => True
  | mla sees _H _dh _dc _dq _dR _K _Rot _ν _ν' => fun π => IsWeights sees π
  | mlaDirect sees _H _dh _dc _dR _K _Rot _ν => fun π => IsWeights sees π

/-- Two families of numbers that "differ at token `t` only" (Lemma 11). -/
def AgreeOff (t : T) : (κ : LayerKind T) → κ.Num → κ.Num → Prop
  | attention _sees _H _dh _K _b _Rot => fun π π' => ∀ i r, r ≠ t → π i r = π' i r
  | tanh _hid => fun w w' => ∀ r, r ≠ t → w r = w' r
  | gelu _hid => fun w w' => ∀ r, r ≠ t → w.1 r = w'.1 r ∧ w.2 r = w'.2 r
  | swiglu _hid => fun w w' => ∀ r, r ≠ t → w r = w' r
  | geglu _hid => fun w w' => ∀ r, r ≠ t → w.1 r = w'.1 r ∧ w.2 r = w'.2 r
  | mla _sees _H _dh _dc _dq _dR _K _Rot _ν _ν' => fun π π' => ∀ i r, r ≠ t → π i r = π' i r
  | mlaDirect _sees _H _dh _dc _dR _K _Rot _ν => fun π π' => ∀ i r, r ≠ t → π i r = π' i r

variable (d : Type) [Fintype d]

/-- **The numbers of the layer** at the weights `q` and the input `v`: the softmax of the scores,
`tanh(z)`, `σ(z)`, or `(Φ(z), φ(z))`, with `z = v g_j`. -/
noncomputable def num : (κ : LayerKind T) → (κ.spec d).Wt → Matrix T d ℝ → κ.Num
  | attention sees _H dh K b _Rot => fun q v i => Skips.attnWeights sees
      (Skips.posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b i) (v * q.1.1 i) (v * q.1.2.1 i))
  | tanh hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => fun v =>
      Matrix.of fun r j => Real.tanh ((v * q.1) r j)
  | gelu hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => fun v =>
      (Matrix.of fun r j => Skips.gaussCdf ((v * q.1) r j),
        Matrix.of fun r j => Skips.gaussPdf ((v * q.1) r j))
  | swiglu _hid => fun q v => Matrix.of fun r j => Real.sigmoid ((v * q.1.1) r j)
  | geglu _hid => fun q v => (Matrix.of fun r j => Skips.gaussCdf ((v * q.1.1) r j),
      Matrix.of fun r j => Skips.gaussPdf ((v * q.1.1) r j))
  | mla sees _H _dh _dc _dq _dR K _Rot ν ν' => fun q v i =>
      Skips.attnWeights sees (mlaScores K ν ν' q.1 v i)
  | mlaDirect sees _H _dh _dc _dR K _Rot ν => fun q v i =>
      Skips.attnWeights sees (directScores K ν q.1 v i)

/-! ### The layer at free numbers -/

/-- The values `val_i(b) = b W_V,i W_O,i` of the heads of an attention layer (Appendix A). -/
def attnVal {d H dh : Type} [Fintype d] [Fintype dh]
    (q : ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ)
    (i : H) (b : d → ℝ) : d → ℝ :=
  b ᵥ* (q.1.2.2 i * headWrite q.2 i)

/-- The scores `sc_i(a, b) = a W_Q,i K(r, s) W_K,i^⊤ b^⊤ / √d_h + b_i(r, s)` of the heads of an
attention layer (Appendix A, where `K(r, s) = 𝓡^{r-s}` and there is no bias). -/
noncomputable def attnScore {d H dh : Type} [Fintype d] [Fintype dh] (K : T → T → Matrix dh dh ℝ)
    (bias : H → T → T → ℝ)
    (q : ((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ)
    (i : H) (r s : T) (a b : d → ℝ) : ℝ :=
  (Real.sqrt (Fintype.card dh))⁻¹ * ((a ᵥ* q.1.1 i) ⬝ᵥ (K r s *ᵥ (b ᵥ* q.1.2.1 i))) + bias i r s

/-- **`𝓛(v; w)`, the output of the layer at the numbers `w`.** -/
noncomputable def freeOut :
    (κ : LayerKind T) → (κ.spec d).Wt → Matrix T d ℝ → κ.Num → Matrix T d ℝ
  | attention _sees _H _dh _K _b _Rot => fun q v π => headsOut (attnVal q) v π
  | tanh hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => fun _v w =>
      unitsOut w (onesMat T hid) q.2
  | gelu hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => fun v w =>
      unitsOut (rhoGate (v * q.1) w.1) (onesMat T hid) q.2
  | swiglu _hid => fun q v w => unitsOut (rhoGate (v * q.1.1) w) (v * q.1.2) q.2
  | geglu _hid => fun q v w => unitsOut (rhoGate (v * q.1.1) w.1) (v * q.1.2) q.2
  | mla _sees _H _dh _dc _dq _dR _K _Rot ν _ν' => fun q v π =>
      headsOut (fun i => mlaVal ν i q) v π
  | mlaDirect _sees _H _dh _dc _dR _K _Rot ν => fun q v π =>
      headsOut (fun i => directVal ν i q) v π

/-- **`D𝓛(v; w)[p]`, the derivative of the layer in its input** along `p`, at the numbers `w`. -/
noncomputable def freeDeriv :
    (κ : LayerKind T) → (κ.spec d).Wt → Matrix T d ℝ → κ.Num → Matrix T d ℝ → Matrix T d ℝ
  | attention _sees _H _dh K b _Rot => fun q v π p =>
      headsDeriv (attnVal q) (attnScore K b q) v π p
  | tanh hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => fun _v w p =>
      unitsDeriv w (rhoTanh' w) (onesMat T hid) (p * q.1) 0 q.2
  | gelu hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => fun v w p =>
      unitsDeriv (rhoGate (v * q.1) w.1) (rhoGelu' (v * q.1) w.1 w.2) (onesMat T hid) (p * q.1) 0
        q.2
  | swiglu _hid => fun q v w p =>
      unitsDeriv (rhoGate (v * q.1.1) w) (rhoSilu' (v * q.1.1) w) (v * q.1.2) (p * q.1.1)
        (p * q.1.2) q.2
  | geglu _hid => fun q v w p =>
      unitsDeriv (rhoGate (v * q.1.1) w.1) (rhoGelu' (v * q.1.1) w.1 w.2) (v * q.1.2) (p * q.1.1)
        (p * q.1.2) q.2
  | mla _sees _H _dh _dc _dq _dR K _Rot ν ν' => fun q v π p =>
      headsDeriv (fun i => mlaVal ν i q) (fun i r s => mlaScore ν ν' (K r s) i q) v π p
  | mlaDirect _sees _H _dh _dc _dR K _Rot ν => fun q v π p =>
      headsDeriv (fun i => directVal ν i q) (fun i r s => directScore ν (K r s) i q) v π p

/-! ### The matrix `B` of Lemma 10 -/

/-- The columns of the matrix `B`. -/
def SeesIdx : LayerKind T → Type
  | attention _sees H dh _K _b _Rot => H × dh
  | tanh hid => hid
  | gelu hid => hid
  | swiglu hid => hid
  | geglu hid => hid
  | mla _sees _H _dh dc _dq _dR _K _Rot _ν _ν' => dc
  | mlaDirect _sees _H _dh dc _dR _K _Rot _ν => dc

instance : (κ : LayerKind T) → Fintype κ.SeesIdx
  | attention _sees H dh _K _b _Rot => inferInstanceAs (Fintype (H × dh))
  | tanh hid => inferInstanceAs (Fintype hid)
  | gelu hid => inferInstanceAs (Fintype hid)
  | swiglu hid => inferInstanceAs (Fintype hid)
  | geglu hid => inferInstanceAs (Fintype hid)
  | mla _sees _H _dh dc _dq _dR _K _Rot _ν _ν' => inferInstanceAs (Fintype dc)
  | mlaDirect _sees _H _dh dc _dR _K _Rot _ν => inferInstanceAs (Fintype dc)

/-- **The matrix `B`:** "the matrix with the columns `g_j` of all hidden units,
`[W_V,1 | … | W_V,H]` for an attention layer, and `W_DKV` for an MLA layer" (Appendix C.3). -/
def seesMatrix : (κ : LayerKind T) → (κ.spec d).Wt → Matrix d κ.SeesIdx ℝ
  | attention _sees H dh _K _b _Rot => fun q =>
      (Matrix.of fun a (p : H × dh) => q.1.2.2 p.1 a p.2 : Matrix d (H × dh) ℝ)
  | tanh hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => q.1
  | gelu hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => q.1
  | swiglu _hid => fun q => q.1.1
  | geglu _hid => fun q => q.1.1
  | mla _sees _H _dh _dc _dq _dR _K _Rot _ν _ν' => fun q => MlaIn.DKV q.1
  | mlaDirect _sees _H _dh _dc _dR _K _Rot _ν => fun q => DirectIn.DKV q.1

/-- The rank of `B` at almost all weights: "`d` or, for MLA, `d_c`". -/
def seesRank : LayerKind T → ℕ
  | attention _sees _H _dh _K _b _Rot => Fintype.card d
  | tanh _hid => Fintype.card d
  | gelu _hid => Fintype.card d
  | swiglu _hid => Fintype.card d
  | geglu _hid => Fintype.card d
  | mla _sees _H _dh dc _dq _dR _K _Rot _ν _ν' => Fintype.card dc
  | mlaDirect _sees _H _dh dc _dR _K _Rot _ν => Fintype.card dc

/-! ### The scale of Lemma 6 -/

/-- **The weights at the scale `λ`:** "We scale a group by a number `λ > 0` when we multiply the
matrices `W_Q,i`, `W_UQ,i` and `W_QR,i` in (a), the columns `g_j` in (b) […] by `λ`. For GELU,
SwiGLU and GeGLU layers we also multiply the rows `ω_j` by `1/λ`." -/
noncomputable def scaled (lam : ℝ) : (κ : LayerKind T) → (κ.spec d).Wt → (κ.spec d).Wt
  | attention _sees _H _dh _K _b _Rot => fun q => ((fun i => lam • q.1.1 i, q.1.2), q.2)
  | tanh hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => (lam • q.1, q.2)
  | gelu hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => (lam • q.1, lam⁻¹ • q.2)
  | swiglu _hid => fun q => ((lam • q.1.1, q.1.2), lam⁻¹ • q.2)
  | geglu _hid => fun q => ((lam • q.1.1, q.1.2), lam⁻¹ • q.2)
  | mla _sees _H _dh _dc _dq _dR _K _Rot _ν _ν' => fun q =>
      ((MlaIn.DKV q.1, MlaIn.DQ q.1, MlaIn.KR q.1, fun i => lam • MlaIn.UQ q.1 i, MlaIn.UK q.1,
        MlaIn.UV q.1, fun i => lam • MlaIn.QR q.1 i), q.2)
  | mlaDirect _sees _H _dh _dc _dR _K _Rot _ν => fun q =>
      ((DirectIn.DKV q.1, DirectIn.KR q.1, fun i => lam • DirectIn.Q q.1 i, DirectIn.UK q.1,
        DirectIn.UV q.1, fun i => lam • DirectIn.QR q.1 i), q.2)

/-- **The condition of Lemma 6 in the group (b):** "let there be a row `u°` with `u° g_j > 0` […]
for all columns". There is no condition in the group (a). -/
def PositiveAt : (κ : LayerKind T) → (κ.spec d).Wt → (d → ℝ) → Prop
  | attention _sees _H _dh _K _b _Rot => fun _ _ => True
  | tanh hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => fun u => ∀ j, 0 < (u ᵥ* q.1) j
  | gelu hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => fun u => ∀ j, 0 < (u ᵥ* q.1) j
  | swiglu _hid => fun q u => ∀ j, 0 < (u ᵥ* q.1.1) j
  | geglu _hid => fun q u => ∀ j, 0 < (u ᵥ* q.1.1) j
  | mla _sees _H _dh _dc _dq _dR _K _Rot _ν _ν' => fun _ _ => True
  | mlaDirect _sees _H _dh _dc _dR _K _Rot _ν => fun _ _ => True

end LayerKind

end HyperLatent
