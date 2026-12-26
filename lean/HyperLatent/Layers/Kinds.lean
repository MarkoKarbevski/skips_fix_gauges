import HyperLatent.Layers.Spec
import HyperLatent.Latent.Symmetries
import HyperLatent.Latent.DirectDefs
import SkipsLean.Network.AttentionPos
import SkipsLean.OneBlock.UnitsSwiGLU
import SkipsLean.Activations.Gaussian

/-!
# The kinds of layers of Theorems 2, 4 and 5

Paper, Theorem 2: "Let the layers of a residual network be MLA, attention, `tanh`, GELU, SwiGLU or
GeGLU layers, in any number and order (scope in Appendix A)."

* `attentionLayer`: attention with a mask, a position kernel and a position bias, the block
  `Skips.attentionPosBlock` of the authors' library (`attentionLayer_out`). For rotary embeddings
  the kernel is `K(t, s) = 𝓡^{t-s}`, without them it is `1`; the bias is zero in the paper.
* `mlpLayer σ`, `gatedLayer σ`: hidden units `σ(v g_j) ω_j`, and gated units `σ(v g_j) (v e_j) ω_j`
  (SwiGLU for `σ = SiLU`, GeGLU for `σ = GELU`).
* `mlaSpec`: latent attention, `mlaLayer` of `HyperLatent/Latent/Defs.lean`; `directSpec` of
  `HyperLatent/Latent/DirectDefs.lean` is latent attention without query compression.
* `LayerKind`: a kind of layer with its widths; `LayerKind.spec d`: the layer as a `LayerSpec`.
* `LayerKind.sym`: the *layer symmetries* of the paper: "`2 d_h²` for an attention head of width
  `d_h`, or `d_h² + d_h` with rotary embeddings, and `1` for a hidden unit of a SwiGLU or GeGLU
  layer" (Section 2, (F3)), and for MLA the numbers of Proposition 1.
* `LayerKind.Scope d t`: the scope of Appendix A for one layer, with the token `t`: "some token `t`
  attends to itself and to another token, and with rotary embeddings and in MLA to itself and to the
  two tokens before it."

Besides the position kernel and the bias, two points are more general than in the paper. The masks
and the position kernels may differ between the layers, as long as the same token `t` has the
property of the scope in all of them. And the two latents of an MLA layer may have different
normalizations.
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T : Type} [Fintype T]

/-! ### The layers -/

/-- The numbers that an attention layer writes: at token `t`, coordinate `k` of the values of head
`i`, weighted by the softmax of the scores `v_t W_Q,i K(t, s) W_K,i^⊤ v_s^⊤ / √d_h + b_i(t, s)`. The
inner weights are the families `W_Q`, `W_K`, `W_V`. -/
noncomputable def attentionMap {d H dh : Type} [Fintype d] [Fintype dh] (sees : T → T → Prop)
    [DecidableRel sees] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (R : (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) (v : Matrix T d ℝ) :
    Matrix T (H × dh) ℝ :=
  Matrix.of fun t p => ∑ s, Skips.attnWeights sees
      (Skips.posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b p.1) (v * R.1 p.1) (v * R.2.1 p.1)) t s
    * (v * R.2.2 p.1) s p.2

/-- An attention layer. -/
noncomputable def attentionLayer (d : Type) [Fintype d] (sees : T → T → Prop) [DecidableRel sees]
    (H dh : Type) [Fintype H] [Fintype dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) :
    LayerSpec T d where
  In := (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)
  w := H × dh
  f := attentionMap sees K b

/-- An attention layer is the block of the authors' library with a position kernel and a position
bias. -/
theorem attentionLayer_out {d : Type} [Fintype d] (sees : T → T → Prop) [DecidableRel sees]
    (H dh : Type) [Fintype H] [Fintype dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (R : (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ))
    (W : Matrix (H × dh) d ℝ) (v : Matrix T d ℝ) :
    (attentionLayer d sees H dh K b).out (R, W) v
      = Skips.attentionPosBlock sees K b R.1 R.2.1 R.2.2 (headWrite W) v := by
  show attentionMap sees K b R v * W = _
  ext t a
  simp only [Skips.attentionPosBlock, Matrix.sum_apply]
  -- split the sum over the rows `(i, k)` of the write by head
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- head `i`: `P v W_V W_O = (P (v W_V)) W_O`
  rw [Matrix.mul_assoc _ v, ← Matrix.mul_assoc v, ← Matrix.mul_assoc _ (v * R.2.2 i),
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]
  rfl

/-- An MLP layer with the activation `σ`: hidden unit `j` has the column `g_j` of the read and adds
`σ(v g_j) ω_j`. -/
noncomputable def mlpLayer (T d : Type) [Fintype d] (σ : ℝ → ℝ) (hid : Type) [Fintype hid] :
    LayerSpec T d where
  In := Matrix d hid ℝ
  w := hid
  f G v := Matrix.of fun t j => σ ((v * G) t j)

/-- A gated MLP layer with the gate activation `σ`: hidden unit `j` has the gate column `g_j`, the
value column `e_j`, and adds `σ(v g_j) (v e_j) ω_j`. -/
noncomputable def gatedLayer (T d : Type) [Fintype d] (σ : ℝ → ℝ) (hid : Type) [Fintype hid] :
    LayerSpec T d where
  In := Matrix d hid ℝ × Matrix d hid ℝ
  w := hid
  f R v := Matrix.of fun t j => σ ((v * R.1) t j) * (v * R.2) t j

/-- A layer of latent attention, with the normalizations `ν` of the latent of the keys and values
and `ν'` of the latent of the queries. -/
noncomputable def mlaSpec (d : Type) [Fintype d] (sees : T → T → Prop) [DecidableRel sees]
    (H dh dc dq dR : Type) [Fintype H] [Fintype dh] [Fintype dc] [Fintype dq] [Fintype dR]
    (K : T → T → Matrix dR dR ℝ) (ν ν' : Normalization) : LayerSpec T d where
  In := MlaIn d H dh dc dq dR
  w := H × dh
  f := mlaMap sees K ν ν'

/-! ### The kinds and their scope -/

/-- **The conditions on the tokens** of an attention or MLA layer, for the token `t`: it attends to
itself and to two other tokens `s₁`, `s₂` at which the position kernel is `𝓡` and `𝓡²`. With rotary
embeddings and in MLA these are the two tokens before `t`; without them `𝓡 = 1`, and `s₁ = s₂` is
any other token to which `t` attends. -/
structure TokenAt {T n : Type} [Fintype n] (sees : T → T → Prop) (K : T → T → Matrix n n ℝ)
    (Rot : Matrix n n ℝ) (t : T) : Prop where
  self : sees t t
  before : ∃ s₁ s₂, s₁ ≠ t ∧ s₂ ≠ t ∧ sees t s₁ ∧ sees t s₂ ∧ K t s₁ = Rot ∧ K t s₂ = Rot * Rot

/-- **The kinds of layers,** with their widths. In an attention layer `K` is the position kernel
(`K(t, s) = 𝓡^{t-s}` in the paper, or `1` without rotary embeddings), `b` a position bias and `Rot`
the rotation `𝓡`; in a layer of latent attention `K` and `Rot` belong to the rotary part, and `ν`
and `ν'` are the normalizations of the latent of the keys and values and of that of the queries. In
`mlaDirect` the queries are computed from the input itself. -/
inductive LayerKind (T : Type) : Type 1
  | attention (sees : T → T → Prop) [DecidableRel sees] (H dh : Type) [Fintype H] [Fintype dh]
      [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) (Rot : Matrix dh dh ℝ) :
      LayerKind T
  | tanh (hid : Type) [Fintype hid] : LayerKind T
  | gelu (hid : Type) [Fintype hid] : LayerKind T
  | swiglu (hid : Type) [Fintype hid] : LayerKind T
  | geglu (hid : Type) [Fintype hid] : LayerKind T
  | mla (sees : T → T → Prop) [DecidableRel sees] (H dh dc dq dR : Type) [Fintype H] [Fintype dh]
      [DecidableEq dh] [Fintype dc] [DecidableEq dc] [Fintype dq] [DecidableEq dq] [Fintype dR]
      [DecidableEq dR] (K : T → T → Matrix dR dR ℝ) (Rot : Matrix dR dR ℝ) (ν ν' : Normalization) :
      LayerKind T
  | mlaDirect (sees : T → T → Prop) [DecidableRel sees] (H dh dc dR : Type) [Fintype H]
      [Fintype dh] [DecidableEq dh] [Fintype dc] [DecidableEq dc] [Fintype dR] [DecidableEq dR]
      (K : T → T → Matrix dR dR ℝ) (Rot : Matrix dR dR ℝ) (ν : Normalization) : LayerKind T

namespace LayerKind

/-- The layer as a `LayerSpec`. -/
noncomputable def spec (d : Type) [Fintype d] : LayerKind T → LayerSpec T d
  | attention sees H dh K b _ => attentionLayer d sees H dh K b
  | tanh hid => mlpLayer T d Real.tanh hid
  | gelu hid => mlpLayer T d Skips.gelu hid
  | swiglu hid => gatedLayer T d Skips.silu hid
  | geglu hid => gatedLayer T d Skips.gelu hid
  | mla sees H dh dc dq dR K _ ν ν' => mlaSpec d sees H dh dc dq dR K ν ν'
  | mlaDirect sees H dh dc dR K _ ν => directSpec d sees H dh dc dR K ν

/-- **The layer symmetries of the paper:** `r + d_h²` for an attention head, with `r` the dimension
of the space of the matrices that commute with `𝓡` (`d_h²` without rotary embeddings, `d_h` with
them); one for a hidden unit of a gated layer; and for latent attention
`d_c² + d_c'² + 2 H d_h² + r`, or `d_c (d_c - 1)/2 + d_c' (d_c' - 1)/2 + 2 H d_h² + r` for latents
with RMSNorm, with `r = d_R`. Without query compression the terms with `d_c'` are absent. -/
noncomputable def sym : LayerKind T → ℕ
  | attention _ H dh _ _ Rot =>
      Fintype.card H * (Module.finrank ℝ (Skips.commutant Rot) + Fintype.card dh ^ 2)
  | tanh _ => 0
  | gelu _ => 0
  | swiglu hid => Fintype.card hid
  | geglu hid => Fintype.card hid
  | mla _ H dh dc dq _ _ Rot ν ν' => ν.dim (Fintype.card dc) + ν'.dim (Fintype.card dq)
      + 2 * Fintype.card H * Fintype.card dh ^ 2 + Module.finrank ℝ (Skips.commutant Rot)
  | mlaDirect _ H dh dc _ _ Rot ν => ν.dim (Fintype.card dc)
      + 2 * Fintype.card H * Fintype.card dh ^ 2 + Module.finrank ℝ (Skips.commutant Rot)

/-- **The scope of a layer** (Appendix A) in a network of width `d`, for the token `t`: "The heads
of an attention or MLA layer satisfy `d_h ≤ d ≤ H d_h`"; the hidden units are at least `d`; the
conditions on the tokens; and for MLA "`d_h ≤ min(d_c, d_c')`, `2 ≤ d_R ≤ d_c' ≤ d`,
`d_c + d_R ≤ d`" and `𝓡 - I` invertible, with `d_c' = d` without query compression. The matrices
that commute with `𝓡` commute with the kernel (they do for powers of `𝓡`), and the kernel of an
attention layer does not vanish. -/
def Scope (d : Type) [Fintype d] (t : T) : LayerKind T → Prop
  | @attention _ sees _ H dh _ _ _ K _ Rot =>
      Fintype.card dh ≤ Fintype.card d ∧ Fintype.card d ≤ Fintype.card H * Fintype.card dh
        ∧ TokenAt sees K Rot t ∧ IsUnit Rot.det ∧ CommutesWith sees K Rot
        ∧ ∀ r s, r ≠ s → K r s ≠ 0
  | tanh hid => Fintype.card d ≤ Fintype.card hid
  | gelu hid => Fintype.card d ≤ Fintype.card hid
  | swiglu hid => Fintype.card d ≤ Fintype.card hid
  | geglu hid => Fintype.card d ≤ Fintype.card hid
  | @mla _ sees _ H dh dc dq dR _ _ _ _ _ _ _ _ _ K Rot ν ν' =>
      Fintype.card dh ≤ Fintype.card dc ∧ Fintype.card dh ≤ Fintype.card dq
        ∧ 2 ≤ Fintype.card dR ∧ Fintype.card dR ≤ Fintype.card dq
        ∧ Fintype.card dq ≤ Fintype.card d ∧ Fintype.card dc + Fintype.card dR ≤ Fintype.card d
        ∧ Fintype.card d ≤ Fintype.card H * Fintype.card dh ∧ ν.Pos ∧ ν'.Pos
        ∧ TokenAt sees K Rot t ∧ Rot ∈ Matrix.orthogonalGroup dR ℝ ∧ IsUnit (Rot - 1).det
        ∧ CommutesWith sees K Rot
  | @mlaDirect _ sees _ H dh dc dR _ _ _ _ _ _ _ K Rot ν =>
      Fintype.card dh ≤ Fintype.card dc ∧ 2 ≤ Fintype.card dR
        ∧ Fintype.card dc + Fintype.card dR ≤ Fintype.card d
        ∧ Fintype.card d ≤ Fintype.card H * Fintype.card dh ∧ ν.Pos
        ∧ TokenAt sees K Rot t ∧ Rot ∈ Matrix.orthogonalGroup dR ℝ ∧ IsUnit (Rot - 1).det
        ∧ CommutesWith sees K Rot

end LayerKind

end HyperLatent
