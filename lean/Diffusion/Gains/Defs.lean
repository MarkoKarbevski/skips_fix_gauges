import Diffusion.Modulated.Defs
import SkipsLean.PositionDepth.MixedSpec

/-!
# Networks whose layers have gains

Paper, Appendix A ("Query-key normalization"): "In the released models queries and keys pass through
RMSNorm and are multiplied by gains, a form of query-key normalization. The score is `ν(v_r W_{Q,i})
[γ_Q] 𝓡_{r,q} [γ_K] ν(v_q W_{K,i})^⊤ / √d_h`, with `ν` an RMSNorm on `ℝ^{1×d_h}` and rows `γ_Q, γ_K
∈ ℝ^{1×d_h}` that the heads of a layer share. Theorems 1, 2 and 4 hold for such layers as well
(Appendix B.2)."

The gains are weights that no other matrix meets: they are not part of a matrix that reads or writes
a hidden state. So a layer is given here by a map `f` of its gains `γ`, a family of numbers, and of
the matrix `v W_read`: `𝓛(v) = f(γ, v W_read) W_write`. A layer without gains has the empty family.

* `GainArch`: the widths and maps of the layers of a network, as `Skips.Arch`, with gains.
* `GainArch.frame`: the widths alone. The matrices `E`, `W_read`, `W_write` and `D` of the network
  are a point of `Params A.frame`, so the linear algebra of `Modulated/Fold.lean` and
  `Modulated/Compare.lean`, in which the maps of the layers do not occur, applies to them.
* `GainParams`: the weights, `(E, W_read, W_write, D)` and the gains. `GainArch.eval`: the network
  (1). `gainEval`: the network (2) at given scales and gates. `gainFam`: the network (2) at `S`
  timesteps, whose modulations are parameters.
* `gainFold`, `gainEval_eq`: "At a single timestep, (2) is a network (1)".
* `GainKind`: the kinds of layers: those of `Skips.PosBlockSpec`, which have no gains, and attention
  layers with normalized queries and keys. `GainArch.ofKinds`: a network of layers of these kinds.
* `GainKind.sym`: the layer symmetries. `GainKind.Scope`: the scope of Appendix A for one layer.
-/

namespace Diffusion

open Matrix Skips
open scoped Matrix.Norms.Elementwise

/-- **The fixed part of a network of `L` layers with gains,** on hidden states of `T` tokens and
width `d`: `r ℓ` numbers the columns of the matrix that reads, `w ℓ` the rows of the matrix that
writes, `Γ ℓ` the gains of the layer `ℓ`, `f ℓ` is its map, and `χ` is the normalization before
every layer and before the readout. -/
structure GainArch (T d : Type*) (L : ℕ) where
  r : Fin L → Type
  w : Fin L → Type
  Γ : Fin L → Type
  [fr : ∀ ℓ, Fintype (r ℓ)]
  [fw : ∀ ℓ, Fintype (w ℓ)]
  [fΓ : ∀ ℓ, Fintype (Γ ℓ)]
  f : ∀ ℓ, (Γ ℓ → ℝ) → Matrix T (r ℓ) ℝ → Matrix T (w ℓ) ℝ
  χ : Matrix T d ℝ → Matrix T d ℝ

attribute [instance] GainArch.fr GainArch.fw GainArch.fΓ

/-- **The widths of a network,** as an architecture whose layers do nothing. -/
abbrev GainArch.frame {T d : Type*} {L : ℕ} (A : GainArch T d L) : Arch T d L where
  r := A.r
  w := A.w
  f _ _ := 0
  χ := A.χ

/-- **The weights of a network with gains:** the matrices `E`, `W_read`, `W_write` and `D`, and the
gains of all layers. -/
abbrev GainParams {T d : Type*} {L : ℕ} (A : GainArch T d L) (dIn dOut : Type*) : Type _ :=
  Params A.frame dIn dOut × ∀ ℓ, A.Γ ℓ → ℝ

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

/-! ### The network without conditioning -/

/-- The hidden states of the network (1): `h_0 = x E` and `h_ℓ = h_{ℓ-1} M_ℓ + f_ℓ(γ_ℓ, χ(h_{ℓ-1})
W_read^ℓ) W_write^ℓ`, with `M_ℓ = 1` for skip connections and `M_ℓ = 0` without. -/
def GainArch.hidden (A : GainArch T d L) (M : Fin L → Matrix d d ℝ) (θ : GainParams A dIn dOut)
    (x : Matrix T dIn ℝ) : Fin (L + 1) → Matrix T d ℝ :=
  Fin.induction (motive := fun _ => Matrix T d ℝ) (x * θ.1.E)
    (fun ℓ h => h * M ℓ + A.f ℓ (θ.2 ℓ) (A.χ h * θ.1.read ℓ) * θ.1.write ℓ)

/-- **The network (1):** `y = χ(h_L) D`. -/
def GainArch.eval (A : GainArch T d L) (M : Fin L → Matrix d d ℝ) (θ : GainParams A dIn dOut)
    (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  A.χ (A.hidden M θ x (Fin.last L)) * θ.1.D

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
@[simp] theorem GainArch.hidden_zero (A : GainArch T d L) (M : Fin L → Matrix d d ℝ)
    (θ : GainParams A dIn dOut) (x : Matrix T dIn ℝ) : A.hidden M θ x 0 = x * θ.1.E := by
  simp [GainArch.hidden]

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
@[simp] theorem GainArch.hidden_succ (A : GainArch T d L) (M : Fin L → Matrix d d ℝ)
    (θ : GainParams A dIn dOut) (x : Matrix T dIn ℝ) (ℓ : Fin L) :
    A.hidden M θ x ℓ.succ = A.hidden M θ x ℓ.castSucc * M ℓ
      + A.f ℓ (θ.2 ℓ) (A.χ (A.hidden M θ x ℓ.castSucc) * θ.1.read ℓ) * θ.1.write ℓ := by
  simp [GainArch.hidden]

/-! ### The network at a timestep -/

/-- The hidden states of the network (2) at the scales `s_ℓ` and gates `g_ℓ` of one timestep. -/
def gainHidden (A : GainArch T d L) (M : Fin L → Matrix d d ℝ) (s : Fin (L + 1) → d → ℝ)
    (g : Fin L → d → ℝ) (θ : GainParams A dIn dOut) (x : Matrix T dIn ℝ) :
    Fin (L + 1) → Matrix T d ℝ :=
  Fin.induction (motive := fun _ => Matrix T d ℝ) (x * θ.1.E) (fun ℓ h =>
    h * M ℓ + A.f ℓ (θ.2 ℓ) (A.χ h * diagonal (s ℓ.castSucc) * θ.1.read ℓ) * θ.1.write ℓ
      * diagonal (g ℓ))

/-- **The network (2)** at the scales `s_ℓ` and gates `g_ℓ` of one timestep; the scale of the
readout is the last one. -/
def gainEval (A : GainArch T d L) (M : Fin L → Matrix d d ℝ) (s : Fin (L + 1) → d → ℝ)
    (g : Fin L → d → ℝ) (θ : GainParams A dIn dOut) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  A.χ (gainHidden A M s g θ x (Fin.last L)) * diagonal (s (Fin.last L)) * θ.1.D

omit [Fintype T] [Fintype dOut] in
@[simp] theorem gainHidden_zero (A : GainArch T d L) (M : Fin L → Matrix d d ℝ)
    (s : Fin (L + 1) → d → ℝ) (g : Fin L → d → ℝ) (θ : GainParams A dIn dOut) (x : Matrix T dIn ℝ) :
    gainHidden A M s g θ x 0 = x * θ.1.E := by
  simp [gainHidden]

omit [Fintype T] [Fintype dOut] in
@[simp] theorem gainHidden_succ (A : GainArch T d L) (M : Fin L → Matrix d d ℝ)
    (s : Fin (L + 1) → d → ℝ) (g : Fin L → d → ℝ) (θ : GainParams A dIn dOut) (x : Matrix T dIn ℝ)
    (ℓ : Fin L) : gainHidden A M s g θ x ℓ.succ = gainHidden A M s g θ x ℓ.castSucc * M ℓ
      + A.f ℓ (θ.2 ℓ) (A.χ (gainHidden A M s g θ x ℓ.castSucc) * diagonal (s ℓ.castSucc)
        * θ.1.read ℓ) * θ.1.write ℓ * diagonal (g ℓ) := by
  simp [gainHidden]

omit [Fintype T] [Fintype dOut] in
/-- **"At a single timestep, (2) is a network (1): the scale folds into the matrix that reads, […]
and the gate into the matrix that writes"** […]. The gains stay as they are. -/
theorem gainEval_eq (A : GainArch T d L) (M : Fin L → Matrix d d ℝ) (s : Fin (L + 1) → d → ℝ)
    (g : Fin L → d → ℝ) (θ : GainParams A dIn dOut) (x : Matrix T dIn ℝ) :
    gainEval A M s g θ x = A.eval M (fold s g θ.1, θ.2) x := by
  have hh : ∀ ℓ, gainHidden A M s g θ x ℓ = A.hidden M (fold s g θ.1, θ.2) x ℓ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rw [gainHidden_zero, GainArch.hidden_zero]; rfl
    | succ ℓ ih =>
      rw [gainHidden_succ, GainArch.hidden_succ, ih]
      simp only [fold, Matrix.mul_assoc]
  rw [gainEval, GainArch.eval, hh]
  simp only [fold, Matrix.mul_assoc]

/-! ### Modulations as parameters -/

/-- **The parameters of a network at `S` timesteps** with free modulations: the weights, and the
modulation at every timestep. -/
abbrev GainModParams (A : GainArch T d L) (I G : Type*) (S : ℕ) (dIn dOut : Type*) : Type _ :=
  GainParams A dIn dOut × (Fin S → Modulation I G d)

/-- **The network (2) as a family of functions** of its parameters. An input is a pair of a timestep
and a matrix `x`. -/
def gainFam (A : GainArch T d L) (M : Fin L → Matrix d d ℝ) {I G : Type*} (c : Sharing L I G)
    {S : ℕ} (p : GainModParams A I G S dIn dOut) (z : Fin S × Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  gainEval A M (c.scales (p.2 z.1)) (c.gates (p.2 z.1)) p.1 z.2

/-- The matrices of the network and its modulations, without the gains. -/
def GainModParams.matrices {A : GainArch T d L} {I G : Type*} {S : ℕ}
    (p : GainModParams A I G S dIn dOut) : ModParams A.frame I G S dIn dOut :=
  (p.1.1, p.2)

/-- The folded weights at the timestep `j`. -/
def gainFold {A : GainArch T d L} {I G : Type*} (c : Sharing L I G) {S : ℕ} (j : Fin S)
    (p : GainModParams A I G S dIn dOut) : GainParams A dIn dOut :=
  (foldAt c j p.matrices, p.1.2)

omit [Fintype T] [Fintype dOut] in
theorem gainFam_eq (A : GainArch T d L) (M : Fin L → Matrix d d ℝ) {I G : Type*}
    (c : Sharing L I G) {S : ℕ} (p : GainModParams A I G S dIn dOut)
    (z : Fin S × Matrix T dIn ℝ) : gainFam A M c p z = A.eval M (gainFold c z.1 p) z.2 :=
  gainEval_eq A M _ _ _ _

/-! ### The kinds of layers -/

/-- **The score of a normalized query and a normalized key:** `ν(q) [γ_Q] R [γ_K] ν(k)^⊤`, with the
RMSNorm `ν` with the constant `ν`. -/
noncomputable def normScore {h : Type*} [Fintype h] (ν : ℝ) (R : Matrix h h ℝ) (γQ γK q k : h → ℝ) :
    ℝ :=
  ((rmsRow ν q * γQ) ᵥ* R) ⬝ᵥ (rmsRow ν k * γK)

/-- **The kinds of layers** and their widths.

* `plain s`: the kinds of `Skips.PosBlockSpec`, which have no gains: attention layers with plain
  scores, and `tanh`, GELU, SwiGLU and GeGLU layers.
* `normalized`: attention layers with normalized queries and keys, with the mask `sees`, `H` heads
  of width `d_h`, a position kernel `K(r, q)` in the place of `𝓡_{r,q}`, a fixed bias `b` on the
  scores (zero in the paper), and the constant `ν` of the RMSNorm of queries and keys. As in
  `PosBlockSpec`, `R` is the kernel at a token and the one before it. -/
inductive GainKind (T : Type) : Type 1
  | plain (s : PosBlockSpec T) : GainKind T
  | normalized (sees : T → T → Prop) [DecidableRel sees] (H dh : Type) [Fintype H] [Fintype dh]
      [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ) (R : Matrix dh dh ℝ)
      (ν : ℝ) : GainKind T

/-- **The rows of numbers that commute with `R` as diagonal matrices:** the scalings of the gains
that do not change a score. All rows for `R = 1`, and one number for each rotation plane for
rotations by different angles. -/
def diagCommutant {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ) :
    Submodule ℝ (n → ℝ) where
  carrier := {α | diagonal α * R = R * diagonal α}
  add_mem' {α β} hα hβ := by
    show diagonal (α + β) * R = R * diagonal (α + β)
    have h : diagonal (α + β) = diagonal α + diagonal β := (Matrix.diagonal_add α β).symm
    rw [h, Matrix.add_mul, Matrix.mul_add, hα, hβ]
  zero_mem' := by
    show diagonal (0 : n → ℝ) * R = R * diagonal 0
    simp
  smul_mem' c α hα := by
    show diagonal (c • α) * R = R * diagonal (c • α)
    rw [Matrix.diagonal_smul, Matrix.smul_mul, Matrix.mul_smul, hα]

namespace GainKind

variable {T : Type}

/-- The columns of the matrix that reads: for a head its queries, keys and values. -/
def r : GainKind T → Type
  | plain s => s.r
  | normalized _ H dh _ _ _ _ => H × (dh ⊕ (dh ⊕ dh))

/-- The rows of the matrix that writes. -/
def w : GainKind T → Type
  | plain s => s.w
  | normalized _ H dh _ _ _ _ => H × dh

/-- The gains: none, or `γ_Q` and `γ_K`, which the heads share. -/
def Γ : GainKind T → Type
  | plain _ => Empty
  | normalized _ _ dh _ _ _ _ => dh ⊕ dh

instance : (κ : GainKind T) → Fintype κ.r
  | plain s => inferInstanceAs (Fintype s.r)
  | normalized _ H dh _ _ _ _ => inferInstanceAs (Fintype (H × (dh ⊕ (dh ⊕ dh))))

instance : (κ : GainKind T) → Fintype κ.w
  | plain s => inferInstanceAs (Fintype s.w)
  | normalized _ H dh _ _ _ _ => inferInstanceAs (Fintype (H × dh))

instance : (κ : GainKind T) → Fintype κ.Γ
  | plain _ => inferInstanceAs (Fintype Empty)
  | normalized _ _ dh _ _ _ _ => inferInstanceAs (Fintype (dh ⊕ dh))

/-- **The map of the layer** `𝓛(v) = f(γ, v W_read) W_write`. With normalized queries and keys the
head `i` writes `∑_q π_{t,q} (v_q W_{V,i})`, where `π_t` is the softmax, over the tokens that the
mask allows, of the scores `ν(v_t W_{Q,i}) [γ_Q] K(t, q) [γ_K] ν(v_q W_{K,i})^⊤ / √d_h`. -/
noncomputable def f [Fintype T] : (κ : GainKind T) → (κ.Γ → ℝ) → Matrix T κ.r ℝ → Matrix T κ.w ℝ
  | plain s, _, M => s.f M
  | normalized sees H dh K b _ ν, γ, M => Matrix.of fun t (p : H × dh) =>
      ∑ q, attnWeights sees (Matrix.of fun t' q' => (Real.sqrt (Fintype.card dh))⁻¹
          * normScore ν (K t' q') (fun k => γ (Sum.inl k)) (fun k => γ (Sum.inr k))
            (fun k => M t' (p.1, Sum.inl k)) (fun k => M q' (p.1, Sum.inr (Sum.inl k)))
          + b p.1 t' q') t q
        * M q (p.1, Sum.inr (Sum.inr p.2))

/-- **The layer symmetries.** "`2 d_h²` for an attention head of width `d_h`, or `d_h² + d_h` with
rotary embeddings, and `1` for a hidden unit of a SwiGLU or GeGLU layer" (`PosBlockSpec.sym`). With
normalized queries and keys "`H d_h² + d_h/2` for an attention layer with rotary embeddings, and `H
d_h² + d_h` without", where `d_h/2` or `d_h` is the dimension of `diagCommutant R`. -/
noncomputable def sym : GainKind T → ℕ
  | plain s => s.sym
  | normalized _ H dh _ _ R _ =>
      Fintype.card H * Fintype.card dh ^ 2 + Module.finrank ℝ (diagCommutant R)

/-- The conditions on the tokens of an attention layer: the token `t` attends to itself and to two
other tokens `s₁`, `s₂`, possibly the same one, at which the kernel is `R` and `R²`
(`Skips.KernelAt`); without skips every token attends to itself. -/
def TokenScope {dh : Type} [Fintype dh] [DecidableEq dh] (sees : T → T → Prop)
    (K : T → T → Matrix dh dh ℝ) (R : Matrix dh dh ℝ) (t : T) (skips : Bool) : Prop :=
  sees t t ∧ (skips = false → ∀ t', sees t' t')
    ∧ ∃ s₁ s₂, KernelAt (dh := fun _ : Fin 1 => dh) sees (fun _ => K) (fun _ => R) t s₁ s₂

/-- **The scope of a layer** (Appendix A) in a network of width `d`, for the token `t`: heads of
width `d_h ≤ d` and of total width `H d_h ≥ d`, with the conditions on the tokens; at least `d`
hidden units. With normalized queries and keys the RMSNorm has a constant `ν > 0`. -/
def Scope (d : Type*) [Fintype d] (t : T) (skips : Bool) : GainKind T → Prop
  | plain (@PosBlockSpec.attention _ sees _ H dh _ _ _ K _ R) =>
      (Fintype.card dh ≤ Fintype.card d ∧ Fintype.card d ≤ Fintype.card H * Fintype.card dh)
        ∧ TokenScope sees K R t skips
  | plain s => s.Wide d
  | @normalized _ sees _ H dh _ _ _ K _ R ν =>
      (Fintype.card dh ≤ Fintype.card d ∧ Fintype.card d ≤ Fintype.card H * Fintype.card dh)
        ∧ TokenScope sees K R t skips ∧ 0 < ν

end GainKind

/-- **A network with the layers `κ 0, …, κ (L - 1)`,** of any kinds and widths, and the
normalization `χ`. -/
noncomputable abbrev GainArch.ofKinds {T : Type} {d : Type*} {L : ℕ} [Fintype T]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (κ : Fin L → GainKind T) : GainArch T d L where
  r ℓ := (κ ℓ).r
  w ℓ := (κ ℓ).w
  Γ ℓ := (κ ℓ).Γ
  f ℓ := (κ ℓ).f
  χ := χ

end Diffusion
