import NanoRecord.Model.Attention
import NanoRecord.Lemmas.Cap

/-!
# The record model

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix A: the function
`F_θ` that the record model computes at inference, for general sizes.

The index types: `P` pairs of heads (`H = 2 |P|`), `pl` planes of the rotation (`d_R = 2 |pl|`,
`d_h = 2 d_R`, `d_model = H d_h`), `hid` hidden units of an MLP, `V` the vocabulary, `NB` the rows
of the n-gram table (both halves), `F` the hidden features of the four small nets, `cs` and `cg`
the leading channels that the gate of the first step and the gates of the value embeddings read.
A sequence has `n` tokens, the positions `Fin n`, counted from `0`.

* `Consts`: what is fixed. The rows of the n-gram table and the sign rows that the token `t` of a
  sequence `z` reads are arbitrary fixed functions of `z` and `t`; this covers the four hashes, the
  reserved rows and the rules for the first tokens. The activation `act` of the four small nets is
  arbitrary (GELU in the record), and so is the number `par i` in the phase of a paired head
  (`i mod 2` in the record).
* `Params`: the parameters `θ`. The eleven MLPs `0, …, 6, 8, 8', 9, 10` have the numbers
  `0, …, 10` in this order, so `8` is the MLP `8'` and `9`, `10` are the MLPs `9`, `10`; the gates
  `Γ^1, Γ^2, Γ^8` have the numbers `0, 1, 2`, each split into its rows `Γs` for the stream and
  `Γu` for the embedding. The gains `ra`, `pa`, `rm`, `pm` are indexed by all eleven layers; the
  model reads `ra ℓ` for `ℓ ∈ {0, …, 5, 7, 8, 9}`, `pa ℓ` for `ℓ ∈ {0, 1, 2, 3, 5, 8}`, `rm ℓ` for
  `ℓ ≤ 9` and `pm ℓ` for `ℓ ∈ {0, …, 6, 8, 9}`.
* `x0`, `ngram`, `gpre`, `gpost`, `muNet`, …: the quantities of Appendix A, in its order.
* `forward`: `F_θ(z)`, the probabilities of the next token at every position.

More general than the paper, which is the case `P = Fin 3`, `pl = Fin 32`, `cs = Fin 12`,
`cg = Fin 6`, `F = Fin 64`:
* The constants are arbitrary: `ε`, the angles `ϑ` and the scales `σR`, `σh` are any real numbers
  and the windows `ωs`, `ωl` any natural numbers, where the paper has `ε = 2⁻²³`, distinct angles
  in `(0, π)`, positive scales and `ω_s < ω_l`. A statement on `forward` that needs one of these
  says so as a hypothesis. For `ε ≤ 0` and a row with `‖v‖² / n + ε ≤ 0`, `rmsRow` is zero.
* The sign rows `sgnB`, `sgnT` are arbitrary real rows, where the paper has rows of `S` with the
  entries `±1`.
* The fields `ra 6`, `ra 10`, `pa 4`, `pa 6`, `pa 7`, `pa 9`, `pa 10`, `rm 10`, `pm 7` and `pm 10`
  are not read by `forward`; they are no parameters of the paper.
* The tokens of a sequence are counted from `0`, in the paper from `1`. The scores depend on the
  numbers of two tokens only through their difference (`scoreNarrow_eq`, `scoreWide_eq`,
  `scorePaired_eq` in `Model/Steps.lean`), and the phase `2t + par i` of a paired head is the
  paper's `2(t − 1) + (i mod 2)` for the token `t + 1`.
-/

namespace NanoRecord

open Matrix Skips

/-- What is fixed in the model. -/
structure Consts (n : ℕ) (P pl V NB cs cg : Type*) where
  /-- the constant of RMSNorm -/
  ε : ℝ
  /-- the angles of the rotation -/
  ϑ : pl → ℝ
  /-- the scale of the scores of narrow queries and keys -/
  σR : ℝ
  /-- the scale of the scores of wide queries and keys -/
  σh : ℝ
  /-- the short window -/
  ωs : ℕ
  /-- the long window -/
  ωl : ℕ
  /-- the number of a head in its phase (`i mod 2` in the record) -/
  par : Head P → ℤ
  /-- the activation of the four small nets (GELU in the record) -/
  act : ℝ → ℝ
  /-- the row of the first half of the n-gram table that a token reads -/
  rowB : (Fin n → V) → Fin n → NB
  /-- the row of the second half of the n-gram table that a token reads -/
  rowT : (Fin n → V) → Fin n → NB
  /-- the sign row for the first half -/
  sgnB : (Fin n → V) → Fin n → Chan P pl → ℝ
  /-- the sign row for the second half -/
  sgnT : (Fin n → V) → Fin n → Chan P pl → ℝ
  /-- the leading channels that the gate of the first step reads -/
  leadS : cs → Chan P pl
  /-- the leading channels that the gates of the value embeddings read -/
  leadG : cg → Chan P pl

/-- The outputs of the gate net `g_pre`: `α¹, α³, a³ ∈ ℝ^H` (numbers `0, 1, 2`) and
`ξ⁰, ξ¹, ξ², η⁰, η¹` (numbers `0, …, 4`). -/
abbrev OutPre (P : Type*) := (Fin 3 × Head P) ⊕ Fin 5

/-- The outputs of the gate net `g_post`: `a¹⁰ ∈ ℝ^H` and `ξ⁴, ξ⁵, ξ⁷, η⁴, η⁵, η⁹, κ`
(numbers `0, …, 6`). -/
abbrev OutPost (P : Type*) := Head P ⊕ Fin 7

/-- The parameters of the model. -/
structure Params (P pl hid V NB F cs cg : Type*) where
  /-- the embedding -/
  E : V → Chan P pl → ℝ
  /-- the readout -/
  D : Matrix (Chan P pl) V ℝ
  /-- the n-gram table -/
  B : NB → Chan P pl → ℝ
  /-- the value embedding of layer 1 -/
  Ev1 : V → Chan P pl → ℝ
  /-- the value embedding of layer 2 -/
  Ev2 : V → Chan P pl → ℝ
  /-- the value embedding of layer 8 -/
  Ev8 : V → Chan P pl → ℝ
  /-- the value embedding of layer 10 -/
  Ev10 : V → Chan P pl → ℝ
  /-- attention of layer 0 (paired heads) -/
  a0 : AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)
  /-- attention of layer 1 (narrow values) -/
  a1 : AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)
  /-- attention of layer 2 (paired heads) -/
  a2 : AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)
  /-- attention of layer 3 (wide queries and keys) -/
  a3 : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)
  /-- attention of layer 5 (paired heads) -/
  a5 : AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)
  /-- attention of layer 8 (narrow values) -/
  a8 : AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)
  /-- attention of layer 10 (wide queries and keys) -/
  a10 : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)
  /-- `W_read` of the eleven MLPs -/
  Wr : Fin 11 → Matrix (Chan P pl) hid ℝ
  /-- `W_write` of the eleven MLPs -/
  Ww : Fin 11 → Matrix hid (Chan P pl) ℝ
  /-- the gains `r_a^ℓ` -/
  ra : Fin 11 → ℝ
  /-- the gains `p_a^ℓ` -/
  pa : Fin 11 → ℝ
  /-- the gains `r_m^ℓ` -/
  rm : Fin 11 → ℝ
  /-- the gains `p_m^ℓ` -/
  pm : Fin 11 → ℝ
  /-- `λ_s` -/
  lamS : ℝ
  /-- `λ_k` -/
  lamK : ℝ
  /-- the row `w_s` -/
  ws : cs → ℝ
  /-- the first rows of `Γ^1, Γ^2, Γ^8`, for the stream -/
  Γs : Fin 3 → Matrix cg (Head P) ℝ
  /-- the last rows of `Γ^1, Γ^2, Γ^8`, for the embedding -/
  Γu : Fin 3 → Matrix cg (Head P) ℝ
  /-- the gain `γ` of the two gate nets -/
  γ : ℝ
  /-- `A_pre` -/
  Apre : Matrix (Chan P pl) F ℝ
  /-- `B_pre` -/
  Bpre : Matrix F (OutPre P) ℝ
  /-- `b_pre` -/
  bpre : OutPre P → ℝ
  /-- `A_post` -/
  Apost : Matrix (Chan P pl) F ℝ
  /-- `B_post` -/
  Bpost : Matrix F (OutPost P) ℝ
  /-- `b_post` -/
  bpost : OutPost P → ℝ
  /-- `A_μ` -/
  Amu : Matrix (Chan P pl) F ℝ
  /-- `B_μ` -/
  Bmu : Matrix F (Fin 14) ℝ
  /-- `b_μ` -/
  bmu : Fin 14 → ℝ
  /-- `A_ν` -/
  Anu : Matrix (Chan P pl) F ℝ
  /-- `B_ν` -/
  Bnu : Matrix F (Fin 10) ℝ
  /-- `b_ν` -/
  bnu : Fin 10 → ℝ
  /-- `Δ`: the entry `Δ f k g` belongs to the feature `f`, the source `k` and the group `g` -/
  Δ : F → Fin 10 → Head P × Fin 2 → ℝ

variable {n : ℕ} {P pl hid V NB F cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs] [Fintype cg]

/-- A stream: one row of channels for every token. -/
abbrev Stream (n : ℕ) (P pl : Type*) := Fin n → Chan P pl → ℝ

/-- `Mlp_j(n) = ReLU(n W_read)² W_write`. -/
def mlp (Wr : Matrix (Chan P pl) hid ℝ) (Ww : Matrix hid (Chan P pl) ℝ) (nr : Chan P pl → ℝ) :
    Chan P pl → ℝ :=
  (fun k => (max ((nr ᵥ* Wr) k) 0) ^ 2) ᵥ* Ww

/-- The hidden features of a small net: the activation of `x A`. -/
def feats (act : ℝ → ℝ) (A : Matrix (Chan P pl) F ℝ) (x : Chan P pl → ℝ) : F → ℝ :=
  fun f => act ((x ᵥ* A) f)

section Forward

variable (c : Consts n P pl V NB cs cg) (θ : Params P pl hid V NB F cs cg) (z : Fin n → V)

/-- RMSNorm of every row of a stream. -/
noncomputable def normS (x : Stream n P pl) : Stream n P pl :=
  fun t => rmsRow c.ε (x t)

/-- Step 1 of the inputs: the smear, then RMSNorm. `x⁰_t = N(x_t)`, with `x_1 = e_1` and
`x_t = e_t + λ_s sig(e_t[1:12] w_sᵀ) e_{t−1}` for the later tokens. -/
noncomputable def x0 : Stream n P pl :=
  fun t => rmsRow c.ε
    (if (t : ℕ) = 0 then θ.E (z t)
      else θ.E (z t) + (θ.lamS * sig (∑ k, θ.E (z t) (c.leadS k) * θ.ws k)) • θ.E (z (predFin t)))

/-- Step 2: the n-gram vector `b_t = B[β_t] ⊙ S[ς_t] + B[β'_t] ⊙ S[ς'_t]`. -/
def ngram : Stream n P pl :=
  fun t => θ.B (c.rowB z t) * c.sgnB z t + θ.B (c.rowT z t) * c.sgnT z t

/-- Step 4: the pre gate `g_pre(x⁰_t) = γ (act(x⁰_t A_pre) B_pre + b_pre)`. -/
noncomputable def gpre (t : Fin n) : OutPre P → ℝ :=
  θ.γ • (feats c.act θ.Apre (x0 c θ z t) ᵥ* θ.Bpre + θ.bpre)

/-- The gated value embedding `ũ^ℓ` of a layer `ℓ ∈ {1, 2, 8}`, from the stream `x` at the start
of the layer and the rows `u` of the embedding:
`ũ|_i = 2 sig([N(x)[1:6], u[1:6]] Γ^ℓ)_i u|_i`. -/
noncomputable def gatedVE (Γs Γu : Matrix cg (Head P) ℝ) (x u : Stream n P pl) : Stream n P pl :=
  fun t ch =>
    2 * sig (((fun k => rmsRow c.ε (x t) (c.leadG k)) ᵥ* Γs) ch.1
        + ((fun k => u t (c.leadG k)) ᵥ* Γu) ch.1) * u t ch

/-- The slices of a row of channels, as the `aux` of an attention layer with wide values. -/
def auxWide (y : Stream n P pl) : Fin n → Head P → Wide pl → ℝ :=
  fun t i e => y t (i, e)

/-- The first group of every slice, as the `aux` of an attention layer with narrow values. -/
def auxNarrow (y : Stream n P pl) : Fin n → Head P → Rot pl → ℝ :=
  fun t i r => y t (i, (0, r))

/-- The sequence of a pair in a layer with paired heads: its phases `2(t−1) + (i mod 2)`, counted
here from the first token as `2t + par i`. -/
def pairPhase (j : P) (x : Fin n × Fin 2) : ℤ :=
  2 * ((x.1 : ℕ) : ℤ) + c.par (x.2, j)

/-- The attention sublayer of a layer with paired heads (0, 2, 5), with gain `cℓ` on its output
and with `aux` added to the values (zero in the layers 0 and 5). -/
noncomputable def attnPaired (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ) : Stream n P pl :=
  a.out cℓ
    (ybarPaired (windowPaired c.ωs)
      (fun j => scorePaired c.ϑ c.σR (pairPhase c j)
        (fun x => a.qhat c.ε nr x.1 (x.2, j)) (fun x => a.khat c.ε nr x.1 (x.2, j)))
      (a.val nr aux))

/-- The attention sublayer of the layers 1 and 8: narrow queries, keys and values, the short
window; `α` is `none` in layer 8. -/
noncomputable def attnNarrow (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Rot pl → ℝ)
    (α : Option (Fin n → Head P → ℝ)) : Stream n P pl :=
  let v := a.val nr aux
  let ybar := ybarSingle (window c.ωs)
    (fun i => scoreNarrow c.ϑ c.σR (fun t => a.qhat c.ε nr t i) (fun t => a.khat c.ε nr t i)) v
  a.out cℓ (fun t i => match α with
    | some al => projClamp (al t i) (ybar t i) (v t i)
    | none => ybar t i)

/-- The attention sublayer of the layers 3 and 10: wide queries, keys and values, the key
offset, the long window, the gate `g` on the output of every head; `α` is `none` in layer 10. -/
noncomputable def attnWide (a : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ)
    (α : Option (Fin n → Head P → ℝ)) (g : Fin n → Head P → ℝ) : Stream n P pl :=
  let v := a.val nr aux
  let ybar := ybarSingle (window c.ωl)
    (fun i => scoreWide c.ϑ c.σh (fun t => a.qhat c.ε nr t i) (fun t => a.khat c.ε nr t i)) v
  a.out cℓ (fun t i => g t i • match α with
    | some al => projClamp (al t i) (ybar t i) (v t i)
    | none => ybar t i)

/-- The second assignment of a layer: `x ← r_m x + p_m Mlp_j(N(x))`. -/
noncomputable def mlpStep (j : Fin 11) (r p : ℝ) (x : Stream n P pl) : Stream n P pl :=
  fun t => r • x t + p • mlp (θ.Wr j) (θ.Ww j) (rmsRow c.ε (x t))

/-- The rows of a value embedding at the tokens of the sequence. -/
def rowsOf (Ev : V → Chan P pl → ℝ) : Stream n P pl := fun t => Ev (z t)

/-- The start of the stream: `c⁰ = x⁰ + η⁰ b`. -/
noncomputable def c0 : Stream n P pl :=
  fun t => x0 c θ z t + gpre c θ z t (Sum.inr 3) • ngram c θ z t

/-- The stream after the first assignment of layer 0. -/
noncomputable def hbar0 : Stream n P pl :=
  fun t => θ.ra 0 • c0 c θ z t
    + attnPaired c θ.a0 (θ.a0.s1 * θ.pa 0) (normS c (c0 c θ z)) 0 t
    + gpre c θ z t (Sum.inr 0) • x0 c θ z t

/-- The stream after layer 0. -/
noncomputable def h0 : Stream n P pl := mlpStep c θ 0 (θ.rm 0) (θ.pm 0) (hbar0 c θ z)

/-- The stream after the first assignment of layer 1. -/
noncomputable def hbar1 : Stream n P pl :=
  fun t => θ.ra 1 • h0 c θ z t
    + attnNarrow c θ.a1 (θ.a1.s1 * θ.pa 1) (normS c (h0 c θ z))
        (auxNarrow (gatedVE c (θ.Γs 0) (θ.Γu 0) (h0 c θ z) (rowsOf z θ.Ev1)))
        (some fun t i => gpre c θ z t (Sum.inl (0, i))) t
    + gpre c θ z t (Sum.inr 1) • x0 c θ z t + gpre c θ z t (Sum.inr 4) • ngram c θ z t

/-- The stream after layer 1. -/
noncomputable def h1 : Stream n P pl := mlpStep c θ 1 (θ.rm 1) (θ.pm 1) (hbar1 c θ z)

/-- The stream after the first assignment of layer 2. -/
noncomputable def hbar2 : Stream n P pl :=
  fun t => θ.ra 2 • h1 c θ z t
    + attnPaired c θ.a2 (θ.a2.s1 * θ.pa 2) (normS c (h1 c θ z))
        (auxWide (gatedVE c (θ.Γs 1) (θ.Γu 1) (h1 c θ z) (rowsOf z θ.Ev2))) t
    + gpre c θ z t (Sum.inr 2) • x0 c θ z t

/-- The stream after layer 2. -/
noncomputable def h2 : Stream n P pl := mlpStep c θ 2 (θ.rm 2) (θ.pm 2) (hbar2 c θ z)

/-- The stream after the first assignment of layer 3. -/
noncomputable def hbar3 : Stream n P pl :=
  fun t => θ.ra 3 • h2 c θ z t
    + attnWide c θ.a3 (θ.a3.s1 * θ.pa 3) (normS c (h2 c θ z)) 0
        (some fun t i => gpre c θ z t (Sum.inl (1, i)))
        (fun t i => gpre c θ z t (Sum.inl (2, i))) t

/-- The saved state `c³`: the stream after layer 3. -/
noncomputable def c3 : Stream n P pl := mlpStep c θ 3 (θ.rm 3) (θ.pm 3) (hbar3 c θ z)

/-- The post gate `g_post(c³_t) = γ (act(c³_t A_post) B_post + b_post)`. -/
noncomputable def gpost (t : Fin n) : OutPost P → ℝ :=
  θ.γ • (feats c.act θ.Apost (c3 c θ z t) ᵥ* θ.Bpost + θ.bpost)

/-- The stream after the first assignment of layer 4: `r_a⁴ c³ + ξ⁴ x⁰ + η⁴ b`. -/
noncomputable def hbar4 : Stream n P pl :=
  fun t => θ.ra 4 • c3 c θ z t + gpost c θ z t (Sum.inr 0) • x0 c θ z t
    + gpost c θ z t (Sum.inr 3) • ngram c θ z t

/-- The stream after layer 4. -/
noncomputable def h4 : Stream n P pl := mlpStep c θ 4 (θ.rm 4) (θ.pm 4) (hbar4 c θ z)

/-- The stream after the first assignment of layer 5. -/
noncomputable def hbar5 : Stream n P pl :=
  fun t => θ.ra 5 • h4 c θ z t
    + attnPaired c θ.a5 (θ.a5.s1 * θ.pa 5) (normS c (h4 c θ z)) 0 t
    + gpost c θ z t (Sum.inr 1) • x0 c θ z t + gpost c θ z t (Sum.inr 4) • ngram c θ z t

/-- The stream after layer 5. -/
noncomputable def h5 : Stream n P pl := mlpStep c θ 5 (θ.rm 5) (θ.pm 5) (hbar5 c θ z)

/-- The stream after the first assignment of layer 6: `h⁵ + sig(λ_k) κ c³`. -/
noncomputable def hbar6 : Stream n P pl :=
  fun t => h5 c θ z t + (sig θ.lamK * gpost c θ z t (Sum.inr 6)) • c3 c θ z t

/-- The stream after layer 6. -/
noncomputable def h6 : Stream n P pl := mlpStep c θ 6 (θ.rm 6) (θ.pm 6) (hbar6 c θ z)

/-- The stream after the first assignment of layer 7: `r_a⁷ h⁶ + ξ⁷ x⁰`. -/
noncomputable def hbar7 : Stream n P pl :=
  fun t => θ.ra 7 • h6 c θ z t + gpost c θ z t (Sum.inr 2) • x0 c θ z t

/-- The saved state `c⁷ = r_m⁷ h̄⁷`. -/
noncomputable def c7 : Stream n P pl := fun t => θ.rm 7 • hbar7 c θ z t

/-- The stream after the first assignment of layer 8. -/
noncomputable def hbar8 : Stream n P pl :=
  fun t => θ.ra 8 • c7 c θ z t
    + attnNarrow c θ.a8 (θ.a8.s1 * θ.pa 8) (normS c (c7 c θ z))
        (auxNarrow (gatedVE c (θ.Γs 2) (θ.Γu 2) (c7 c θ z) (rowsOf z θ.Ev8))) none t

/-- The stream after layer 8, with its two MLPs `8` and `8'`. -/
noncomputable def h8 : Stream n P pl :=
  fun t => θ.rm 8 • hbar8 c θ z t
    + θ.pm 8 • (mlp (θ.Wr 7) (θ.Ww 7) (rmsRow c.ε (hbar8 c θ z t))
      + mlp (θ.Wr 8) (θ.Ww 8) (rmsRow c.ε (hbar8 c θ z t)))

/-- The stream after the first assignment of layer 9: `r_a⁹ h⁸ + η⁹ b`. -/
noncomputable def hbar9 : Stream n P pl :=
  fun t => θ.ra 9 • h8 c θ z t + gpost c θ z t (Sum.inr 5) • ngram c θ z t

/-- The saved state `c⁹`: the stream after layer 9. -/
noncomputable def c9 : Stream n P pl := mlpStep c θ 9 (θ.rm 9) (θ.pm 9) (hbar9 c θ z)

/-- The coefficients `μ(c⁹_t) = 0.1 (act(c⁹_t A_μ) B_μ + b_μ)`. -/
noncomputable def muNet (t : Fin n) : Fin 14 → ℝ :=
  (0.1 : ℝ) • (feats c.act θ.Amu (c9 c θ z t) ᵥ* θ.Bmu + θ.bmu)

/-- The `aux` of layer 10: `aux|_i = m_i u¹⁰|_i + (μ₀ c⁰ + μ₁ c⁷ + μ₂ c⁹)|_i`, with `m_i = μ₆` for
the heads `i < H/2` and `μ₇` for the others. -/
noncomputable def aux10 : Fin n → Head P → Wide pl → ℝ :=
  fun t i e => (if i.1 = 0 then muNet c θ z t 6 else muNet c θ z t 7) * θ.Ev10 (z t) (i, e)
    + (muNet c θ z t 0 * c0 c θ z t (i, e) + muNet c θ z t 1 * c7 c θ z t (i, e)
      + muNet c θ z t 2 * c9 c θ z t (i, e))

/-- `x' = (1 + μ₅) c⁹ + μ₃ c⁰ + μ₄ c⁷`. -/
noncomputable def xPrime : Stream n P pl :=
  fun t => (1 + muNet c θ z t 5) • c9 c θ z t + muNet c θ z t 3 • c0 c θ z t
    + muNet c θ z t 4 • c7 c θ z t

/-- `x'' = μ₈ x' + μ₉ Attn₁₀(N(c⁷); aux, a¹⁰) + μ₁₀ c⁰ + μ₁₁ b`. -/
noncomputable def xSecond : Stream n P pl :=
  fun t => muNet c θ z t 8 • xPrime c θ z t
    + muNet c θ z t 9 • attnWide c θ.a10 θ.a10.s1 (normS c (c7 c θ z)) (aux10 c θ z) none
        (fun t i => gpost c θ z t (Sum.inl i)) t
    + muNet c θ z t 10 • c0 c θ z t + muNet c θ z t 11 • ngram c θ z t

/-- `n¹⁰ = N(x'')`. -/
noncomputable def n10 : Stream n P pl := normS c (xSecond c θ z)

/-- The stream after layer 10: `μ₁₂ x'' + μ₁₃ Mlp₁₀(n¹⁰)`. -/
noncomputable def h10 : Stream n P pl :=
  fun t => muNet c θ z t 12 • xSecond c θ z t
    + muNet c θ z t 13 • mlp (θ.Wr 10) (θ.Ww 10) (n10 c θ z t)

/-- The ten sources of the final mix, in the order of the paper:
`c⁰, c⁷, c⁹, u¹, c³, u², u¹⁰, u⁸, n¹⁰, N(c⁷)`. -/
noncomputable def source (k : Fin 10) : Stream n P pl :=
  ![c0 c θ z, c7 c θ z, c9 c θ z, rowsOf z θ.Ev1, c3 c θ z, rowsOf z θ.Ev2, rowsOf z θ.Ev10,
    rowsOf z θ.Ev8, n10 c θ z, normS c (c7 c θ z)] k

/-- The weight of the source `k` on the group `g` at the token `t`:
`ν_k + δ_{k,g} = 0.1 (act(h¹⁰_t A_ν) (B_ν[·, k] + Δ_{·,k,g}) + b_ν[k])`. -/
noncomputable def mixWeight (t : Fin n) (k : Fin 10) (g : Head P × Fin 2) : ℝ :=
  0.1 * ((feats c.act θ.Anu (h10 c θ z t) ⬝ᵥ fun f => θ.Bnu f k + θ.Δ f k g) + θ.bnu k)

/-- The final mix: `x^f⟨g⟩ = x⟨g⟩ + Σ_k (ν_k + δ_{k,g}) source_k⟨g⟩`. -/
noncomputable def xFinal : Stream n P pl :=
  fun t ch => h10 c θ z t ch
    + ∑ k, mixWeight c θ z t k (ch.1, ch.2.1) * source c θ z k t ch

/-- **The record model:** `F_θ(z)_t = softmax(cap(N(x^f_t) D))`. -/
noncomputable def forward : Fin n → V → ℝ :=
  fun t => softmaxRow fun o => capLogit ((rmsRow c.ε (xFinal c θ z t) ᵥ* θ.D) o)

end Forward

end NanoRecord
