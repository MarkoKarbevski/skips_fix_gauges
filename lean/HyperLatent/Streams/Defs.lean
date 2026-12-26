import SkipsLean.Imports

/-!
# Networks with several streams

Paper, Section 4. "With `n` streams, the hidden state of a token is a matrix `h_ℓ ∈ ℝ^{n × d}` with
one row per stream. Layer `ℓ` reads one combination of the streams, with weights
`a_ℓ ∈ ℝ^{1 × n}`, mixes the streams with a matrix `A_ℓ ∈ ℝ^{n × n}`, and writes with weights
`b_ℓ ∈ ℝ^{n × 1}`:

  `h_0 = 𝟏 x E`,  `h_ℓ = A_ℓ h_{ℓ-1} + b_ℓ 𝓛_ℓ(χ(a_ℓ h_{ℓ-1}))`,  `y = χ(𝟏^⊤ h_L) D`   (5)

at every token, where `𝟏 ∈ ℝ^{n × 1}` is the column of ones."

Here a hidden state is a family `h : Fin n → Matrix T d ℝ` with one matrix per stream, whose rows
are the tokens, so `h i t` is row `i` of the paper's `h_ℓ` at the token `t`. The connections
`a_ℓ`, `A_ℓ`, `b_ℓ` may depend on the token and on the hidden state (`Connections`), so the same
definition holds the static hyper-connections (`Connections.static`) and those of mHC
(`HyperLatent/Manifold/Defs.lean`). The layers are arbitrary maps `Lyr ℓ` of `ℝ^{T × d}`. The map
`χ` may be different at every place: `χ ℓ` is the one through which the hidden state `ℓ` is read,
so the layer `ℓ : Fin L` reads through `χ ℓ.castSucc` and the readout through `χ (Fin.last L)`. In
the paper all of them are the identity, or RMSNorms that may have different constants
(`HiddenNorm`). The case of one stream with `a = A = b = 1` is the residual network
(`residualEval`, equation (1)).
-/

namespace HyperLatent

open Matrix

variable {T d dIn dOut : Type} {n L : ℕ} [Fintype d] [Fintype dIn]

/-- **The connections of a layer** at every token: the read weights `a`, the mixing matrix `A` and
the write weights `b`. -/
structure Connections (T : Type) (n : ℕ) where
  a : T → Fin n → ℝ
  A : T → Matrix (Fin n) (Fin n) ℝ
  b : T → Fin n → ℝ

/-- Connections that are the same for every token. -/
def Connections.static (a : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Connections T n :=
  ⟨fun _ => a, fun _ => A, fun _ => b⟩

/-- The combination `a h` of the streams that a layer reads. -/
def Connections.read (c : Connections T n) (h : Fin n → Matrix T d ℝ) : Matrix T d ℝ :=
  Matrix.of fun t k => ∑ i, c.a t i * h i t k

/-- The step `A h + b o` of the streams, for the output `o` of the layer. -/
def Connections.step (c : Connections T n) (h : Fin n → Matrix T d ℝ) (o : Matrix T d ℝ) :
    Fin n → Matrix T d ℝ :=
  fun i => Matrix.of fun t k => ∑ j, c.A t i j * h j t k + c.b t i * o t k

/-- **The hidden states of a network with `n` streams, equation (5):** all streams start with `u`,
and layer `ℓ` has the connections `conn ℓ h`, which may depend on the hidden state `h` that it
finds. -/
def streamHidden (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (conn : Fin L → (Fin n → Matrix T d ℝ) → Connections T n) (u : Matrix T d ℝ) :
    Fin (L + 1) → Fin n → Matrix T d ℝ :=
  Fin.induction (fun _ => u) fun ℓ h =>
    (conn ℓ h).step h (Lyr ℓ (χ ℓ.castSucc ((conn ℓ h).read h)))

/-- **The function of a network with `n` streams, equation (5):** `y = χ(𝟏^⊤ h_L) D`. -/
def streamEval (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (conn : Fin L → (Fin n → Matrix T d ℝ) → Connections T n) (E : Matrix dIn d ℝ)
    (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  χ (Fin.last L) (∑ i, streamHidden Lyr χ conn (x * E) (Fin.last L) i) * D

/-- **The hidden states of a residual network, equation (1):** `h_ℓ = h_{ℓ-1} + 𝓛_ℓ(χ(h_{ℓ-1}))`. -/
def residualHidden (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (u : Matrix T d ℝ) : Fin (L + 1) → Matrix T d ℝ :=
  Fin.induction u fun ℓ h => h + Lyr ℓ (χ ℓ.castSucc h)

/-- **The function of a residual network, equation (1):** `y = χ(h_L) D`. -/
def residualEval (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  χ (Fin.last L) (residualHidden Lyr χ (x * E) (Fin.last L)) * D

section Unfold

variable (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ) (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
  (conn : Fin L → (Fin n → Matrix T d ℝ) → Connections T n) (u : Matrix T d ℝ)

omit [Fintype d] in
@[simp] theorem streamHidden_zero (i : Fin n) : streamHidden Lyr χ conn u 0 i = u := rfl

omit [Fintype d] in
theorem streamHidden_succ (ℓ : Fin L) :
    streamHidden Lyr χ conn u ℓ.succ
      = (conn ℓ (streamHidden Lyr χ conn u ℓ.castSucc)).step
          (streamHidden Lyr χ conn u ℓ.castSucc)
          (Lyr ℓ (χ ℓ.castSucc ((conn ℓ (streamHidden Lyr χ conn u ℓ.castSucc)).read
            (streamHidden Lyr χ conn u ℓ.castSucc)))) := by
  simp only [streamHidden, Fin.induction_succ]

omit [Fintype d] in
@[simp] theorem residualHidden_zero : residualHidden Lyr χ u 0 = u := rfl

omit [Fintype d] in
theorem residualHidden_succ (ℓ : Fin L) :
    residualHidden Lyr χ u ℓ.succ
      = residualHidden Lyr χ u ℓ.castSucc
        + Lyr ℓ (χ ℓ.castSucc (residualHidden Lyr χ u ℓ.castSucc)) := by
  simp only [residualHidden, Fin.induction_succ]

end Unfold

/-- **The function of a network with static hyper-connections:** the `n² + 2n` numbers `a_ℓ`, `A_ℓ`,
`b_ℓ` of every layer are parameters, the same for every token. -/
def staticEval (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (a : Fin L → Fin n → ℝ) (A : Fin L → Matrix (Fin n) (Fin n) ℝ) (b : Fin L → Fin n → ℝ)
    (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  streamEval Lyr χ (fun ℓ _ => Connections.static (a ℓ) (A ℓ) (b ℓ)) E D x

end HyperLatent
