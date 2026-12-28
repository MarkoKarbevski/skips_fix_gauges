import LSTM.General.Tail
import LinearHybrid.Words.Defs
import SkipsLean.OneHot.Softmax

/-!
# Networks that read words: the definitions

Paper, Section 5: "A language model reads one word of a vocabulary at every token. The embedding `E`
is then a table with one row for each word, its *word vector*." Appendix C: "A sequence of words is
an input `x ∈ {0,1}^{T × n_vocab}` with a single `1` in every row, at the word of this token. So the
rows of `h_0 = x E` are the word vectors of the sequence. The functional dimension is the rank of
the Jacobian on the batch of all sequences of words. […] The readout may have a bias `b_D`."

The vocabulary is a finite type `V`. The functional dimension on all sequences of words is
`LinearHybrid.funDimWords`. Two tokens are enough for the lower bound, as in Appendix B.

* `ReadParams`, `withOnes`, `readFam`: networks that end with a readout. A readout with a bias is a
  matrix with one more row, which is read with the number `1`: `y = (χ(h_L), 1) D`. The type `β` has
  one element for a bias and none without.
* `softmaxReadFam`: the same with a softmax at the end.
* `wordRead`: what the readout of a network of `Block`s reads.
* `Block.EverywhereRegular`: Appendix C.1, "The weights after the first layer": there are weights
  of the block at which the derivative in the hidden state is injective at every hidden state.
* `Block.ReadsWords`: what the theorem on words needs of the first layer, which has no skip:
  Proposition 8 (a), "the free segment `{h_0}` contributes `d² + d` in the place of `dim 𝔤`."
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

/-! ### Networks that end with a readout -/

/-- **The parameters of a network that ends with a matrix:** those before it, a point of `Ω`, and
the matrix, with rows numbered by `e`. -/
def ReadParams (Ω e dOut : Type) : Type := Ω × Matrix e dOut ℝ

section Instances

variable {Ω e dOut : Type} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [Fintype e] [Fintype dOut]

noncomputable instance : NormedAddCommGroup (ReadParams Ω e dOut) :=
  inferInstanceAs (NormedAddCommGroup (Ω × Matrix e dOut ℝ))

noncomputable instance : NormedSpace ℝ (ReadParams Ω e dOut) :=
  inferInstanceAs (NormedSpace ℝ (Ω × Matrix e dOut ℝ))

instance [FiniteDimensional ℝ Ω] : FiniteDimensional ℝ (ReadParams Ω e dOut) :=
  inferInstanceAs (FiniteDimensional ℝ (Ω × Matrix e dOut ℝ))

noncomputable instance : MeasurableSpace (ReadParams Ω e dOut) := borel _

instance : BorelSpace (ReadParams Ω e dOut) := ⟨rfl⟩

end Instances

/-- The rows of `h` with further entries `1`, one for every element of `β`. -/
def withOnes (β : Type) {T d : Type} (h : Matrix T d ℝ) : Matrix T (d ⊕ β) ℝ :=
  Matrix.of fun t => Sum.elim (h t) fun _ => 1

variable {T d β V dOut Ω : Type} [Fintype d] [Fintype β] [Fintype V]

/-- **A network that ends with a readout** `D`: the outputs `(H(ω)(x), 1) D`, where `H(ω)(x)` is
what the readout reads at the weights `ω` before it. The rows of `D` in `β` are the bias. -/
def readFam (β : Type) [Fintype β] (H : Ω → Matrix T V ℝ → Matrix T d ℝ)
    (θ : ReadParams Ω (d ⊕ β) dOut) (x : Matrix T V ℝ) : Matrix T dOut ℝ :=
  withOnes β (H θ.1 x) * θ.2

/-- **The same with a softmax at the end.** -/
noncomputable def softmaxReadFam (β : Type) [Fintype β] [Fintype dOut]
    (H : Ω → Matrix T V ℝ → Matrix T d ℝ) (θ : ReadParams Ω (d ⊕ β) dOut) (x : Matrix T V ℝ) :
    Matrix T dOut ℝ :=
  Skips.softmaxRows (readFam β H θ x)

/-- **What the readout of a network of blocks reads:** `χ(h_L)`, where `h_0 = x E` for the table `E`
of the word vectors. -/
noncomputable def wordRead {L : ℕ} (b : Fin L → Block d) (χ : Normalization) (T : ℕ)
    (p : Matrix V d ℝ × BlockWts b) (x : Matrix (Fin T) V ℝ) : Matrix (Fin T) d ℝ :=
  χ.map (hidden b T p.2 (x * p.1) (Fin.last L))

/-! ### What is needed of the layers -/

omit [Fintype β] [Fintype V] in
/-- **There are weights of the block at which the derivative in the hidden state is injective at
every hidden state** of two tokens. -/
def Block.EverywhereRegular (b : Block d) : Prop :=
  ∃ q : b.Wt, ∀ h : Matrix (Fin 2) d ℝ, Function.Injective (fderiv ℝ (b.out 2 q) h)

open Classical in
/-- **What the theorem on words needs of the first layer,** a block `b` without a skip that reads
the word vectors through `χ₀`; `plain` says that the layer is plain.

* `absorbs`: "it can absorb the map `e ↦ e G + a` of all word vectors, with `W ↦ G⁻¹ W` and
  `b ↦ b - a G⁻¹ W`", "Under pre-RMSNorm they act on the normalized word vectors", to first order:
  if `χ₀(h)` moves by `χ₀(h) Z + a`, a direction of the weights that is linear in `(Z, a)` keeps the
  output of the block fixed.
* `words`: Appendix C.2. All values of `h_1` lie in a compact set `𝒦`. Whatever part `r` of a
  network comes after the block, if its derivative is injective on `𝒦`, then for every large
  vocabulary there are a table and weights of the block at which the directions that are flat on all
  sequences of two words have at most the dimension `d² + d`, plus that of the pairs `(Z', η')` of
  `r`, or of the `η'` with `(0, η')` if the layer is plain. -/
structure Block.ReadsWords (b : Block d) (plain : Prop) (χ₀ : Normalization) : Prop where
  absorbs : ∀ q : b.Wt, ∃ τ : (Matrix d d ℝ × (d → ℝ)) →ₗ[ℝ] b.Wt, ∀ (Z : Matrix d d ℝ) (a : d → ℝ)
    (T : ℕ) (h h' : Matrix (Fin T) d ℝ),
      fderiv ℝ (χ₀.map : Matrix (Fin T) d ℝ → Matrix (Fin T) d ℝ) h h'
          = χ₀.map h * Z + Matrix.of (fun _ => a) →
        fderiv ℝ (fun q' => b.out T q' h) q (τ (Z, a)) + fderiv ℝ (b.out T q) h h' = 0
  words : ∃ 𝒦 : Set (Matrix (Fin 2) d ℝ), IsCompact 𝒦 ∧ ∀ r : Rest (Fin 2) d, r.Analytic →
    (∀ h ∈ 𝒦, Function.Injective (fderiv ℝ r.B h)) →
      ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∃ (E : Matrix V d ℝ) (q : b.Wt), Module.finrank ℝ ((beforeBlock r b q).wordPairs E)
          ≤ Fintype.card d ^ 2 + Fintype.card d
            + if plain then Module.finrank ℝ (commonKer r.R) else Module.finrank ℝ r.pairs

end LSTM
