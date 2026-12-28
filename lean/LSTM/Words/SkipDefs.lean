import LSTM.Words.Defs

/-!
# A skip at the first layer of a network that reads words: the definitions

Paper, Proposition 8 (b): "If the first layer has a skip, there are `d` more in the case (id),
provided that a later layer has no skip or that the readout has a bias." And after it: "In (b) all
word vectors move by the same row `a`, and with them the hidden states `h_ℓ` by `a A_1 ⋯ A_ℓ`, until
the biases of a layer without a skip or the bias of the readout absorb the change."

* `Block.HasShifts`: **a layer lets such a motion through,** up to its skip.
* `Block.ReadsWordsSkip`: what the theorem on words needs of a first layer with a skip, Appendix
  C.3.
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {d : Type} [Fintype d]

/-- **Shifts of the hidden state:** if all tokens of the hidden state before the block move by the
same row `a`, a direction of the weights that is linear in `a` makes all tokens of the hidden state
behind it move by `a A`, to first order. Here `A` is the matrix `A q` for the weights `q`: the skip
of the layer, which is zero if there is none. -/
def Block.HasShifts (b : Block d) (A : b.Wt → Matrix d d ℝ) : Prop :=
  ∀ q : b.Wt, ∃ τ : (d → ℝ) →ₗ[ℝ] b.Wt, ∀ (a : d → ℝ) (T : ℕ) (h : Matrix (Fin T) d ℝ),
    fderiv ℝ (fun q' => b.out T q' h) q (τ a) + fderiv ℝ (b.out T q) h (Matrix.of fun _ => a)
      = Matrix.of fun _ => a ᵥ* A q

open Classical in
/-- **What the theorem on words needs of a first layer with a skip,** Appendix C.3. All values of
`h_1` lie in a compact set `𝒦`. Whatever part `r` of a network comes after the block, if its
derivative is injective on `𝒦`, then for every large vocabulary there are a table and weights of the
block at which the directions that are flat on all sequences of two words have at most the dimension
that the bracket gives: `dim 𝔤` for the change of basis of the word vectors, unless an identity skip
ties it to the later ones; the pairs `(Z', η')` of `r`, or the `η'` with `(0, η')` if the layer is
plain; and `d` for the row `a` by which all word vectors can move, without normalization. -/
def Block.ReadsWordsSkip (b : Block d) (k : Link) (χ₀ : Normalization) : Prop :=
  ∃ 𝒦 : Set (Matrix (Fin 2) d ℝ), IsCompact 𝒦 ∧ ∀ r : Rest (Fin 2) d, r.Analytic →
    (∀ h ∈ 𝒦, Function.Injective (fderiv ℝ r.B h)) →
      ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∃ (E : Matrix V d ℝ) (q : b.Wt), Module.finrank ℝ ((beforeBlock r b q).wordPairs E)
          ≤ (if k.tied then 0 else χ₀.dim (Fintype.card d))
            + (if k.plain then Module.finrank ℝ (commonKer r.R) else Module.finrank ℝ r.pairs)
            + if χ₀ = .none then Fintype.card d else 0

end LSTM
