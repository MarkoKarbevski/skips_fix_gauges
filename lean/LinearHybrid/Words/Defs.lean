import LinearHybrid.General.Chained
import SkipsLean.OneHot.Defs

/-!
# Networks that read words: the definitions

Paper, Appendix G, One-hot inputs: "Let the vocabulary have `n_vocab` words. A sequence of `T` words
is the input `x ∈ {0,1}^{T × n_vocab}` with a single `1` in every row, at the word of this token. So
`d_in = n_vocab`, the embedding `E` is a table with one row for each word, its *word vector*, and
the rows of `h_0 = x E` are the word vectors of the sequence. The functional dimension *on one-hot
inputs* is the rank of the Jacobian on the batch of all sequences of words."

The vocabulary is a finite type `V`, a sequence of words is a map `c : T → V`, and its input is
`Skips.oneHot c`.

* `funDimWords F θ`: the functional dimension on one-hot inputs of a family `F` of networks.
* `Rest.skip`: the part of a residual network that starts one layer earlier, `h ↦ 𝓑(h + 𝓛(χ(h)))`.
* `Rest.wordPairs`: the directions of the table and of the later weights that are flat on all
  sequences of words.
* `ReadsWords s`: what the theorem on one-hot inputs needs of the first layer `s`: with every
  generic property of its weights there are weights such that, whatever comes after the layer, large
  vocabularies have a table with no more flat directions than real inputs have.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

section FunDim

variable {T V : Type} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] {P Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The outputs of a family of networks on all sequences of words. -/
def onWords (F : P → Matrix T V ℝ → Y) (θ : P) : (T → V) → Y := fun c => F θ (Skips.oneHot c)

/-- **The functional dimension on one-hot inputs:** the rank of the Jacobian of the outputs on all
sequences of words. -/
noncomputable def funDimWords (F : P → Matrix T V ℝ → Y) (θ : P) : ℕ :=
  Module.finrank ℝ (LinearMap.range (fderiv ℝ (onWords F) θ).toLinearMap)

end FunDim

variable {T d : Type} [Fintype T] [Fintype d]

namespace Rest

variable (r : Rest T d)

/-- **The part of a residual network that starts one layer earlier,** before a layer `s` with the
weights `q` that reads the hidden state through `χ` and adds its output to it. The later weights are
now those of the layer and those after it. -/
noncomputable def skip (s : LayerSpec T d) (χ : Normalization) (q : s.Wt) : Rest T d where
  Y := r.Y
  U := s.Wt × r.U
  B h := r.B (h + s.out q (χ.map h))
  R h := ((fderiv ℝ r.B (h + s.out q (χ.map h))).toLinearMap.comp (motion s χ q h)).coprod
    (r.R (h + s.out q (χ.map h)))

/-- **The directions that are flat on all sequences of words,** for a table `E` with the word
vectors as its rows: a motion of the table and a direction of the later weights that together do not
move the output on any sequence `c`. -/
noncomputable def wordPairs {V : Type} (E : Matrix V d ℝ) : Submodule ℝ (Matrix V d ℝ × r.U) where
  carrier := {p | ∀ c : T → V, fderiv ℝ r.B (E.submatrix c id) (p.1.submatrix c id)
    + r.R (E.submatrix c id) p.2 = 0}
  zero_mem' := fun c => by
    show fderiv ℝ r.B _ (0 : Matrix T d ℝ) + r.R _ 0 = 0
    rw [map_zero, map_zero, add_zero]
  add_mem' := fun {p q} hp hq c => by
    show fderiv ℝ r.B _ (p.1.submatrix c id + q.1.submatrix c id) + r.R _ (p.2 + q.2) = 0
    rw [map_add, map_add, add_add_add_comm, hp c, hq c, add_zero]
  smul_mem' := fun a p hp c => by
    show fderiv ℝ r.B _ (a • p.1.submatrix c id) + r.R _ (a • p.2) = 0
    rw [map_smul, map_smul, ← smul_add, hp c, smul_zero]

end Rest

/-- **What the proof for words needs of the weights `q` of the first layer** `s`, which reads the
table through `χ`. There is a row `y` such that the following holds for everything that may come
after the layer, if its derivative is injective at the state whose rows are all `y`: for every large
vocabulary there are a table and weights of the layer at which the flat directions on all sequences
of words have at most the dimension that the pairs of equation (13) have at `q`. -/
def ReadsWordsAt (s : LayerSpec T d) (χ : Normalization) (q : s.Wt) : Prop :=
  ∃ y : d → ℝ, ∀ r : Rest T d, r.Analytic →
    Function.Injective (fderiv ℝ r.B (Matrix.of fun _ => y)) →
      ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∃ (E : Matrix V d ℝ) (q' : s.Wt), Module.finrank ℝ ((r.skip s χ q').wordPairs E)
          ≤ Module.finrank ℝ (r.skip s χ q).pairs

/-- **What the theorem on one-hot inputs needs of the first layer:** every generic property of its
weights holds at some weights with `ReadsWordsAt`. -/
def ReadsWords (s : LayerSpec T d) : Prop :=
  ∀ χ : Normalization, χ.Pos → ∀ Q : s.Wt → Prop, Generically Q → ∃ q, Q q ∧ ReadsWordsAt s χ q

end LinearHybrid
