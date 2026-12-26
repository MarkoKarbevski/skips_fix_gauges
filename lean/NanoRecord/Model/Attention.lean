import NanoRecord.Lemmas.NormalizedScores

/-!
# The attention sublayers of the record model

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix A, "Sizes",
"Fixed maps" and "Attention".

The index types of the model: `P` are the pairs of heads, so there are `H = 2 |P|` heads, the
pairs `(b, j) : Fin 2 × P`, where `(0, j)` is the head `j` and `(1, j)` the head `j + H/2` of the
paper; `pl` are the planes of the rotation, so `d_R = 2 |pl|`.

* `Rot pl = pl × Fin 2`: the `d_R` entries of a narrow query, key or value.
* `Wide pl = Fin 2 × Rot pl`: the `d_h` entries of a wide one; `(0, r)` are the first `d_R`
  entries, which the rotation turns, and `(1, r)` the last `d_R`, the stationary ones.
* `Chan P pl = Head P × Wide pl`: the `d_model = H d_h` channels of the stream. The channel
  `(i, (b, r))` lies in the slice of the head `i`, and in its first (`b = 0`) or second (`b = 1`)
  group: the groups `2i` and `2i + 1` of the paper.

The parameters of one attention layer are `AttnParams`. The sublayer `Attn_ℓ(n; aux, α, a)` is
put together, in the order of the paper, from
* `AttnParams.qhat`, `khat`, `val`: `q̂`, `k̂` and the values `v`;
* `scoreNarrow` (layers 1, 8), `scoreWide` (layers 3, 10, with the key offset), `scorePaired`
  (layers 0, 2, 5): the scale times the product of a query with a key;
* `window`, `windowPaired`, `attnWeight`: the softmax over the attended positions;
* `ybarSingle`, `ybarPaired`: the weighted sums `y` of the values;
* `projClamp`: the step with `α`; the step with `a` is a multiplication;
* `AttnParams.out`: the output `c Σ_i y_{t,i} W_{O,i}`.
-/

namespace NanoRecord

open Matrix Skips

/-- The heads: `(0, j)` is the head `j` and `(1, j)` the head `j + H/2`, for a pair `j : P`. -/
abbrev Head (P : Type*) := Fin 2 × P

/-- The `d_R` entries of a narrow row: two for each plane. -/
abbrev Rot (pl : Type*) := pl × Fin 2

/-- The `d_h` entries of a wide row: `(0, r)` the first `d_R`, `(1, r)` the last `d_R`. -/
abbrev Wide (pl : Type*) := Fin 2 × Rot pl

/-- The channels of the stream: the channel `(i, e)` is the entry `e` of the slice of head `i`. -/
abbrev Chan (P pl : Type*) := Head P × Wide pl

/-- The logistic function. -/
noncomputable def sig (z : ℝ) : ℝ := 1 / (1 + Real.exp (-z))

/-- The token before `t`, and the first token for the first one: `s⁻` of the paper. -/
def predFin {n : ℕ} (t : Fin n) : Fin n :=
  ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩

/-- The parameters of one attention layer with queries and keys of width `q` and values of
width `v`: the matrices of every head and the two gains. -/
structure AttnParams (ch hd q v : Type*) where
  /-- `W_{Q,i}` -/
  WQ : hd → Matrix ch q ℝ
  /-- `W_{K,i}` -/
  WK : hd → Matrix ch q ℝ
  /-- `W_{V,i}` -/
  WV : hd → Matrix ch v ℝ
  /-- `W_{O,i}` -/
  WO : hd → Matrix v ch ℝ
  /-- the gain `s₀` on the input of the queries, keys and values -/
  s0 : ℝ
  /-- the gain `s₁` on the output -/
  s1 : ℝ

namespace AttnParams

variable {ch hd q v : Type*} [Fintype ch] [Fintype q] [Fintype hd] {n : ℕ}

/-- `q̂_{t,i} = N(s₀ n_t W_{Q,i})`. -/
noncomputable def qhat (θ : AttnParams ch hd q v) (ε : ℝ) (nr : Fin n → ch → ℝ) (t : Fin n)
    (i : hd) : q → ℝ :=
  rmsRow ε (θ.s0 • (nr t ᵥ* θ.WQ i))

/-- `k̂_{t,i} = N(s₀ n_t W_{K,i})`. -/
noncomputable def khat (θ : AttnParams ch hd q v) (ε : ℝ) (nr : Fin n → ch → ℝ) (t : Fin n)
    (i : hd) : q → ℝ :=
  rmsRow ε (θ.s0 • (nr t ᵥ* θ.WK i))

omit [Fintype q] [Fintype hd] in
/-- `v_{t,i} = s₀ n_t W_{V,i} + aux_{t,i}`. -/
def val (θ : AttnParams ch hd q v) (nr : Fin n → ch → ℝ) (aux : Fin n → hd → v → ℝ) (t : Fin n)
    (i : hd) : v → ℝ :=
  θ.s0 • (nr t ᵥ* θ.WV i) + aux t i

omit [Fintype ch] [Fintype q] in
/-- The output `c Σ_i y_{t,i} W_{O,i}` of the sublayer. -/
def out [Fintype v] (θ : AttnParams ch hd q v) (c : ℝ) (y : Fin n → hd → v → ℝ) (t : Fin n) :
    ch → ℝ :=
  c • ∑ i, y t i ᵥ* θ.WO i

end AttnParams

section Scores

variable {n : ℕ} {pl : Type*} [Fintype pl] [DecidableEq pl]

/-- Layers 1 and 8: the scale times the product of the query `q̂_t 𝓡^t` with the key `k̂_s 𝓡^s`.
Tokens are counted from `0` here, so `𝓡^t` is the paper's `𝓡^{t+1}`; the score depends on `t` and
`s` only through `t − s` (`scoreNarrow_eq`). -/
noncomputable def scoreNarrow (ϑ : pl → ℝ) (σ : ℝ) (qh kh : Fin n → Rot pl → ℝ) (t s : Fin n) : ℝ :=
  σ * ((qh t ᵥ* rotPlanes ϑ ((t : ℕ) : ℤ)) ⬝ᵥ (kh s ᵥ* rotPlanes ϑ ((s : ℕ) : ℤ)))

/-- Layers 3 and 10: the rotation turns the first `d_R` entries of the query and of the key, and
the stationary entries of the key of `s` are those of `k̂` at the token before `s` (the key
offset). Tokens are counted from `0`, so `𝓡^t` is the paper's `𝓡^{t+1}` (`scoreWide_eq`). -/
noncomputable def scoreWide (ϑ : pl → ℝ) (σ : ℝ) (qh kh : Fin n → Wide pl → ℝ) (t s : Fin n) : ℝ :=
  σ * ((((fun r => qh t (0, r)) ᵥ* rotPlanes ϑ ((t : ℕ) : ℤ)) ⬝ᵥ
        ((fun r => kh s (0, r)) ᵥ* rotPlanes ϑ ((s : ℕ) : ℤ)))
      + (fun r => qh t (1, r)) ⬝ᵥ fun r => kh (predFin s) (1, r))

/-- Layers 0, 2 and 5, one sequence of a pair of heads: the position `x = (t, b)` holds the token
`t` of the head `b` of the pair, and its query and key are turned by the phase `ph x`. -/
noncomputable def scorePaired (ϑ : pl → ℝ) (σ : ℝ) (ph : Fin n × Fin 2 → ℤ)
    (qh kh : Fin n × Fin 2 → Rot pl → ℝ) (x y : Fin n × Fin 2) : ℝ :=
  σ * ((qh x ᵥ* rotPlanes ϑ (ph x)) ⬝ᵥ (kh y ᵥ* rotPlanes ϑ (ph y)))

end Scores

section Weights

variable {n : ℕ}

/-- A token attends to itself and to the `ω` tokens before it. -/
def window (ω : ℕ) (t s : Fin n) : Prop :=
  (s : ℕ) ≤ t ∧ (t : ℕ) - s ≤ ω

instance (ω : ℕ) : DecidableRel (window (n := n) ω) := fun _ _ => by
  unfold window; infer_instance

/-- The place of the position `(t, b)` in the sequence of a pair of heads: `2t + b`, counted
from `0`. -/
def pairPos (x : Fin n × Fin 2) : ℕ := 2 * (x.1 : ℕ) + (x.2 : ℕ)

/-- A position of the sequence of a pair attends to itself and to the `ω` positions before it. -/
def windowPaired (ω : ℕ) (x y : Fin n × Fin 2) : Prop :=
  pairPos y ≤ pairPos x ∧ pairPos x - pairPos y ≤ ω

instance (ω : ℕ) : DecidableRel (windowPaired (n := n) ω) := fun _ _ => by
  unfold windowPaired; infer_instance

/-- The attention weights of one sequence: the softmax of the scores over the attended
positions. -/
noncomputable def attnWeight {ι : Type*} [Fintype ι] (sees : ι → ι → Prop) [DecidableRel sees]
    (sc : ι → ι → ℝ) (t s : ι) : ℝ :=
  if sees t s then
    Real.exp (sc t s) / ∑ s' ∈ Finset.univ.filter (fun s' => sees t s'), Real.exp (sc t s')
  else 0

/-- The weighted sums of the values, one sequence per head (layers 1, 3, 8, 10):
`y_{t,i} = Σ_s π_{t,s,i} v_{s,i}`. -/
noncomputable def ybarSingle {hd v : Type*} (sees : Fin n → Fin n → Prop) [DecidableRel sees]
    (sc : hd → Fin n → Fin n → ℝ) (vals : Fin n → hd → v → ℝ) (t : Fin n) (i : hd) : v → ℝ :=
  ∑ s, attnWeight sees (sc i) t s • vals s i

/-- The weighted sums of the values in the layers with paired heads (0, 2, 5): the position
`(t, b)` of the sequence of the pair `j` holds the value of the head `(b, j)` at the token `t`. -/
noncomputable def ybarPaired {P v : Type*} (sees : Fin n × Fin 2 → Fin n × Fin 2 → Prop)
    [DecidableRel sees] (sc : P → Fin n × Fin 2 → Fin n × Fin 2 → ℝ)
    (vals : Fin n → Head P → v → ℝ) (t : Fin n) (i : Head P) : v → ℝ :=
  ∑ y : Fin n × Fin 2, attnWeight sees (sc i.2) (t, i.1) y • vals y.1 (y.2, i.2)

/-- The step with `α`: `y − tanh(α) (y vᵀ / max(‖v‖², 10⁻⁸)) v`. -/
noncomputable def projClamp {v : Type*} [Fintype v] (α : ℝ) (y vv : v → ℝ) : v → ℝ :=
  y - (Real.tanh α * ((y ⬝ᵥ vv) / max (vv ⬝ᵥ vv) (1e-8 : ℝ))) • vv

end Weights

end NanoRecord
