import LSTM.Main

/-!
# Lemma 7: one layer with independent numbers

Paper, **Lemma 7** (One layer): "Consider a layer of Proposition 3 at the weights chosen in
Appendix B.2, with almost all other weights. Let its numbers be independent, and let `Z`, `a` and a
direction of its weights be such that `y` determines `ẏ`: for almost all `y`, two choices of `h` and
of the numbers with the same `y` have the same `ẏ`. Then `Z ∈ 𝔤`, no peephole weight moves, and
`Ẇ_g = -Z W_g`, `ḃ_g = -a W_g`, `Ṙ_g = 0` for all `g`, except that the bias `b_i` of an sLSTM layer
can move in any way. Moreover there is a matrix `Z'` with `A Z' = Z A + Ȧ` and `P Z' = Ṗ`, so
`ẏ_t = y_t Z' + a A`. In particular `Z' = 0` for a plain layer and `Z' = Z` for an identity skip."

Appendix B.2: "We choose weights with `R_g = 0` and without peephole weights. In an sLSTM layer we
also choose `W_i = 0`, and in a GRU layer `R_u = R_q = 0` and a matrix `R_z` without zero rows." The
numbers of an LSTM layer are `i_t, f_t, o_t, z_t`, those of a GRU layer `u_t, q_t, z_t`, and those
of an sLSTM layer `f_t, o_t, z_t`. Everything is for two tokens.

* `FreeCells`: cells with independent numbers: the outputs `m` as functions of the numbers, equation
  (9), and their motion `ṁ`.
* `freeLstm`, `freeGru`, `freeSlstm`: **the three kinds of cells.**
* `FreeCells.Extends`: at the true numbers they are the outputs of the cells and their motion:
  `freeLstm_extends`, `freeGru_extends`, `freeSlstm_extends`.
* `FreeCells.OneLayer`: the statement of Lemma 7 for given cells, matrices `P` and `A`.
* `lstm_oneLayer`, `gru_oneLayer`, `slstm_oneLayer`: **Lemma 7.**
* `oneLayer_next`: its last sentence.
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent
open scoped Matrix.Norms.Elementwise

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]

/-! ### Cells with independent numbers -/

/-- **Cells with independent numbers,** for two tokens. There is one number for every token, every
gate of `G` and every cell.

* `dom`: the values that the numbers can take;
* `out ς`: the outputs `m_t` of the cells at the numbers `ς`, equation (9);
* `move v ς v' w'`: their motion `ṁ_t` when the inputs `v` move by `v'` and the weights along `w'`;
* `follow Z a`: the direction with `Ẇ_g = -Z W_g` and `ḃ_g = -a W_g`, along which no other weight
  moves;
* `silent`: the directions along which only the biases `b_i` of sLSTM cells move. -/
structure FreeCells (C : Cells d n ρ) (G : Type) where
  dom : Set (Fin 2 × G × n → ℝ)
  out : (Fin 2 × G × n → ℝ) → Matrix (Fin 2) n ℝ
  move : Matrix (Fin 2) d ℝ → (Fin 2 × G × n → ℝ) → Matrix (Fin 2) d ℝ → C.Wt →
    Matrix (Fin 2) n ℝ
  follow : Matrix d d ℝ → (d → ℝ) → C.Wt
  silent : Submodule ℝ C.Wt

/-- **LSTM cells with independent numbers** at the weights `W`, with `R_g = 0` and without peephole
weights: `m_1 = o_1 ⊙ tanh(c_1)` and `m_2 = o_2 ⊙ tanh(c_2)` with `c_1 = i_1 ⊙ z_1` and
`c_2 = f_2 ⊙ c_1 + i_2 ⊙ z_2`. A sigmoid `ς` moves by `ς (1 - ς) ė` and `z` by `(1 - z²) ė`, with
`ė^g_t` from equation (10): `v̇_t W_g + v_t Ẇ_g + ḃ_g + r_{t-1} Ṙ_g`, and with peephole weights
`c_{t-1} ⊙ ṗ_i`, `c_{t-1} ⊙ ṗ_f` and `c_t ⊙ ṗ_o` for `g = i, f, o`. Here `r_1 = m_1 K`. -/
noncomputable def freeLstm (p : Slot (Peep × n → ℝ)) (W : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) : FreeCells (lstm p : Cells d n ρ) Gate where
  dom := Set.univ
  out ς :=
    let c₁ : n → ℝ := fun j => ς (0, .i, j) * ς (0, .z, j)
    let c₂ : n → ℝ := fun j => ς (1, .f, j) * c₁ j + ς (1, .i, j) * ς (1, .z, j)
    Matrix.of ![fun j => ς (0, .o, j) * Real.tanh (c₁ j), fun j => ς (1, .o, j) * Real.tanh (c₂ j)]
  move v ς v' w' :=
    let c₁ : n → ℝ := fun j => ς (0, .i, j) * ς (0, .z, j)
    let c₂ : n → ℝ := fun j => ς (1, .f, j) * c₁ j + ς (1, .i, j) * ς (1, .z, j)
    let m₁ : n → ℝ := fun j => ς (0, .o, j) * Real.tanh (c₁ j)
    let π : Peep × n → ℝ := p.lin w'.2.2.2
    let e₁ : Gate × n → ℝ := v' 0 ᵥ* W + v 0 ᵥ* w'.1 + w'.2.2.1
    let e₂ : Gate × n → ℝ := v' 1 ᵥ* W + v 1 ᵥ* w'.1 + w'.2.2.1 + (m₁ ᵥ* K) ᵥ* w'.2.1
    let o₁ : n → ℝ := fun j =>
      ς (0, .o, j) * (1 - ς (0, .o, j)) * (e₁ (.o, j) + c₁ j * π (.o, j))
    let o₂ : n → ℝ := fun j =>
      ς (1, .o, j) * (1 - ς (1, .o, j)) * (e₂ (.o, j) + c₂ j * π (.o, j))
    let γ₁ : n → ℝ := fun j => ς (0, .i, j) * (1 - ς (0, .i, j)) * e₁ (.i, j) * ς (0, .z, j)
      + ς (0, .i, j) * ((1 - ς (0, .z, j) ^ 2) * e₁ (.z, j))
    let γ₂ : n → ℝ := fun j =>
      ς (1, .f, j) * (1 - ς (1, .f, j)) * (e₂ (.f, j) + c₁ j * π (.f, j)) * c₁ j
        + ς (1, .f, j) * γ₁ j
        + (ς (1, .i, j) * (1 - ς (1, .i, j)) * (e₂ (.i, j) + c₁ j * π (.i, j)) * ς (1, .z, j)
          + ς (1, .i, j) * ((1 - ς (1, .z, j) ^ 2) * e₂ (.z, j)))
    Matrix.of ![
      fun j => o₁ j * Real.tanh (c₁ j) + ς (0, .o, j) * ((1 - Real.tanh (c₁ j) ^ 2) * γ₁ j),
      fun j => o₂ j * Real.tanh (c₂ j) + ς (1, .o, j) * ((1 - Real.tanh (c₂ j) ^ 2) * γ₂ j)]
  follow Z a := (-(Z * W), 0, -(a ᵥ* W), 0)
  silent := ⊥

/-- **GRU cells with independent numbers** at the weights `W` and `R`, where `R_u = R_q = 0`:
`m_1 = u_1 ⊙ z_1` and `m_2 = (1 - u_2) ⊙ m_1 + u_2 ⊙ z_2`. "In a GRU layer the last term of `ė^z_2`
is `(q_2 ⊙ m_1) Ṙ_z + (q̇_2 ⊙ m_1 + q_2 ⊙ ṁ_1) R_z`." -/
noncomputable def freeGru (W : Matrix d (GruGate × n) ℝ) (Rz : Matrix n n ℝ) :
    FreeCells (gru : Cells d n n) GruGate where
  dom := Set.univ
  out ς :=
    let m₁ : n → ℝ := fun j => ς (0, .u, j) * ς (0, .z, j)
    Matrix.of ![m₁, fun j => (1 - ς (1, .u, j)) * m₁ j + ς (1, .u, j) * ς (1, .z, j)]
  move v ς v' w' :=
    let m₁ : n → ℝ := fun j => ς (0, .u, j) * ς (0, .z, j)
    let e₁ : GruGate × n → ℝ := v' 0 ᵥ* W + v 0 ᵥ* w'.1 + w'.2.2
    let μ₁ : n → ℝ := fun j => ς (0, .u, j) * (1 - ς (0, .u, j)) * e₁ (.u, j) * ς (0, .z, j)
      + ς (0, .u, j) * ((1 - ς (0, .z, j) ^ 2) * e₁ (.z, j))
    let e₂ : GruGate × n → ℝ := v' 1 ᵥ* W + v 1 ᵥ* w'.1 + w'.2.2
    let eu : n → ℝ := fun j => e₂ (.u, j) + (m₁ ᵥ* w'.2.1) (.u, j)
    let eq : n → ℝ := fun j => e₂ (.q, j) + (m₁ ᵥ* w'.2.1) (.q, j)
    let ez : n → ℝ := fun j => e₂ (.z, j) + ((fun l => ς (1, .q, l) * m₁ l) ᵥ* w'.2.1) (.z, j)
      + ((fun l => ς (1, .q, l) * (1 - ς (1, .q, l)) * eq l * m₁ l + ς (1, .q, l) * μ₁ l) ᵥ* Rz) j
    Matrix.of ![μ₁, fun j => -(ς (1, .u, j) * (1 - ς (1, .u, j)) * eu j) * m₁ j
      + (1 - ς (1, .u, j)) * μ₁ j + ς (1, .u, j) * (1 - ς (1, .u, j)) * eu j * ς (1, .z, j)
        + ς (1, .u, j) * ((1 - ς (1, .z, j) ^ 2) * ez j)]
  follow Z a := (-(Z * W), 0, -(a ᵥ* W))
  silent := ⊥

/-- The gates of sLSTM cells whose numbers become independent, the forget gate and the output gate,
and the new content. -/
inductive SGate
  | f | o | z
  deriving DecidableEq

instance : Fintype SGate := ⟨{.f, .o, .z}, fun g => by cases g <;> decide⟩

/-- The gate of the cell that belongs to it. -/
def SGate.gate : SGate → Gate
  | .f => .f
  | .o => .o
  | .z => .z

/-- **sLSTM cells with independent numbers** at the weights `W`, with `R_g = 0` and `W_i = 0`. The
input gates have the same value at both tokens, which cancels, so it is `1` here: the content and
the normalizer are `c_1 = z_1`, `ν_1 = 1`, `c_2 = f_2 ⊙ z_1 + z_2` and `ν_2 = f_2 + 1`, and `m_t =
o_t ⊙ (c_t/ν_t)`. "Independent numbers can take all real values, with `f_{2j} > -1` for the cells
`j` of an sLSTM layer." -/
noncomputable def freeSlstm (W : Matrix d (Gate × n) ℝ) (K : Matrix n ρ ℝ) :
    FreeCells (slstm : Cells d n ρ) SGate where
  dom := {ς | ∀ j, -1 < ς (1, .f, j)}
  out ς := Matrix.of ![fun j => ς (0, .o, j) * ς (0, .z, j), fun j =>
    ς (1, .o, j) * ((ς (1, .f, j) * ς (0, .z, j) + ς (1, .z, j)) / (ς (1, .f, j) + 1))]
  move v ς v' w' :=
    let m₁ : n → ℝ := fun j => ς (0, .o, j) * ς (0, .z, j)
    let e₁ : Gate × n → ℝ := v' 0 ᵥ* W + v 0 ᵥ* w'.1 + w'.2.2
    let e₂ : Gate × n → ℝ := v' 1 ᵥ* W + v 1 ᵥ* w'.1 + w'.2.2 + (m₁ ᵥ* K) ᵥ* w'.2.1
    let c₂ : n → ℝ := fun j => ς (1, .f, j) * ς (0, .z, j) + ς (1, .z, j)
    let ν₂ : n → ℝ := fun j => ς (1, .f, j) + 1
    let γ₁ : n → ℝ := fun j => e₁ (.i, j) * ς (0, .z, j) + (1 - ς (0, .z, j) ^ 2) * e₁ (.z, j)
    let γ₂ : n → ℝ := fun j => ς (1, .f, j) * (1 - ς (1, .f, j)) * e₂ (.f, j) * ς (0, .z, j)
      + ς (1, .f, j) * γ₁ j + e₂ (.i, j) * ς (1, .z, j) + (1 - ς (1, .z, j) ^ 2) * e₂ (.z, j)
    let η₂ : n → ℝ := fun j => ς (1, .f, j) * (1 - ς (1, .f, j)) * e₂ (.f, j)
      + ς (1, .f, j) * e₁ (.i, j) + e₂ (.i, j)
    Matrix.of ![
      fun j => ς (0, .o, j) * (1 - ς (0, .o, j)) * e₁ (.o, j) * ς (0, .z, j)
        + ς (0, .o, j) * (γ₁ j - ς (0, .z, j) * e₁ (.i, j)),
      fun j => ς (1, .o, j) * (1 - ς (1, .o, j)) * e₂ (.o, j) * (c₂ j / ν₂ j)
        + ς (1, .o, j) * (γ₂ j / ν₂ j - c₂ j * η₂ j / ν₂ j ^ 2)]
  follow Z a := (-(Z * W), 0, -(a ᵥ* W))
  silent := { carrier := {w | w.1 = 0 ∧ w.2.1 = 0 ∧ ∀ g j, g ≠ .i → w.2.2 (g, j) = 0}
              zero_mem' := ⟨rfl, rfl, fun _ _ _ => rfl⟩
              add_mem' := fun {x y} hx hy => ⟨by
                show x.1 + y.1 = 0
                rw [hx.1, hy.1, add_zero], by
                show x.2.1 + y.2.1 = 0
                rw [hx.2.1, hy.2.1, add_zero], fun g j hg => by
                show x.2.2 (g, j) + y.2.2 (g, j) = 0
                rw [hx.2.2 g j hg, hy.2.2 g j hg, add_zero]⟩
              smul_mem' := fun c x hx => ⟨by
                show c • x.1 = 0
                rw [hx.1, smul_zero], by
                show c • x.2.1 = 0
                rw [hx.2.1, smul_zero], fun g j hg => by
                show c * x.2.2 (g, j) = 0
                rw [hx.2.2 g j hg, mul_zero]⟩ }

/-! ### The statement -/

namespace FreeCells

variable {C : Cells d n ρ} {G : Type} (F : FreeCells C G)

/-- **At the true numbers** `num v` of the inputs `v`, the outputs and their motion are those of the
cells `C` with the weights `w`, which are read back through `K`. -/
structure Extends (w : C.Wt) (K : Matrix n ρ ℝ)
    (num : Matrix (Fin 2) d ℝ → Fin 2 × G × n → ℝ) : Prop where
  mem_dom : ∀ v, num v ∈ F.dom
  out_num : ∀ v, F.out (num v) = C.out 2 w K v
  move_num : ∀ v v' w', F.move v (num v) v' w'
    = fderiv ℝ (fun x : C.Wt × Matrix (Fin 2) d ℝ => C.out 2 x.1 K x.2) (w, v) (w', v')

/-- **The output of the layer,** `y = h A + m P`, at the hidden state `h` and the numbers `ς`. -/
def layerOut (P : Matrix n d ℝ) (A : Matrix d d ℝ)
    (x : Matrix (Fin 2) d ℝ × (Fin 2 × G × n → ℝ)) : Matrix (Fin 2) d ℝ :=
  x.1 * A + F.out x.2 * P

/-- **Its motion,** equation (12), `ẏ = ḣ A + h Ȧ + ṁ P + m Ṗ`, when both rows of the hidden state
move by `ḣ_t = h_t Z + a`, and `v = χ(h)` with them. -/
noncomputable def layerMove (P P' : Matrix n d ℝ) (A A' : Matrix d d ℝ) (χ : Normalization)
    (Z : Matrix d d ℝ) (a : d → ℝ) (w' : C.Wt) (x : Matrix (Fin 2) d ℝ × (Fin 2 × G × n → ℝ)) :
    Matrix (Fin 2) d ℝ :=
  let h' : Matrix (Fin 2) d ℝ := x.1 * Z + Matrix.of fun _ => a
  h' * A + x.1 * A' + F.move (χ.map x.1) x.2 (fderiv ℝ χ.map x.1 h') w' * P + F.out x.2 * P'

/-- **The statement of Lemma 7** for the cells `F`, the projection `P` and the skip `A`, with a
measure `ν` on the hidden states and the numbers. That `y` determines `ẏ` for almost all hidden
states and numbers is written with a function `g`: `ẏ = g(y)`. -/
def OneLayer (P : Matrix n d ℝ) (A : Matrix d d ℝ) (χ : Normalization)
    (ν : Measure (Matrix (Fin 2) d ℝ × (Fin 2 × G × n → ℝ))) : Prop :=
  ∀ (Z : Matrix d d ℝ) (a : d → ℝ) (w' : C.Wt) (P' : Matrix n d ℝ) (A' : Matrix d d ℝ)
    (g : Matrix (Fin 2) d ℝ → Matrix (Fin 2) d ℝ), (χ ≠ .none → a = 0) →
    (∀ᵐ x ∂ν, x.2 ∈ F.dom → F.layerMove P P' A A' χ Z a w' x = g (F.layerOut P A x)) →
      Z ∈ χ.lie d ∧ w' - F.follow Z a ∈ F.silent
        ∧ ∃ Z' : Matrix d d ℝ, A * Z' = Z * A + A' ∧ P * Z' = P'
          ∧ ∀ x, x.2 ∈ F.dom → F.layerMove P P' A A' χ Z a w' x
            = F.layerOut P A x * Z' + Matrix.of fun _ => a ᵥ* A

end FreeCells

/-! ### Derivatives along a line -/

omit [Fintype d] [Fintype n] [Fintype ρ] in
/-- A real number that moves along a line. -/
private theorem hasDerivAt_real_line (x x' : ℝ) : HasDerivAt (fun s : ℝ => x + s * x') x' 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x').const_add x

/-- The derivative of the outputs of cells along a direction of the weights and the inputs, from the
derivatives of the entries along a line. -/
private theorem fderiv_out_eq {C : Cells d n ρ}
    (hC : AnalyticOnNhd ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin 2) d ℝ =>
      C.out 2 p.1 p.2.1 p.2.2) Set.univ) (w w' : C.Wt) (K : Matrix n ρ ℝ)
    (v v' : Matrix (Fin 2) d ℝ) {M : Matrix (Fin 2) n ℝ}
    (h : ∀ t j, HasDerivAt (fun s : ℝ => C.out 2 (w + s • w') K (v + s • v') t j) (M t j) 0) :
    fderiv ℝ (fun x : C.Wt × Matrix (Fin 2) d ℝ => C.out 2 x.1 K x.2) (w, v) (w', v') = M := by
  have h1 : HasDerivAt (fun s : ℝ => (w, v) + s • (w', v')) (w', v') 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (w', v')).const_add (w, v)
    rw [one_smul] at h0
    exact h0
  have h2 : DifferentiableAt ℝ (fun x : C.Wt × Matrix (Fin 2) d ℝ => C.out 2 x.1 K x.2) (w, v) :=
    ((hC (w, K, v) (Set.mem_univ _)).comp_of_eq
      (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl).differentiableAt
  have h3 := h2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have h4 : HasDerivAt (fun s : ℝ => C.out 2 (w + s • w') K (v + s • v')) M 0 :=
    hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun j => h t j
  exact h3.unique h4

omit [Fintype n] in
/-- The derivative of the arguments of the gates, when the weights and the input move along a line
from recurrent weights `0`, and the row `r` that is read back moves along a curve. -/
private theorem hasDerivAt_arg_line {J : Type} (W W' : Matrix d J ℝ) (R' : Matrix ρ J ℝ)
    (b b' : J → ℝ) (v v' : d → ℝ) {r : ℝ → ρ → ℝ} {r' r₀ : ρ → ℝ}
    (hr : ∀ l, HasDerivAt (fun s => r s l) (r' l) 0) (h0 : r 0 = r₀) (i : J) :
    HasDerivAt (fun s : ℝ => arg (W + s • W') (0 + s • R') (b + s • b') (v + s • v') (r s) i)
      ((v' ᵥ* W + v ᵥ* W' + b' + r₀ ᵥ* R') i) 0 := by
  have e1 := hasDerivAt_vecMul_lstm (j := i) (s := 0) (r := fun s => v + s • v') (r' := v')
    (R := fun s => W + s • W') (R' := W')
    (fun l => hasDerivAt_real_line _ _) (fun l => hasDerivAt_real_line _ _)
  have e2 := hasDerivAt_vecMul_lstm (j := i) (s := 0) (r := r) (r' := r')
    (R := fun s => 0 + s • R') (R' := R') hr (fun l => hasDerivAt_real_line _ _)
  refine ((e1.add e2).add (hasDerivAt_real_line (b i) (b' i))).congr_deriv ?_
  simp only [zero_smul, add_zero, Pi.add_apply, h0, vecMul_zero, Pi.zero_apply]
  ring

omit [Fintype ρ] [Fintype n] in
/-- At the start of the line the arguments are `v W + b`. -/
private theorem arg_line_zero {J : Type} [Fintype ρ] (W W' : Matrix d J ℝ) (R' : Matrix ρ J ℝ)
    (b b' : J → ℝ) (v v' : d → ℝ) (r : ρ → ℝ) :
    arg (W + (0 : ℝ) • W') (0 + (0 : ℝ) • R') (b + (0 : ℝ) • b') (v + (0 : ℝ) • v') r
      = v ᵥ* W + b := by
  simp only [zero_smul, add_zero, arg, vecMul_zero]

omit [Fintype n] in
/-- One token of LSTM cells without peephole weights, whose arguments, peephole weights and content
move along curves. -/
private theorem hasDerivAt_lstmStep_free {e : ℝ → Gate × n → ℝ} {e₀ e' : Gate × n → ℝ}
    {π : ℝ → Peep × n → ℝ} {π' : Peep × n → ℝ} {c : ℝ → n → ℝ} {c₀ c' : n → ℝ}
    (he : ∀ i, HasDerivAt (fun x => e x i) (e' i) 0) (he₀ : e 0 = e₀)
    (hπ : ∀ i, HasDerivAt (fun x => π x i) (π' i) 0) (hπ₀ : π 0 = 0)
    (hc : ∀ j, HasDerivAt (fun x => c x j) (c' j) 0) (hc₀ : c 0 = c₀) (j : n) {A B D z x γ : ℝ}
    (hA : A = Real.sigmoid (e₀ (.f, j))) (hB : B = Real.sigmoid (e₀ (.i, j)))
    (hD : D = Real.sigmoid (e₀ (.o, j))) (hz : z = Real.tanh (e₀ (.z, j)))
    (hx : x = A * c₀ j + B * z)
    (hγ : γ = A * (1 - A) * (e' (.f, j) + c₀ j * π' (.f, j)) * c₀ j + A * c' j
      + (B * (1 - B) * (e' (.i, j) + c₀ j * π' (.i, j)) * z + B * ((1 - z ^ 2) * e' (.z, j)))) :
    HasDerivAt (fun x => (lstmStep (e x) (π x) (c x)).1 j) γ 0 ∧
      HasDerivAt (fun x => (lstmStep (e x) (π x) (c x)).2 j)
        (D * (1 - D) * (e' (.o, j) + x * π' (.o, j)) * Real.tanh x
          + D * ((1 - Real.tanh x ^ 2) * γ)) 0 := by
  obtain ⟨h1, h2⟩ := hasDerivAt_lstmStep j he hπ hc rfl rfl rfl rfl
  have hx' : (lstmStep (e 0) (π 0) (c 0)).1 j = x := by
    rw [he₀, hπ₀, hc₀, hx, hA, hB, hz]
    simp [lstmStep]
  rw [hx'] at h2
  rw [he₀, hπ₀, hc₀] at h1 h2
  simp only [Pi.zero_apply, mul_zero, add_zero, zero_add, ← hA, ← hB, ← hz, ← hD, ← hγ] at h1 h2
  exact ⟨h1, h2⟩

omit [Fintype n] in
/-- One token of sLSTM cells, whose arguments, contents and normalizers move along curves. -/
private theorem hasDerivAt_slstmStep_free {e : ℝ → Gate × n → ℝ} {e₀ e' : Gate × n → ℝ}
    {c ν : ℝ → n → ℝ} {c₀ ν₀ c' ν' : n → ℝ}
    (he : ∀ i, HasDerivAt (fun x => e x i) (e' i) 0) (he₀ : e 0 = e₀)
    (hc : ∀ j, HasDerivAt (fun x => c x j) (c' j) 0) (hc₀ : c 0 = c₀)
    (hν : ∀ j, HasDerivAt (fun x => ν x j) (ν' j) 0) (hν₀ : ν 0 = ν₀) (j : n)
    {A B D z x y γ η : ℝ}
    (hA : A = Real.sigmoid (e₀ (.f, j))) (hB : B = Real.exp (e₀ (.i, j)))
    (hD : D = Real.sigmoid (e₀ (.o, j))) (hz : z = Real.tanh (e₀ (.z, j)))
    (hx : x = A * c₀ j + B * z) (hy : y = A * ν₀ j + B) (hy0 : y ≠ 0)
    (hγ : γ = A * (1 - A) * e' (.f, j) * c₀ j + A * c' j
      + (B * e' (.i, j) * z + B * ((1 - z ^ 2) * e' (.z, j))))
    (hη : η = A * (1 - A) * e' (.f, j) * ν₀ j + A * ν' j + B * e' (.i, j)) :
    HasDerivAt (fun s => (slstmStep (e s) (c s) (ν s)).1 j) γ 0 ∧
      HasDerivAt (fun s => (slstmStep (e s) (c s) (ν s)).2.1 j) η 0 ∧
      HasDerivAt (fun s => (slstmStep (e s) (c s) (ν s)).2.2 j)
        (D * (1 - D) * e' (.o, j) * (x / y) + D * ((γ * y - x * η) / y ^ 2)) 0 := by
  subst he₀ hc₀ hν₀
  have hx' : (slstmStep (e 0) (c 0) (ν 0)).1 j = x := by
    rw [hx, hA, hB, hz]
    rfl
  have hy' : (slstmStep (e 0) (c 0) (ν 0)).2.1 j = y := by
    rw [hy, hA, hB]
    rfl
  have h1 : HasDerivAt (fun s => (slstmStep (e s) (c s) (ν s)).1 j) γ 0 := by
    rw [hγ, hA, hB, hz]
    exact (((Real.hasDerivAt_sigmoid _).comp 0 (he _)).mul (hc j)).add
      ((he _).exp.mul ((hasDerivAt_tanh_lstm _).comp 0 (he _)))
  have h2 : HasDerivAt (fun s => (slstmStep (e s) (c s) (ν s)).2.1 j) η 0 := by
    rw [hη, hA, hB]
    exact (((Real.hasDerivAt_sigmoid _).comp 0 (he _)).mul (hν j)).add (he _).exp
  refine ⟨h1, h2, ?_⟩
  have h3 := ((Real.hasDerivAt_sigmoid _).comp 0 (he (.o, j))).mul (h1.div h2 (hy' ▸ hy0))
  rw [hx', hy'] at h3
  rw [hD]
  refine h3.congr_deriv ?_
  show _ * ((slstmStep (e 0) (c 0) (ν 0)).1 j / (slstmStep (e 0) (c 0) (ν 0)).2.1 j) + _ = _
  rw [hx', hy']
  rfl

omit [Fintype n] in
/-- One token of a GRU cell, whose arguments and output before the token move along curves. -/
private theorem hasDerivAt_gruCell_free {e f m : ℝ → ℝ} {a b m' u z m₀ : ℝ}
    (he : HasDerivAt e a 0) (hf : HasDerivAt f b 0) (hm : HasDerivAt m m' 0)
    (hu : u = Real.sigmoid (e 0)) (hz : z = Real.tanh (f 0)) (hm₀ : m₀ = m 0) :
    HasDerivAt (fun x => (1 - Real.sigmoid (e x)) * m x + Real.sigmoid (e x) * Real.tanh (f x))
      (-(u * (1 - u) * a) * m₀ + (1 - u) * m' + (u * (1 - u) * a * z
        + u * ((1 - z ^ 2) * b))) 0 := by
  subst hu hz hm₀
  have h1 := (Real.hasDerivAt_sigmoid _).comp 0 he
  have h2 := (hasDerivAt_tanh_lstm _).comp 0 hf
  exact ((h1.const_sub 1).mul hm).add (h1.mul h2)

omit [Fintype n] [Fintype ρ] in
/-- The derivative of the arguments of the gates, when all weights and the input move along a line
and the row `r` that is read back moves along a curve. -/
private theorem hasDerivAt_arg_gen [Fintype n] {J : Type} (W W' : Matrix d J ℝ)
    (R R' : Matrix n J ℝ) (b b' : J → ℝ) (v v' : d → ℝ) {r : ℝ → n → ℝ} {r' r₀ : n → ℝ}
    (hr : ∀ l, HasDerivAt (fun s => r s l) (r' l) 0) (h0 : r 0 = r₀) (i : J) :
    HasDerivAt (fun s : ℝ => arg (W + s • W') (R + s • R') (b + s • b') (v + s • v') (r s) i)
      ((v' ᵥ* W + v ᵥ* W' + b') i + (r₀ ᵥ* R') i + (r' ᵥ* R) i) 0 := by
  have e1 := hasDerivAt_vecMul_lstm (j := i) (s := 0) (r := fun s => v + s • v') (r' := v')
    (R := fun s => W + s • W') (R' := W')
    (fun l => hasDerivAt_real_line _ _) (fun l => hasDerivAt_real_line _ _)
  have e2 := hasDerivAt_vecMul_lstm (j := i) (s := 0) (r := r) (r' := r')
    (R := fun s => R + s • R') (R' := R') hr (fun l => hasDerivAt_real_line _ _)
  refine ((e1.add e2).add (hasDerivAt_real_line (b i) (b' i))).congr_deriv ?_
  simp only [zero_smul, add_zero, Pi.add_apply, h0]
  ring

/-! ### The true numbers -/

/-- **LSTM cells:** at the weights `W` and `b`, with `R_g = 0` and without peephole weights, the
true numbers are `σ(v_t W_g + b_g)` for the gates and `tanh(v_t W_z + b_z)`. -/
theorem freeLstm_extends {p : Slot (Peep × n → ℝ)} (hp : p.base = 0) (W : Matrix d (Gate × n) ℝ)
    (b : Gate × n → ℝ) (K : Matrix n ρ ℝ) :
    (freeLstm p W K).Extends (W, 0, b, 0) K fun v x => match x.2.1 with
      | .z => Real.tanh ((v x.1 ᵥ* W + b) x.2)
      | _ => Real.sigmoid ((v x.1 ᵥ* W + b) x.2) := by
  have hp0 : p.val 0 = 0 := by rw [Slot.val, hp, map_zero, add_zero]
  refine ⟨fun _ => Set.mem_univ _, fun v => ?_, fun v v' w' => ?_⟩
  · refine Matrix.ext fun t j => ?_
    have h0 : ∀ r : ρ → ℝ, ∀ t, arg W 0 b (v t) r = v t ᵥ* W + b := fun r t => by
      rw [arg, vecMul_zero, add_zero]
    have e1 : (lstm p : Cells d n ρ).out 2 (W, 0, b, 0) K v 0 j
        = (lstmStep (arg W 0 b (v 0) ((0 : n → ℝ) ᵥ* K)) (p.val 0) 0).2 j := rfl
    have e2 : (lstm p : Cells d n ρ).out 2 (W, 0, b, 0) K v 1 j
        = (lstmStep (arg W 0 b (v 1)
          ((lstmStep (arg W 0 b (v 0) ((0 : n → ℝ) ᵥ* K)) (p.val 0) 0).2 ᵥ* K)) (p.val 0)
          (lstmStep (arg W 0 b (v 0) ((0 : n → ℝ) ᵥ* K)) (p.val 0) 0).1).2 j := rfl
    fin_cases t
    · refine Eq.trans ?_ e1.symm
      rw [h0, hp0]
      simp [freeLstm, lstmStep]
    · refine Eq.trans ?_ e2.symm
      rw [h0, h0, hp0]
      simp [freeLstm, lstmStep]
  · symm
    -- the peephole weights
    have hπ : ∀ i, HasDerivAt (fun s : ℝ => p.val (0 + s • w'.2.2.2) i) (p.lin w'.2.2.2 i) 0 := by
      intro i
      have h1 : ∀ s : ℝ, p.val (0 + s • w'.2.2.2) i = 0 + s * p.lin w'.2.2.2 i := by
        intro s
        rw [Slot.val_add_smul, hp0]
        rfl
      simp only [h1]
      exact hasDerivAt_real_line _ _
    have hπ0 : p.val (0 + (0 : ℝ) • w'.2.2.2) = 0 := by rw [zero_smul, add_zero, hp0]
    refine fderiv_out_eq ((lstm_symmetric p).analytic 2) _ _ K v v' fun t j => ?_
    -- the first token
    have h1 := fun j => hasDerivAt_lstmStep_free (c := fun _ => (0 : n → ℝ)) (c' := 0) (c₀ := 0)
      (hasDerivAt_arg_line W w'.1 w'.2.1 b w'.2.2.1 (v 0) (v' 0)
        (r := fun _ => (0 : n → ℝ) ᵥ* K) (r' := 0) (fun _ => hasDerivAt_const _ _) rfl)
      (arg_line_zero _ _ _ _ _ _ _ _) hπ hπ0 (fun _ => hasDerivAt_const _ _) rfl j
      rfl rfl rfl rfl rfl rfl
    -- the second token
    have h2 := fun j => hasDerivAt_lstmStep_free
      (hasDerivAt_arg_line W w'.1 w'.2.1 b w'.2.2.1 (v 1) (v' 1)
        (fun l => hasDerivAt_vecMul_lstm (j := l) (s := 0) (R := fun _ => K)
          (R' := 0) (fun l => (h1 l).2) fun _ => hasDerivAt_const _ _) rfl)
      (arg_line_zero _ _ _ _ _ _ _ _) hπ hπ0 (fun j => (h1 j).1) rfl j
      rfl rfl rfl rfl rfl rfl
    fin_cases t
    · refine (h1 j).2.congr_deriv ?_
      simp [freeLstm]
    · refine (h2 j).2.congr_deriv ?_
      simp only [arg_line_zero, hπ0]
      simp [freeLstm, lstmStep]

/-- The matrix `R` of GRU cells with `R_u = R_q = 0`. -/
def gruRead (Rz : Matrix n n ℝ) : Matrix n (GruGate × n) ℝ :=
  Matrix.of fun l x => match x.1 with
    | .z => Rz l x.2
    | _ => 0

omit [Fintype d] in
/-- The gates `u` and `q` do not read the old outputs. -/
private theorem vecMul_gruRead (Rz : Matrix n n ℝ) (r : n → ℝ) (j : n) :
    (r ᵥ* gruRead Rz) (.u, j) = 0 ∧ (r ᵥ* gruRead Rz) (.q, j) = 0
      ∧ (r ᵥ* gruRead Rz) (.z, j) = (r ᵥ* Rz) j := by
  refine ⟨?_, ?_, rfl⟩ <;>
  · simp only [vecMul, dotProduct, gruRead, Matrix.of_apply, mul_zero, Finset.sum_const_zero]

/-- **GRU cells:** at the weights `W`, `R_z` and `b`, with `R_u = R_q = 0`, the true numbers are
`σ(v_t W_g + b_g)` for the gates, and `tanh(v_t W_z + (q_t ⊙ m_{t-1}) R_z + b_z)` with `m_0 = 0`. -/
theorem freeGru_extends (W : Matrix d (GruGate × n) ℝ) (Rz : Matrix n n ℝ)
    (b : GruGate × n → ℝ) (K : Matrix n n ℝ) :
    (freeGru W Rz).Extends (W, gruRead Rz, b) K fun v x =>
      let e : Fin 2 → GruGate × n → ℝ := fun t => v t ᵥ* W + b
      let m₁ : n → ℝ := fun j => Real.sigmoid (e 0 (.u, j)) * Real.tanh (e 0 (.z, j))
      match x.2.1 with
      | .z => Real.tanh (e x.1 x.2 + if x.1 = 0 then 0 else
          ((fun l => Real.sigmoid (e 1 (.q, l)) * m₁ l) ᵥ* Rz) x.2.2)
      | _ => Real.sigmoid (e x.1 x.2) := by
  -- the arguments of the gates at the start
  have hu : ∀ (v r : _ → ℝ) j, arg W (gruRead Rz) b v r (.u, j) = (v ᵥ* W + b) (.u, j) :=
    fun v r j => by
      simp only [arg, Pi.add_apply, (vecMul_gruRead Rz r j).1, add_zero]
  have hq : ∀ (v r : _ → ℝ) j, arg W (gruRead Rz) b v r (.q, j) = (v ᵥ* W + b) (.q, j) :=
    fun v r j => by
      simp only [arg, Pi.add_apply, (vecMul_gruRead Rz r j).2.1, add_zero]
  have hz : ∀ (v r : _ → ℝ) j, arg W (gruRead Rz) b v r (.z, j)
      = (v ᵥ* W + b) (.z, j) + (r ᵥ* Rz) j := fun v r j => by
    simp only [arg, Pi.add_apply, (vecMul_gruRead Rz r j).2.2]
    ring
  -- one token
  have hs : ∀ (v : d → ℝ) (m : n → ℝ), gruStep W (gruRead Rz) b v m = fun j =>
      (1 - Real.sigmoid ((v ᵥ* W + b) (.u, j))) * m j + Real.sigmoid ((v ᵥ* W + b) (.u, j))
        * Real.tanh ((v ᵥ* W + b) (.z, j)
          + ((fun l => Real.sigmoid ((v ᵥ* W + b) (.q, l)) * m l) ᵥ* Rz) j) := fun v m => by
    funext j
    simp only [gruStep, hu, hq, hz]
  have hs0 : ∀ v : d → ℝ, gruStep W (gruRead Rz) b v 0 = fun j =>
      Real.sigmoid ((v ᵥ* W + b) (.u, j)) * Real.tanh ((v ᵥ* W + b) (.z, j)) := fun v => by
    have h0 : (fun _ => 0 : n → ℝ) = 0 := rfl
    rw [hs]
    funext j
    simp only [Pi.zero_apply, mul_zero, h0, zero_vecMul, zero_add, add_zero]
  refine ⟨fun _ => Set.mem_univ _, fun v => ?_, fun v v' w' => ?_⟩
  · refine Matrix.ext fun t j => ?_
    have e1 : (gru : Cells d n n).out 2 (W, gruRead Rz, b) K v 0 j
        = gruStep W (gruRead Rz) b (v 0) 0 j := rfl
    have e2 : (gru : Cells d n n).out 2 (W, gruRead Rz, b) K v 1 j
        = gruStep W (gruRead Rz) b (v 1) (gruStep W (gruRead Rz) b (v 0) 0) j := rfl
    fin_cases t
    · refine Eq.trans ?_ e1.symm
      rw [hs0]
      simp [freeGru]
    · refine Eq.trans ?_ e2.symm
      rw [hs0, hs]
      simp [freeGru]
  · symm
    refine fderiv_out_eq (gru_symmetric.analytic 2) _ _ K v v' fun t j => ?_
    -- one token, if the outputs before it move along a curve
    have hstep : ∀ (t : Fin 2) (m : ℝ → n → ℝ) (m' m₀ : n → ℝ),
        (∀ l, HasDerivAt (fun s => m s l) (m' l) 0) → m 0 = m₀ → ∀ j,
        HasDerivAt (fun s : ℝ => gruStep (W + s • w'.1) (gruRead Rz + s • w'.2.1) (b + s • w'.2.2)
          (v t + s • v' t) (m s) j) _ 0 := fun t m m' m₀ hm hm₀ j =>
      hasDerivAt_gruCell_free (a := (v' t ᵥ* W + v t ᵥ* w'.1 + w'.2.2) (.u, j)
          + (m₀ ᵥ* w'.2.1) (.u, j)) (m₀ := m₀ j)
        (u := Real.sigmoid ((v t ᵥ* W + b) (.u, j)))
        (z := Real.tanh ((v t ᵥ* W + b) (.z, j)
          + ((fun l => Real.sigmoid ((v t ᵥ* W + b) (.q, l)) * m₀ l) ᵥ* Rz) j))
        (b := (v' t ᵥ* W + v t ᵥ* w'.1 + w'.2.2) (.z, j)
          + ((fun l => Real.sigmoid ((v t ᵥ* W + b) (.q, l)) * m₀ l) ᵥ* w'.2.1) (.z, j)
          + ((fun l => Real.sigmoid ((v t ᵥ* W + b) (.q, l))
            * (1 - Real.sigmoid ((v t ᵥ* W + b) (.q, l)))
              * ((v' t ᵥ* W + v t ᵥ* w'.1 + w'.2.2) (.q, l) + (m₀ ᵥ* w'.2.1) (.q, l)) * m₀ l
            + Real.sigmoid ((v t ᵥ* W + b) (.q, l)) * m' l) ᵥ* Rz) j)
        ((hasDerivAt_arg_gen W w'.1 (gruRead Rz) w'.2.1 b w'.2.2 (v t) (v' t) hm hm₀
          (.u, j)).congr_deriv (by rw [(vecMul_gruRead Rz m' j).1, add_zero]))
        ((hasDerivAt_arg_gen W w'.1 (gruRead Rz) w'.2.1 b w'.2.2 (v t) (v' t)
          (r₀ := fun l => Real.sigmoid ((v t ᵥ* W + b) (.q, l)) * m₀ l)
          (r' := fun l => Real.sigmoid ((v t ᵥ* W + b) (.q, l))
            * (1 - Real.sigmoid ((v t ᵥ* W + b) (.q, l)))
              * ((v' t ᵥ* W + v t ᵥ* w'.1 + w'.2.2) (.q, l) + (m₀ ᵥ* w'.2.1) (.q, l)) * m₀ l
            + Real.sigmoid ((v t ᵥ* W + b) (.q, l)) * m' l)
          (fun l => by
            have h1 := ((Real.hasDerivAt_sigmoid _).comp 0 (hasDerivAt_arg_gen W w'.1 (gruRead Rz)
              w'.2.1 b w'.2.2 (v t) (v' t) hm hm₀ (.q, l))).mul (hm l)
            refine h1.congr_deriv ?_
            simp only [Function.comp_apply, zero_smul, add_zero, hq, hm₀,
              (vecMul_gruRead Rz m' l).2.1])
          (by
            funext l
            simp only [zero_smul, add_zero, hq, hm₀]) (.z, j)).congr_deriv (by
              rw [(vecMul_gruRead Rz _ j).2.2]))
        (hm j) (by simp only [zero_smul, add_zero, hu])
        (by simp only [zero_smul, add_zero, hz, hq, hm₀]) (by rw [hm₀])
    have h1 := hstep 0 (fun _ => 0) 0 0 (fun _ => hasDerivAt_const _ _) rfl
    have h2 := hstep 1 _ _ (fun j => Real.sigmoid ((v 0 ᵥ* W + b) (.u, j))
      * Real.tanh ((v 0 ᵥ* W + b) (.z, j))) h1 (by
        simp only [zero_smul, add_zero]
        exact hs0 (v 0)) j
    have h0 : (fun _ => 0 : n → ℝ) = 0 := rfl
    fin_cases t
    · refine (h1 j).congr_deriv ?_
      simp only [freeGru, Pi.zero_apply, mul_zero, h0, zero_vecMul, add_zero, zero_add,
        Matrix.of_apply, Fin.zero_eta, Matrix.cons_val_zero, ite_true]
    · refine h2.congr_deriv ?_
      simp only [freeGru, Pi.zero_apply, mul_zero, h0, zero_vecMul, add_zero, zero_add,
        Matrix.of_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
        ite_true, ite_false]
      ring

/-- **sLSTM cells:** at the weights `W` and `b`, with `R_g = 0` and `W_i = 0`, the true numbers are
`σ(v_t W_g + b_g)` for the gates `f` and `o`, and `tanh(v_t W_z + b_z)`. The biases `b_i` have no
effect. -/
theorem freeSlstm_extends {W : Matrix d (Gate × n) ℝ} (hWi : ∀ l j, W l (.i, j) = 0)
    (b : Gate × n → ℝ) (K : Matrix n ρ ℝ) :
    (freeSlstm W K).Extends (W, 0, b) K fun v x => match x.2.1 with
      | .z => Real.tanh ((v x.1 ᵥ* W + b) (x.2.1.gate, x.2.2))
      | _ => Real.sigmoid ((v x.1 ᵥ* W + b) (x.2.1.gate, x.2.2)) := by
  -- the argument of the input gate is its bias
  have hi : ∀ (v : d → ℝ) j, (v ᵥ* W + b) (.i, j) = b (.i, j) := fun v j => by
    simp only [Pi.add_apply, vecMul, dotProduct, hWi, mul_zero, Finset.sum_const_zero, zero_add]
  have hi' : ∀ (v : d → ℝ) j, (v ᵥ* W) (.i, j) = 0 := fun v j => by
    simp only [vecMul, dotProduct, hWi, mul_zero, Finset.sum_const_zero]
  have hf : ∀ x : ℝ, 0 < Real.sigmoid x + 1 := fun x => by
    linarith [Real.sigmoid_nonneg x]
  refine ⟨fun v j => ?_, fun v => ?_, fun v v' w' => ?_⟩
  · show -1 < Real.sigmoid _
    exact neg_one_lt_zero.trans_le (Real.sigmoid_nonneg _)
  · refine Matrix.ext fun t j => ?_
    have h0 : ∀ r : ρ → ℝ, ∀ t, arg W 0 b (v t) r = v t ᵥ* W + b := fun r t => by
      rw [arg, vecMul_zero, add_zero]
    have e1 : (slstm : Cells d n ρ).out 2 (W, 0, b) K v 0 j
        = (slstmStep (arg W 0 b (v 0) ((0 : n → ℝ) ᵥ* K)) 0 0).2.2 j := rfl
    have e2 : (slstm : Cells d n ρ).out 2 (W, 0, b) K v 1 j
        = (slstmStep (arg W 0 b (v 1)
          ((slstmStep (arg W 0 b (v 0) ((0 : n → ℝ) ᵥ* K)) 0 0).2.2 ᵥ* K))
          (slstmStep (arg W 0 b (v 0) ((0 : n → ℝ) ᵥ* K)) 0 0).1
          (slstmStep (arg W 0 b (v 0) ((0 : n → ℝ) ᵥ* K)) 0 0).2.1).2.2 j := rfl
    have hx := (Real.exp_pos (b (.i, j))).ne'
    fin_cases t
    · refine Eq.trans ?_ e1.symm
      rw [h0]
      simp only [freeSlstm, slstmStep, hi, Pi.zero_apply, mul_zero, zero_add, Matrix.of_apply,
        Fin.zero_eta, Matrix.cons_val_zero, SGate.gate]
      field_simp
    · refine Eq.trans ?_ e2.symm
      rw [h0, h0]
      have h1 := (hf ((v 1 ᵥ* W + b) (.f, j))).ne'
      simp only [freeSlstm, slstmStep, hi, Pi.zero_apply, mul_zero, zero_add, Matrix.of_apply,
        Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, SGate.gate]
      field_simp
  · symm
    refine fderiv_out_eq (slstm_symmetric.analytic 2) _ _ K v v' fun t j => ?_
    -- the first token
    have h1 := fun j => hasDerivAt_slstmStep_free (c := fun _ => (0 : n → ℝ)) (c' := 0) (c₀ := 0)
      (ν := fun _ => (0 : n → ℝ)) (ν' := 0) (ν₀ := 0)
      (hasDerivAt_arg_line W w'.1 w'.2.1 b w'.2.2 (v 0) (v' 0)
        (r := fun _ => (0 : n → ℝ) ᵥ* K) (r' := 0) (fun _ => hasDerivAt_const _ _) rfl)
      (arg_line_zero _ _ _ _ _ _ _ _) (fun _ => hasDerivAt_const _ _) rfl
      (fun _ => hasDerivAt_const _ _) rfl j rfl rfl rfl rfl rfl rfl
      (by
        rw [Pi.zero_apply, mul_zero, zero_add]
        exact (Real.exp_pos _).ne') rfl rfl
    have h0 : (slstmStep (v 0 ᵥ* W + b) (0 : n → ℝ) 0).2.2
        = fun j => Real.sigmoid ((v 0 ᵥ* W + b) (.o, j)) * Real.tanh ((v 0 ᵥ* W + b) (.z, j)) := by
      funext j
      have hx := (Real.exp_pos (b (.i, j))).ne'
      simp only [slstmStep, hi, Pi.zero_apply, mul_zero, zero_add]
      field_simp
    -- the second token
    have h2 := fun j => hasDerivAt_slstmStep_free
      (hasDerivAt_arg_line W w'.1 w'.2.1 b w'.2.2 (v 1) (v' 1)
        (r₀ := (fun j => Real.sigmoid ((v 0 ᵥ* W + b) (.o, j))
          * Real.tanh ((v 0 ᵥ* W + b) (.z, j))) ᵥ* K)
        (fun l => hasDerivAt_vecMul_lstm (j := l) (s := 0) (R := fun _ => K)
          (R' := 0) (fun l => (h1 l).2.2) fun _ => hasDerivAt_const _ _)
        (by rw [← h0]; simp only [arg_line_zero]))
      (arg_line_zero _ _ _ _ _ _ _ _) (fun j => (h1 j).1) rfl (fun j => (h1 j).2.1) rfl j
      rfl rfl rfl rfl rfl rfl
      (by
        simp only [slstmStep, Pi.zero_apply, mul_zero, zero_add]
        exact (add_pos_of_nonneg_of_pos (mul_nonneg (Real.sigmoid_nonneg _) (Real.exp_pos _).le)
          (Real.exp_pos _)).ne') rfl rfl
    have hx := (Real.exp_pos (b (.i, j))).ne'
    fin_cases t
    · refine (h1 j).2.2.congr_deriv ?_
      simp only [hi, freeSlstm, Pi.zero_apply, mul_zero, zero_add, add_zero, zero_vecMul,
        Matrix.of_apply, Fin.zero_eta, Matrix.cons_val_zero, SGate.gate]
      field_simp
    · refine (h2 j).2.2.congr_deriv ?_
      have h3 := (hf ((v 1 ᵥ* W + b) (.f, j))).ne'
      simp only [arg_line_zero]
      simp only [hi, slstmStep, freeSlstm, Pi.zero_apply, mul_zero, zero_add, add_zero,
        zero_vecMul, Matrix.of_apply, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, SGate.gate]
      generalize Real.sigmoid ((v 1 ᵥ* W + b) (.f, j)) = F at *
      generalize Real.exp (b (.i, j)) = I at *
      have h4 : F * I + I ≠ 0 := by
        have h5 : F * I + I = (F + 1) * I := by ring
        rw [h5]
        exact mul_ne_zero h3 hx
      field_simp
      ring

/-! ### From almost all to all -/

section Generic

variable {X Y W E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
/-- A set that contains almost all points contains, for almost all `x`, the points `x + j w` for
almost all `w`. -/
private theorem ae_ae_add [MeasurableSpace W] [BorelSpace W] (ν : Measure X) [ν.IsAddHaarMeasure]
    (κ : Measure W) [SFinite κ] {j : W → X} (hj : Measurable j) {p : X → Prop}
    (hp : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂ν, ∀ᵐ w ∂κ, p (x + j w) := by
  -- a measurable set of full measure
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have h1 : ∀ᵐ x ∂ν, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have h2 : ∀ x, x ∉ N → p x := fun x hx => by
    by_contra h
    exact hx (hN h)
  have h3 : MeasurableSet {q : X × W | q.1 + j q.2 ∉ N} :=
    (measurable_fst.add (hj.comp measurable_snd)) hNm.compl
  have h4 : ∀ᵐ x ∂ν, ∀ᵐ w ∂κ, x + j w ∉ N :=
    (Measure.ae_ae_comm (p := fun x w => x + j w ∉ N) h3).2 (Filter.Eventually.of_forall fun w =>
      (measurePreserving_add_right ν (j w)).quasiMeasurePreserving.ae h1)
  exact h4.mono fun x hx => hx.mono fun w hw => h2 _ hw

variable {y : X → Y} {U : Set X} {J : W →L[ℝ] X} {s : X → Y → W}

/-- **Near a point `x` almost all values of `y` are taken at good points,** if the shifts by `J w`
move the value `y` in every direction. -/
private theorem exists_good_near [MeasurableSpace Y] [BorelSpace Y] (ν : Measure X)
    [ν.IsAddHaarMeasure] (κ : Measure Y) [κ.IsAddHaarMeasure] (hU : IsOpen U)
    (hy : ContinuousOn y U) (hs : ∀ x ∈ U, Continuous (s x))
    (hsc : ∀ x ∈ U, ContinuousAt (fun p : X × Y => s p.1 p.2) (x, 0)) (hs0 : ∀ x ∈ U, s x 0 = 0)
    (hadd : ∀ x ∈ U, ∀ k e, y (x + J (k + s x e)) = y (x + J k) + e) {p : X → Prop}
    (hp : ∀ᵐ x ∂ν, p x) {x : X} (hx : x ∈ U) {V : Set X} (hV : V ∈ nhds x) :
    ∃ N ∈ nhds (y x), ∀ᵐ t ∂κ, t ∈ N → ∃ a ∈ V, p a ∧ y a = t := by
  borelize W
  -- the point with the value `t` that belongs to a point `q` near `x` and a small shift `k`
  let F : (X × W) × Y → X := fun q => q.1.1 + J (q.1.2 + s q.1.1 (q.2 - y (q.1.1 + J q.1.2)))
  have hF : Filter.Tendsto F (nhds ((x, 0), y x)) (nhds x) := by
    have h1 : ContinuousAt (fun q : (X × W) × Y => q.1.1 + J q.1.2) ((x, 0), y x) :=
      (by fun_prop : Continuous fun q : (X × W) × Y => q.1.1 + J q.1.2).continuousAt
    have h2 : ContinuousAt (fun q : (X × W) × Y => y (q.1.1 + J q.1.2)) ((x, 0), y x) :=
      ContinuousAt.comp (g := y) (by
        simp only [map_zero, add_zero]
        exact hy.continuousAt (hU.mem_nhds hx)) h1
    have h3 : ContinuousAt (fun q : (X × W) × Y => s q.1.1 (q.2 - y (q.1.1 + J q.1.2)))
        ((x, 0), y x) :=
      ContinuousAt.comp (g := fun p : X × Y => s p.1 p.2)
        (f := fun q : (X × W) × Y => (q.1.1, q.2 - y (q.1.1 + J q.1.2))) (by
          simp only [map_zero, add_zero, sub_self]
          exact hsc x hx)
        ((continuous_fst.fst.continuousAt).prodMk (continuous_snd.continuousAt.sub h2))
    have h4 : ContinuousAt F ((x, 0), y x) :=
      (continuous_fst.fst.continuousAt).add
        (J.continuous.continuousAt.comp (continuous_fst.snd.continuousAt.add h3))
    have h5 : F ((x, 0), y x) = x := by
      simp only [F, map_zero, add_zero, sub_self, hs0 x hx]
    have h6 := h4.tendsto
    rwa [h5] at h6
  obtain ⟨N₁₂, hN₁₂, N₃, hN₃, hsub⟩ := mem_nhds_prod_iff.1 (hF hV)
  obtain ⟨N₁, hN₁, N₂, hN₂, hsub'⟩ := mem_nhds_prod_iff.1 hN₁₂
  -- a good point `x₁` near `x`
  obtain ⟨x₁, hx₁p, hx₁, hx₁U⟩ := (Measure.dense_of_ae
    (ae_ae_add ν (Measure.addHaar : Measure W) J.continuous.measurable hp)).inter_nhds_nonempty
      (Filter.inter_mem hN₁ (hU.mem_nhds hx))
  -- a good shift `k` near `0`
  obtain ⟨k, hkp, hk⟩ := (Measure.dense_of_ae
    (ae_ae_add (Measure.addHaar : Measure W) κ (hs x₁ hx₁U).measurable
      hx₁p)).inter_nhds_nonempty hN₂
  refine ⟨N₃, hN₃, ?_⟩
  have h1 := (measurePreserving_add_right κ (-y (x₁ + J k))).quasiMeasurePreserving.ae hkp
  filter_upwards [h1] with t ht htN
  refine ⟨F ((x₁, k), t), hsub ⟨hsub' ⟨hx₁, hk⟩, htN⟩, ?_, ?_⟩
  · simp only [F, sub_eq_add_neg]
    exact ht
  · simp only [F]
    rw [hadd x₁ hx₁U, add_sub_cancel]

omit [BorelSpace X] in
/-- **From almost all to all:** let `D = g ∘ y` at almost all points of an open set `U`, where `D`
and `y` are continuous and the shifts by `J w` move the value `y` in every direction. Then any two
points of `U` with the same value `y` have the same value `D`. -/
private theorem eq_of_ae_eq [TopologicalSpace E] [T2Space E] (_ : BorelSpace X) (ν : Measure X)
    (_ : ν.IsAddHaarMeasure) (hU : IsOpen U) (hy : ContinuousOn y U)
    (hs : ∀ x ∈ U, Continuous (s x))
    (hsc : ∀ x ∈ U, ContinuousAt (fun p : X × Y => s p.1 p.2) (x, 0)) (hs0 : ∀ x ∈ U, s x 0 = 0)
    (hadd : ∀ x ∈ U, ∀ k e, y (x + J (k + s x e)) = y (x + J k) + e) {D : X → E}
    (hD : ContinuousOn D U) {g : Y → E} (h : ∀ᵐ x ∂ν, x ∈ U → D x = g (y x)) {x x' : X}
    (hx : x ∈ U) (hx' : x' ∈ U) (hxx' : y x = y x') : D x = D x' := by
  borelize Y
  by_contra hne
  obtain ⟨A, A', hA, hA', hxA, hxA', hAA'⟩ := t2_separation hne
  have h1 : ∀ {x : X}, x ∈ U → ∀ {A : Set E}, IsOpen A → D x ∈ A → U ∩ D ⁻¹' A ∈ nhds x :=
    fun hx A hA hxA => Filter.inter_mem (hU.mem_nhds hx)
      ((hD.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds (hA.mem_nhds hxA))
  obtain ⟨N, hN, hNt⟩ := exists_good_near ν (Measure.addHaar : Measure Y) hU hy hs hsc hs0 hadd h
    hx (h1 hx hA hxA)
  obtain ⟨N', hN', hNt'⟩ := exists_good_near ν (Measure.addHaar : Measure Y) hU hy hs hsc hs0 hadd
    h hx' (h1 hx' hA' hxA')
  rw [← hxx'] at hN'
  -- a value `t` that good points near `x` and near `x'` take
  obtain ⟨t, ⟨htp, htp'⟩, ht, ht'⟩ := (Measure.dense_of_ae (hNt.and hNt')).inter_nhds_nonempty
    (Filter.inter_mem hN hN')
  obtain ⟨a, ⟨haU, haA⟩, hap, hat⟩ := htp ht
  obtain ⟨a', ⟨haU', haA'⟩, hap', hat'⟩ := htp' ht'
  have h2 : D a = D a' := by rw [hap haU, hap' haU', hat, hat']
  exact Set.disjoint_left.1 hAA' haA (by rw [h2]; exact haA')

end Generic

/-! ### The proof for abstract cells -/

namespace FreeCells

variable {C : Cells d n ρ} {G : Type} [DecidableEq G]

/-- The motion of `v = χ(h)` when `h` moves by `h Z + a`, where `a = 0` with a normalization. -/
private theorem fderiv_map_shift {χ : Normalization} (hχ : χ.Pos) (Z : Matrix d d ℝ) {a : d → ℝ}
    (ha : χ ≠ .none → a = 0) (h : Matrix (Fin 2) d ℝ) :
    fderiv ℝ χ.map h (h * Z + Matrix.of fun _ => a)
      = LinearHybrid.tangent χ Z (χ.map h) + Matrix.of fun _ => a := by
  rw [map_add, LinearHybrid.fderiv_map_mul hχ]
  congr 1
  cases χ with
  | none =>
    show fderiv ℝ (fun h : Matrix (Fin 2) d ℝ => h) h _ = _
    rw [fderiv_fun_id]
    rfl
  | rms ε =>
    have h1 : (Matrix.of fun _ => a : Matrix (Fin 2) d ℝ) = 0 := by
      rw [ha (by simp)]
      rfl
    rw [h1, map_zero]

/-- A motion of the numbers of the one gate `g₀` alone. -/
private noncomputable def gateMove (g₀ : G) :
    Matrix (Fin 2) n ℝ →L[ℝ] (Fin 2 × G × n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w i => if i.2.1 = g₀ then w i.1 i.2.2 else 0
      map_add' := fun w w' => funext fun i => by
        by_cases h : i.2.1 = g₀ <;> simp [h]
      map_smul' := fun c w => funext fun i => by
        by_cases h : i.2.1 = g₀ <;> simp [h] }

/-- **What the proof of Lemma 7 uses of the cells** `F`, with the projection `P` and the
normalization `χ`. The outputs in the open set `good` are those at which no denominator of the proof
vanishes. -/
private structure Tame (F : FreeCells C G) (P : Matrix n d ℝ) (χ : Normalization) where
  good : Set (Matrix (Fin 2) n ℝ)
  isOpen_good : IsOpen good
  isOpen_dom : IsOpen F.dom
  continuousOn_out : ContinuousOn F.out F.dom
  continuousOn_move : ∀ w', ContinuousOn (fun q : (Matrix (Fin 2) d ℝ × Matrix (Fin 2) d ℝ) ×
    (Fin 2 × G × n → ℝ) => F.move q.1.1 q.2 q.1.2 w') (Set.univ ×ˢ F.dom)
  /-- The numbers of the gate `g₀` move the outputs in every direction. -/
  g₀ : G
  push : (Fin 2 × G × n → ℝ) → Matrix (Fin 2) n ℝ → Matrix (Fin 2) n ℝ
  push_zero : ∀ ς, push ς 0 = 0
  continuous_push : ∀ ς, Continuous (push ς)
  continuousAt_push : ∀ ς ∈ F.dom, F.out ς ∈ good → ContinuousAt
    (fun p : (Fin 2 × G × n → ℝ) × Matrix (Fin 2) n ℝ => push p.1 p.2) (ς, 0)
  out_push : ∀ ς ∈ F.dom, F.out ς ∈ good → ∀ k e,
    F.out (ς + gateMove g₀ (k + push ς e)) = F.out (ς + gateMove g₀ k) + e
  /-- The outputs take all values in `good`, and this set is large. -/
  onto : ∀ M ∈ good, ∃ ς ∈ F.dom, F.out ς = M
  large : ∀ k, ∃ M ∈ good, M + k ∈ good
  /-- The algebra of Lemma 7 for `a = 0`, and what `a` changes. -/
  rigid : ∀ (Z : Matrix d d ℝ) (w' : C.Wt), (∀ h, ∀ ς ∈ F.dom, ∀ ς' ∈ F.dom, F.out ς ∈ good →
    F.out ς = F.out ς' → F.move (χ.map h) ς (LinearHybrid.tangent χ Z (χ.map h)) w' * P
      = F.move (χ.map h) ς' (LinearHybrid.tangent χ Z (χ.map h)) w' * P) →
    Z ∈ χ.lie d ∧ w' - F.follow Z 0 ∈ F.silent
  bias : (d → ℝ) → C.Wt
  move_shift : ∀ a v ς v' w',
    F.move v ς (v' + Matrix.of fun _ => a) w' = F.move v ς v' (w' + bias a)
  follow_eq : ∀ Z a, F.follow Z a = F.follow Z 0 - bias a
  still : ∀ Z w', w' - F.follow Z 0 ∈ F.silent → ∀ v, ∀ ς ∈ F.dom, F.move v ς (v * Z) w' = 0

variable {F : FreeCells C G} {P : Matrix n d ℝ} {χ : Normalization}

omit [Fintype ρ] in
/-- The motion of the output of the layer is continuous. -/
private theorem Tame.continuousOn_layerMove (T : F.Tame P χ) (hχ : χ.Pos) (P' : Matrix n d ℝ)
    (A A' Z : Matrix d d ℝ) (a : d → ℝ) (w' : C.Wt) :
    ContinuousOn (F.layerMove P P' A A' χ Z a w') (Set.univ ×ˢ F.dom) := by
  have hmul : ∀ {k l : Type} [Fintype k] [Fintype l] (B : Matrix k l ℝ),
      Continuous fun M : Matrix (Fin 2) k ℝ => M * B := fun B =>
    continuous_id.matrix_mul continuous_const
  have h1 : Continuous fun h : Matrix (Fin 2) d ℝ => h * Z + Matrix.of fun _ => a :=
    (hmul Z).add continuous_const
  have h2 : Continuous (χ.map : Matrix (Fin 2) d ℝ → Matrix (Fin 2) d ℝ) :=
    continuous_iff_continuousAt.2 fun h =>
      (Normalization.analyticOnNhd_map hχ h (Set.mem_univ _)).continuousAt
  have h3 : Continuous fun h : Matrix (Fin 2) d ℝ =>
      fderiv ℝ χ.map h (h * Z + Matrix.of fun _ => a) :=
    continuous_iff_continuousAt.2 fun h => (LinearHybrid.analyticAt_fderiv_apply
      (Normalization.analyticOnNhd_map hχ h (Set.mem_univ _)) analyticAt_id
        ((LinearHybrid.analyticAt_matrix_mul analyticAt_id analyticAt_const).add
          analyticAt_const)).continuousAt
  have h4 : ContinuousOn (fun x : Matrix (Fin 2) d ℝ × (Fin 2 × G × n → ℝ) =>
      F.move (χ.map x.1) x.2 (fderiv ℝ χ.map x.1 (x.1 * Z + Matrix.of fun _ => a)) w')
        (Set.univ ×ˢ F.dom) :=
    (T.continuousOn_move w').comp
      ((((h2.comp continuous_fst).prodMk (h3.comp continuous_fst)).prodMk
        continuous_snd).continuousOn) fun x hx => ⟨Set.mem_univ _, hx.2⟩
  have h5 : ContinuousOn (fun x : Matrix (Fin 2) d ℝ × (Fin 2 × G × n → ℝ) => F.out x.2)
      (Set.univ ×ˢ F.dom) :=
    T.continuousOn_out.comp continuous_snd.continuousOn fun x hx => hx.2
  exact ((((hmul A).comp (h1.comp continuous_fst)).add
    ((hmul A').comp continuous_fst)).continuousOn.add ((hmul P).comp_continuousOn h4)).add
      ((hmul P').comp_continuousOn h5)

omit [Fintype ρ] in
/-- **`y` determines `ẏ` everywhere:** if `ẏ = g(y)` for almost all hidden states and numbers, then
any two choices with good outputs and the same `y` have the same `ẏ`. -/
private theorem Tame.layerMove_eq [Fintype G] (T : F.Tame P χ) (hχ : χ.Pos) [DecidableEq d]
    {Pi : Matrix d n ℝ} (hP : Pi * P = 1) {P' : Matrix n d ℝ}
    {A A' Z : Matrix d d ℝ} {a : d → ℝ} {w' : C.Wt}
    (ν : Measure (Matrix (Fin 2) d ℝ × (Fin 2 × G × n → ℝ))) [hν : ν.IsAddHaarMeasure]
    {g : Matrix (Fin 2) d ℝ → Matrix (Fin 2) d ℝ}
    (hg : ∀ᵐ x ∂ν, x.2 ∈ F.dom → F.layerMove P P' A A' χ Z a w' x = g (F.layerOut P A x))
    {x x' : Matrix (Fin 2) d ℝ × (Fin 2 × G × n → ℝ)} (hx : x.2 ∈ F.dom) (hx' : x'.2 ∈ F.dom)
    (hxg : F.out x.2 ∈ T.good) (hxg' : F.out x'.2 ∈ T.good)
    (h : F.layerOut P A x = F.layerOut P A x') :
    F.layerMove P P' A A' χ Z a w' x = F.layerMove P P' A A' χ Z a w' x' := by
  have hmul : ∀ {k l : Type} [Fintype k] [Fintype l] (B : Matrix k l ℝ),
      Continuous fun M : Matrix (Fin 2) k ℝ => M * B := fun B =>
    continuous_id.matrix_mul continuous_const
  let U : Set (Matrix (Fin 2) d ℝ × (Fin 2 × G × n → ℝ)) :=
    Set.univ ×ˢ (F.dom ∩ F.out ⁻¹' T.good)
  have hU : IsOpen U :=
    isOpen_univ.prod (T.continuousOn_out.isOpen_inter_preimage T.isOpen_dom T.isOpen_good)
  have hsub : U ⊆ Set.univ ×ˢ F.dom := fun x hx => ⟨hx.1, hx.2.1⟩
  have hout : ContinuousOn (fun x : Matrix (Fin 2) d ℝ × (Fin 2 × G × n → ℝ) => F.out x.2)
      (Set.univ ×ˢ F.dom) :=
    T.continuousOn_out.comp continuous_snd.continuousOn fun x hx => hx.2
  have hy : ContinuousOn (F.layerOut P A) U :=
    (((hmul A).comp continuous_fst).continuousOn.add ((hmul P).comp_continuousOn hout)).mono hsub
  have hB : BorelSpace (Matrix (Fin 2) d ℝ × (Fin 2 × G × n → ℝ)) := by
    have : SecondCountableTopology (Matrix (Fin 2) d ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin 2 → d → ℝ))
    exact Prod.borelSpace
  let J : Matrix (Fin 2) n ℝ →L[ℝ] Matrix (Fin 2) d ℝ × (Fin 2 × G × n → ℝ) :=
    LinearMap.toContinuousLinearMap (LinearMap.prod 0 (gateMove T.g₀).toLinearMap)
  refine eq_of_ae_eq (J := J) (s := fun x e => T.push x.2 (e * Pi)) hB ν hν hU
    hy
    (fun x _ => (T.continuous_push x.2).comp (hmul Pi)) (fun x hx => ?_)
    (fun x _ => by rw [Matrix.zero_mul, T.push_zero]) (fun x hx k e => ?_)
    ((T.continuousOn_layerMove hχ P' A A' Z a w').mono hsub)
    (hg.mono fun x hx hxU => hx hxU.2.1) ⟨Set.mem_univ _, hx, hxg⟩ ⟨Set.mem_univ _, hx', hxg'⟩ h
  · refine ContinuousAt.comp (g := fun p : (Fin 2 × G × n → ℝ) × Matrix (Fin 2) n ℝ =>
      T.push p.1 p.2) (f := fun p : (Matrix (Fin 2) d ℝ × (Fin 2 × G × n → ℝ)) ×
        Matrix (Fin 2) d ℝ => (p.1.2, p.2 * Pi)) ?_
      ((continuous_fst.snd.prodMk ((hmul Pi).comp continuous_snd)).continuousAt)
    simp only [Matrix.zero_mul]
    exact T.continuousAt_push x.2 hx.2.1 hx.2.2
  · have h1 : ∀ w, F.layerOut P A (x + J w)
        = x.1 * A + F.out (x.2 + gateMove T.g₀ w) * P := fun w => by
      show (x.1 + 0) * A + F.out (x.2 + gateMove T.g₀ w) * P = _
      rw [add_zero]
    refine (h1 _).trans (Eq.trans ?_ (congrArg (· + e) (h1 k)).symm)
    show x.1 * A + F.out (x.2 + gateMove T.g₀ (k + T.push x.2 (e * Pi))) * P
      = x.1 * A + F.out (x.2 + gateMove T.g₀ k) * P + e
    rw [T.out_push x.2 hx.2.1 hx.2.2, Matrix.add_mul, Matrix.mul_assoc e, hP, Matrix.mul_one,
      add_assoc]

omit [Fintype ρ] in
/-- **Lemma 7 for abstract cells.** -/
private theorem Tame.oneLayer [Fintype G] (T : F.Tame P χ) (hχ : χ.Pos) [DecidableEq d]
    (hP : P.rank = Fintype.card d) (A : Matrix d d ℝ)
    (ν : Measure (Matrix (Fin 2) d ℝ × (Fin 2 × G × n → ℝ))) [ν.IsAddHaarMeasure] :
    F.OneLayer P A χ ν := by
  intro Z a w' P' A' g ha hg
  obtain ⟨Pi, hPi⟩ : ∃ Pi : Matrix d n ℝ, Pi * P = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.1
      (Matrix.vecMul_surjective_iff_rank_eq_card.2 hP)
  have hall := fun {x x'} => T.layerMove_eq hχ hPi (P' := P') (A := A) (A' := A') (Z := Z) (a := a)
    (w' := w') ν hg (x := x) (x' := x')
  -- the cells, at a fixed hidden state
  have hmv : ∀ h ς, F.move (χ.map h) ς (fderiv ℝ χ.map h (h * Z + Matrix.of fun _ => a)) w'
      = F.move (χ.map h) ς (LinearHybrid.tangent χ Z (χ.map h)) (w' + T.bias a) := fun h ς => by
    rw [fderiv_map_shift hχ Z ha, T.move_shift]
  obtain ⟨hZ, hw⟩ := T.rigid Z (w' + T.bias a) fun h ς hς ς' hς' hgd he => by
    have h1 := hall (x := (h, ς)) (x' := (h, ς')) hς hς' hgd (he ▸ hgd) (by
      simp only [layerOut, he])
    simp only [layerMove, hmv, he] at h1
    exact add_left_cancel (add_right_cancel h1)
  -- so the outputs stand still
  have hmove : ∀ x : Matrix (Fin 2) d ℝ × (Fin 2 × G × n → ℝ), x.2 ∈ F.dom →
      F.layerMove P P' A A' χ Z a w' x
        = x.1 * (Z * A + A') + F.out x.2 * P' + Matrix.of fun _ => a ᵥ* A := fun x hx => by
    have h1 : (Matrix.of fun _ => a : Matrix (Fin 2) d ℝ) * A = Matrix.of fun _ => a ᵥ* A := rfl
    simp only [layerMove, hmv]
    rw [LinearHybrid.tangent_of_mem_lie hZ, T.still Z _ hw _ _ hx, Matrix.zero_mul, add_zero,
      Matrix.add_mul, h1, Matrix.mul_add, Matrix.mul_assoc]
    abel
  -- the kernel of `(h, m) ↦ h A + m P`
  have hker : ∀ (k : Matrix (Fin 2) d ℝ) (k' : Matrix (Fin 2) n ℝ), k * A + k' * P = 0 →
      k * (Z * A + A') + k' * P' = 0 := fun k k' hk => by
    obtain ⟨M, hM, hM'⟩ := T.large k'
    obtain ⟨ς, hς, rfl⟩ := T.onto M hM
    obtain ⟨ς', hς', he⟩ := T.onto _ hM'
    have h1 := hall (x := (k, ς')) (x' := (0, ς)) hς' hς (he ▸ hM') hM (by
      simp only [layerOut, he, Matrix.add_mul, Matrix.zero_mul]
      rw [add_left_comm, hk, add_zero, zero_add])
    rw [hmove _ hς', hmove _ hς] at h1
    have h2 := add_right_cancel h1
    simp only [he, Matrix.add_mul, Matrix.zero_mul, zero_add] at h2
    rw [add_left_comm] at h2
    exact add_eq_left.1 h2
  have h1 : A * (Pi * P') = Z * A + A' := by
    refine sub_eq_zero.1 (LSTM.eq_zero_of_forall_mul_eq_zero (T := Fin 2) fun k => ?_)
    have h2 := hker k (-(k * A * Pi)) (by
      rw [Matrix.neg_mul, Matrix.mul_assoc _ Pi, hPi, Matrix.mul_one, add_neg_cancel])
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sub_eq_zero]
    rw [Matrix.neg_mul, add_neg_eq_zero] at h2
    exact h2.symm
  have h2 : P * (Pi * P') = P' := by
    refine sub_eq_zero.1 (LSTM.eq_zero_of_forall_mul_eq_zero (T := Fin 2) fun k => ?_)
    have h3 := hker 0 (k * P * Pi - k) (by
      rw [Matrix.sub_mul, Matrix.mul_assoc _ Pi, hPi, Matrix.mul_one, sub_self, Matrix.zero_mul,
        add_zero])
    rw [Matrix.zero_mul, zero_add, Matrix.sub_mul] at h3
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact h3
  refine ⟨hZ, ?_, Pi * P', h1, h2, fun x hx => ?_⟩
  · rw [T.follow_eq, sub_sub_eq_add_sub]
    exact hw
  · rw [hmove x hx, ← h1]
    simp only [layerOut]
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h2]

end FreeCells

/-! ### Arguments that stand still -/

/-- The input stands still where it is zero. -/
private theorem tangent_zero_free {T : Type} (χ : Normalization) (Z : Matrix d d ℝ) :
    LinearHybrid.tangent χ Z (0 : Matrix T d ℝ) = 0 := by
  cases χ with
  | none => exact Matrix.zero_mul Z
  | rms ε =>
    refine funext fun t => ?_
    have h1 : LinearHybrid.tangent (.rms ε) Z (0 : Matrix T d ℝ) t
      = (0 : d → ℝ) ᵥ* Z - ((((0 : d → ℝ) ᵥ* Z) ⬝ᵥ (0 : d → ℝ)) / (Fintype.card d : ℝ))
          • (0 : d → ℝ) := rfl
    rw [h1, zero_vecMul, smul_zero, sub_zero]
    rfl

/-- **One column of the weights:** if the argument `v_t w + β` stands still for all hidden states,
when they move by `h Z`, the column `w` by `w'` and the bias by `β`, then `β = 0` and `w' = -Z w`,
and `Z ∈ 𝔤` if the column is not zero. -/
private theorem column_rigid {χ : Normalization} (hχ : χ.Pos) {Z : Matrix d d ℝ} (t : Fin 2)
    {w w' : d → ℝ} {β : ℝ} (h : ∀ u : Matrix (Fin 2) d ℝ,
      LinearHybrid.tangent χ Z (χ.map u) t ⬝ᵥ w + χ.map u t ⬝ᵥ w' + β = 0) :
    β = 0 ∧ w' = -(Z *ᵥ w) ∧ (w ≠ 0 → Z ∈ χ.lie d) := by
  classical
  -- the equation holds at all inputs
  have h1 : ∀ v : Matrix (Fin 2) d ℝ,
      LinearHybrid.tangent χ Z v t ⬝ᵥ w + v t ⬝ᵥ w' + β = 0 := by
    refine LinearHybrid.eq_zero_of_comp_map hχ (fun v _ => ?_) h
    exact (((Finset.analyticAt_fun_sum _ fun l _ => (LinearHybrid.analyticAt_entry
      (LinearHybrid.analyticAt_tangent χ Z analyticAt_id) t l).fun_mul analyticAt_const)).fun_add
        (Finset.analyticAt_fun_sum _ fun l _ => (LinearHybrid.analyticAt_entry
          analyticAt_id t l).fun_mul analyticAt_const)).fun_add analyticAt_const
  have hβ : β = 0 := by
    have h2 := h1 0
    rw [tangent_zero_free] at h2
    have h3 : (0 : Matrix (Fin 2) d ℝ) t = 0 := rfl
    rwa [h3, zero_dotProduct, zero_dotProduct, zero_add, zero_add] at h2
  subst hβ
  refine ⟨rfl, ?_⟩
  by_cases hw : w = 0
  · subst hw
    refine ⟨?_, fun h => absurd rfl h⟩
    rw [mulVec_zero, neg_zero]
    funext l
    have h2 := h1 (Matrix.of fun _ => Pi.single l 1)
    have h3 : (Matrix.of fun _ : Fin 2 => (Pi.single l 1 : d → ℝ)) t = Pi.single l 1 := rfl
    rwa [dotProduct_zero, zero_add, add_zero, h3, single_one_dotProduct] at h2
  · have hy : w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_self_eq_zero.1 h)
    obtain ⟨hZ, hC⟩ := LinearHybrid.mem_lie_of_tangent (T := Fin 2) (J := Unit) (χ := χ) (Z := Z)
      (C := Matrix.of fun l _ => w l) (C' := Matrix.of fun l _ => w' l) (y := w) (fun _ => hy)
      fun _ => ⟨t, fun v => by
        have h2 := h1 v
        rw [add_zero] at h2
        exact h2⟩
    exact ⟨funext fun l => congrFun (congrFun hC l) (), fun _ => hZ⟩

/-- A row that has the same product with all rows `m` without a zero is zero. -/
private theorem row_rigid {r : n → ℝ} {c : ℝ}
    (h : ∀ m : n → ℝ, (∀ k, m k ≠ 0) → c + m ⬝ᵥ r = 0) : c = 0 ∧ r = 0 := by
  classical
  have h1 := h 1 fun _ => one_ne_zero
  have h2 := h ((2 : ℝ) • 1) fun _ => by simp
  rw [smul_dotProduct, smul_eq_mul] at h2
  refine ⟨by linarith, funext fun k => ?_⟩
  have h3 := h (1 + Pi.single k 1) fun l => by
    rcases eq_or_ne l k with rfl | hl
    · simp
    · simp [hl]
  rw [add_dotProduct, single_one_dotProduct] at h3
  show r k = 0
  linarith

/-- The motion of the arguments of the gates at the token `t`, equation (10), without the term of
the peephole weights: `v̇_t W + v_t Ẇ + ḃ`, and `m_1 K Ṙ` more at the second token. -/
private def moveArg {J : Type} (W W' : Matrix d J ℝ) (R' : Matrix ρ J ℝ) (b' : J → ℝ)
    (K : Matrix n ρ ℝ) (v v' : Matrix (Fin 2) d ℝ) (m : n → ℝ) (t : Fin 2) : J → ℝ :=
  if t = 0 then v' 0 ᵥ* W + v 0 ᵥ* W' + b' else v' 1 ᵥ* W + v 1 ᵥ* W' + b' + (m ᵥ* K) ᵥ* R'

/-- **One gate of one cell:** if its argument at the second token stands still for all hidden states
and all outputs `m_1` without a zero, its weights follow the change of basis. -/
private theorem gate_rigid [DecidableEq ρ] {J : Type} {χ : Normalization} (hχ : χ.Pos)
    {Z : Matrix d d ℝ} {W W' : Matrix d J ℝ} {R' : Matrix ρ J ℝ} {b' : J → ℝ} {K : Matrix n ρ ℝ}
    (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) {j : J} (h : ∀ u (m : n → ℝ), (∀ k, m k ≠ 0) →
      moveArg W W' R' b' K (χ.map u) (LinearHybrid.tangent χ Z (χ.map u)) m 1 j = 0) :
    b' j = 0 ∧ (∀ l, W' l j = -(Z * W) l j) ∧ (∀ l, R' l j = 0)
      ∧ ((∃ l, W l j ≠ 0) → Z ∈ χ.lie d) := by
  have h1 : ∀ u, _ ∧ K *ᵥ (fun l => R' l j) = 0 := fun u => row_rigid fun m hm => by
    have h2 := h u m hm
    have h3 : ((m ᵥ* K) ᵥ* R') j = m ⬝ᵥ (K *ᵥ fun l => R' l j) :=
      (dotProduct_mulVec m K fun l => R' l j).symm
    simp only [moveArg, one_ne_zero, ite_false, Pi.add_apply, h3] at h2
    exact h2
  obtain ⟨hb, hw, hZ⟩ := column_rigid hχ 1 (w := fun l => W l j) (w' := fun l => W' l j)
    fun u => (h1 u).1
  refine ⟨hb, fun l => congrFun hw l, fun l => ?_, fun hl => hZ fun h0 => ?_⟩
  · obtain ⟨K', hK'⟩ := hK
    have h2 := congrArg (fun x => K' *ᵥ x) (h1 0).2
    simp only [mulVec_mulVec, hK', one_mulVec, mulVec_zero] at h2
    exact congrFun h2 l
  · obtain ⟨l, hl⟩ := hl
    exact hl (congrFun h0 l)

/-- `Z ∈ 𝔤` if this follows from any column that is not zero of a matrix of rank `d`. -/
private theorem mem_lie_of_rank {J : Type} [Fintype J] {χ : Normalization} {Z : Matrix d d ℝ}
    {W : Matrix d J ℝ} (hW : W.rank = Fintype.card d)
    (h : ∀ j, (∃ l, W l j ≠ 0) → Z ∈ χ.lie d) : Z ∈ χ.lie d := by
  by_cases h0 : W = 0
  · rw [h0, Matrix.rank_zero] at hW
    have : IsEmpty d := Fintype.card_eq_zero_iff.1 hW.symm
    have hZ : Z = 0 := Subsingleton.elim _ _
    exact hZ ▸ zero_mem _
  · obtain ⟨l, j, hlj⟩ : ∃ l j, W l j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h0 (Matrix.ext hall)
    exact h j ⟨l, hlj⟩

/-- If two matrices have the same product with `P`, differ in a row only in the column `j`, and the
row `j` of `P` is not zero, then they agree in this column too. -/
private theorem eq_of_mul_eq_free {T : Type} {A B : Matrix T n ℝ} {P : Matrix n d ℝ} {j : n}
    (hj : P j ≠ 0) (h : A * P = B * P) {t : T} (hk : ∀ k, k ≠ j → A t k = B t k) :
    A t j = B t j := by
  classical
  obtain ⟨l, hl⟩ : ∃ l, P j l ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hj (funext hall)
  have h4 := congrFun (congrFun h t) l
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single j] at h4
  · rw [← sub_mul] at h4
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hl)
  · intro k _ hkj
    rw [hk k hkj, sub_self]
  · exact fun hj => absurd (Finset.mem_univ j) hj

/-- The matrices without a zero entry. -/
private def nonzero (n : Type) : Set (Matrix (Fin 2) n ℝ) := {M | ∀ t j, M t j ≠ 0}

/-- They form an open set. -/
private theorem isOpen_nonzero : IsOpen (nonzero n) := by
  simp only [nonzero, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun t => isOpen_iInter_of_finite fun j =>
    isOpen_ne_fun (by fun_prop) continuous_const

/-- A number above all entries of a matrix. -/
private theorem exists_large (k : Matrix (Fin 2) n ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ t j, |k t j| < c := by
  refine ⟨1 + ∑ t, ∑ j, |k t j|, by positivity, fun t j => ?_⟩
  have h1 : |k t j| ≤ ∑ j, |k t j| :=
    Finset.single_le_sum (f := fun j => |k t j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j, |k t j| ≤ ∑ t, ∑ j, |k t j| :=
    Finset.single_le_sum (f := fun t => ∑ j, |k t j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ t)
  linarith

/-- Two matrices without a zero that differ by a given matrix. -/
private theorem nonzero_large (k : Matrix (Fin 2) n ℝ) : ∃ M ∈ nonzero n, M + k ∈ nonzero n := by
  obtain ⟨c, hc, hk⟩ := exists_large k
  refine ⟨Matrix.of fun _ _ => c, fun _ _ => hc.ne', fun t j => ?_⟩
  have h1 := (abs_lt.1 (hk t j)).1
  show c + k t j ≠ 0
  linarith

/-- A shift `a` of the motion of the inputs moves the arguments as the motion `a W` of the biases
does. -/
private theorem moveArg_shift {J : Type} (W W' : Matrix d J ℝ) (R' : Matrix ρ J ℝ) (b' : J → ℝ)
    (K : Matrix n ρ ℝ) (v v' : Matrix (Fin 2) d ℝ) (a : d → ℝ) (m : n → ℝ) :
    moveArg W W' R' b' K v (v' + Matrix.of fun _ => a) m
      = moveArg W W' R' (b' + a ᵥ* W) K v v' m := by
  have h1 : ∀ t, (v' + Matrix.of fun _ => a : Matrix (Fin 2) d ℝ) t = v' t + a := fun _ => rfl
  funext t
  simp only [moveArg, h1, add_vecMul]
  split_ifs <;> abel

/-- The arguments stand still along the change of basis `Z`. -/
private theorem moveArg_follow {J : Type} (W : Matrix d J ℝ) (b' : J → ℝ)
    (K : Matrix n ρ ℝ) (v : Matrix (Fin 2) d ℝ) (Z : Matrix d d ℝ) (m : n → ℝ) :
    moveArg W (-(Z * W)) (0 : Matrix ρ J ℝ) b' K v (v * Z) m = fun _ => b' := by
  have h1 : ∀ t, (v * Z) t = v t ᵥ* Z := fun _ => rfl
  funext t
  simp only [moveArg, h1, vecMul_vecMul, vecMul_neg, vecMul_zero, add_zero, add_neg_cancel,
    zero_add, ite_self]

/-- The shift of the output gates that moves the outputs `o ⊙ τ` by `e`. -/
private noncomputable def scalePush {N : Type} (τ : N → Matrix (Fin 2) n ℝ) (x : N)
    (e : Matrix (Fin 2) n ℝ) : Matrix (Fin 2) n ℝ :=
  Matrix.of fun t j => e t j / τ x t j

omit [Fintype n] in
/-- It is continuous in the motion. -/
private theorem continuous_scalePush {N : Type} (τ : N → Matrix (Fin 2) n ℝ) (x : N) :
    Continuous (scalePush τ x) :=
  continuous_pi fun t => continuous_pi fun j => Continuous.div_const
    (f := fun e : Matrix (Fin 2) n ℝ => e t j)
      ((continuous_apply j).comp (continuous_apply t)) _

/-- The hyperbolic tangent is continuous. -/
@[fun_prop]
private theorem continuous_tanh_free : Continuous Real.tanh :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_tanh_lstm x).continuousAt

omit [Fintype n] in
/-- It is continuous where no factor vanishes. -/
private theorem continuousAt_scalePush {N : Type} [TopologicalSpace N]
    {τ : N → Matrix (Fin 2) n ℝ} {x : N} (h : ∀ t j, ContinuousAt (fun x => τ x t j) x)
    (h0 : ∀ t j, τ x t j ≠ 0) :
    ContinuousAt (fun p : N × Matrix (Fin 2) n ℝ => scalePush τ p.1 p.2) (x, 0) :=
  continuousAt_pi.2 fun t => continuousAt_pi.2 fun j =>
    (((continuous_apply j).comp ((continuous_apply t).comp continuous_snd)).continuousAt).div
      (ContinuousAt.comp (g := fun x => τ x t j) (f := fun p : N × Matrix (Fin 2) n ℝ => p.1)
        (h t j) continuous_fst.continuousAt) (h0 t j)

/-! ### LSTM cells -/

/-- `tanh 1 < 2 tanh 2`. -/
private theorem tanh_one_lt_free : Real.tanh 1 < 2 * Real.tanh 2 := by
  have h1 : Real.tanh 1 < Real.tanh 2 := by
    have e1 := tanh_half_lstm 2
    have e2 := tanh_half_lstm 4
    norm_num at e1 e2
    rw [e1, e2]
    have h2 := Real.sigmoid_lt (show (2 : ℝ) < 4 by norm_num)
    linarith
  have h2 := tanh_pos_lstm (x := 2) (by norm_num)
  linarith

/-- **One token of one cell:** if the motion of the output is the same for all numbers that give the
same output `M ≠ 0`, while the content `x` before the token stands still, then the arguments of the
gates stand still, and so does the peephole weight of the output gate. -/
private theorem token_rigid_free {M x D : ℝ} (hM : M ≠ 0) {a : Gate → ℝ} {q : Peep → ℝ}
    (h : ∀ s, newM s x = M → moveM s x a q 0 = D) :
    a .i + x * q .i = 0 ∧ a .z = 0 ∧ a .o = 0 ∧ q .o = 0 ∧ (x ≠ 0 → a .f + x * q .f = 0) := by
  -- the numbers `i, f, z` with the content `c ≠ 0`
  have h1 : ∀ i f z c : ℝ, f * x + i * z = c → c ≠ 0 →
      M / Real.tanh c * (1 - M / Real.tanh c) * (a .o + c * q .o) * Real.tanh c
        + M / Real.tanh c * ((1 - Real.tanh c ^ 2) * (f * (1 - f) * (a .f + x * q .f) * x
          + (i * (1 - i) * (a .i + x * q .i) * z + i * ((1 - z ^ 2) * a .z)))) = D := by
    intro i f z c hc hc0
    have ht : Real.tanh c ≠ 0 := by
      rcases lt_or_gt_of_ne hc0 with h2 | h2
      · have h3 := tanh_pos_lstm (neg_pos.2 h2)
        rw [Real.tanh_neg] at h3
        linarith
      · exact (tanh_pos_lstm h2).ne'
    have h2 := h (gateNum i f (M / Real.tanh c) z) (by
      rw [newM_gateNum, hc, div_mul_cancel₀ _ ht])
    rw [moveM_gateNum, hc, mul_zero, add_zero] at h2
    exact h2
  have ht1 := (tanh_pos_lstm one_pos).ne'
  have ht2 := (tanh_pos_lstm two_pos).ne'
  have hw : M / Real.tanh 1 * (1 - Real.tanh 1 ^ 2) ≠ 0 :=
    mul_ne_zero (div_ne_zero hM ht1) (one_sub_tanh_sq_pos_lstm 1).ne'
  have e1 := h1 1 0 1 1 (by ring) one_ne_zero
  have e2 := h1 (-1) 0 (-1) 1 (by ring) one_ne_zero
  have e3 := h1 2 0 (1 / 2) 1 (by ring) one_ne_zero
  -- the arguments of `i` and `z`
  have hi : a .i + x * q .i = 0 := (mul_eq_zero.1 (show
    M / Real.tanh 1 * (1 - Real.tanh 1 ^ 2) * (a .i + x * q .i) = 0 by
      linear_combination (1 / 2) * e2 - (1 / 2) * e1)).resolve_left hw
  have hz : a .z = 0 := by
    rw [hi] at e1 e3
    exact (mul_eq_zero.1 (show M / Real.tanh 1 * (1 - Real.tanh 1 ^ 2) * a .z = 0 by
      linear_combination (2 / 3) * e3 - (2 / 3) * e1)).resolve_left hw
  -- the output gate: the contents `c` and `-c`
  have h2 : ∀ c : ℝ, Real.tanh c ≠ 0 → c ≠ 0 → a .o * M = q .o * c * Real.tanh c := by
    intro c ht hc
    have e4 := h1 1 0 c c (by ring) hc
    have e5 := h1 1 0 (-c) (-c) (by ring) (neg_ne_zero.2 hc)
    rw [hz, hi, Real.tanh_neg] at e5
    rw [hz, hi] at e4
    have e6 : 2 * M / Real.tanh c * (a .o * M - q .o * c * Real.tanh c) = 0 := by
      have e7 := e5.trans e4.symm
      field_simp at e7 ⊢
      linear_combination M * e7
    exact sub_eq_zero.1 ((mul_eq_zero.1 e6).resolve_left
      (div_ne_zero (mul_ne_zero two_ne_zero hM) ht))
  have e4 := h2 1 ht1 one_ne_zero
  have e5 := h2 2 ht2 two_ne_zero
  have hq : q .o = 0 := (mul_eq_zero.1 (show q .o * (2 * Real.tanh 2 - Real.tanh 1) = 0 by
    linear_combination e4 - e5)).resolve_right (sub_pos.2 tanh_one_lt_free).ne'
  have ho : a .o = 0 := by
    rw [hq] at e4
    exact (mul_eq_zero.1 (show a .o * M = 0 by linear_combination e4)).resolve_right hM
  refine ⟨hi, hz, ho, hq, fun hx => ?_⟩
  -- the forget gate: the numbers `f = 0` and `f = 2`
  have e6 := h1 1 2 (1 - 2 * x) 1 (by ring) one_ne_zero
  have e7 : M / Real.tanh 1 * (1 - Real.tanh 1 ^ 2) * x * (a .f + x * q .f) = 0 := by
    rw [hz, hi] at e6 e1
    linear_combination (1 / 2) * e1 - (1 / 2) * e6
  exact (mul_eq_zero.1 e7).resolve_left (mul_ne_zero hw hx)

/-- **Two tokens of one cell:** if the motion of the outputs is the same for all numbers that give
the same outputs `M₀, M₁ ≠ 0`, then the arguments of the second token and the peephole weights stand
still. -/
private theorem cell_rigid_free {M₀ M₁ : ℝ} (hM₀ : M₀ ≠ 0) (hM₁ : M₁ ≠ 0) {a : Fin 2 → Gate → ℝ}
    {q : Peep → ℝ} (h : ∀ s₀ s₁ s₀' s₁' : Gate → ℝ, newM s₀ 0 = M₀ → newM s₁ (newC s₀ 0) = M₁ →
      newM s₀' 0 = M₀ → newM s₁' (newC s₀' 0) = M₁ →
      ∀ t, cellMove s₀ s₁ a q t = cellMove s₀' s₁' a q t) :
    (∀ g, a 1 g = 0) ∧ ∀ g, q g = 0 := by
  have ht1 := (tanh_pos_lstm one_pos).ne'
  -- numbers with a given content after the first token, and numbers for the second token
  have hs₀ : ∀ x : ℝ, Real.tanh x ≠ 0 →
      newM (gateNum 1 0 (M₀ / Real.tanh x) x) 0 = M₀ := by
    intro x hx
    rw [newM_gateNum, zero_mul, zero_add, one_mul, div_mul_cancel₀ _ hx]
  have hs₁ : ∀ c, newM (gateNum 1 0 (M₁ / Real.tanh 1) 1) c = M₁ := by
    intro c
    rw [newM_gateNum, zero_mul, zero_add, one_mul, div_mul_cancel₀ _ ht1]
  -- the first token
  obtain ⟨hi, hz, ho, hqo, -⟩ := token_rigid_free hM₀ (x := 0) (a := a 0) (q := q)
    (D := moveM (gateNum 1 0 (M₀ / Real.tanh 1) 1) 0 (a 0) q 0) fun s hs =>
      h s _ _ _ hs (hs₁ _) (hs₀ 1 ht1) (hs₁ _) 0
  have hc : ∀ s, moveC s 0 (a 0) q 0 = 0 := by
    intro s
    unfold moveC
    rw [hi, hz]
    ring
  -- the second token, with the content `x` after the first token
  have h1 : ∀ x : ℝ, Real.tanh x ≠ 0 → x ≠ 0 → a 1 .i + x * q .i = 0 ∧ a 1 .z = 0 ∧ a 1 .o = 0 ∧
      q .o = 0 ∧ (x ≠ 0 → a 1 .f + x * q .f = 0) := by
    intro x hx _
    refine token_rigid_free hM₁ (D := moveM (gateNum 1 0 (M₁ / Real.tanh 1) 1) x (a 1) q 0)
      fun s hs => ?_
    have hx' : newC (gateNum 1 0 (M₀ / Real.tanh x) x) 0 = x := by
      rw [newC_gateNum]
      ring
    have h2 := h _ s _ _ (hs₀ x hx) (by rw [hx']; exact hs) (hs₀ x hx) (hs₁ _) 1
    have h3 : ∀ s₁, cellMove (gateNum 1 0 (M₀ / Real.tanh x) x) s₁ a q 1
        = moveM s₁ (newC (gateNum 1 0 (M₀ / Real.tanh x) x) 0) (a 1) q
          (moveC (gateNum 1 0 (M₀ / Real.tanh x) x) 0 (a 0) q 0) := fun _ => rfl
    rw [h3, h3, hc, hx'] at h2
    exact h2
  obtain ⟨i1, z1, o1, q1, f1⟩ := h1 1 ht1 one_ne_zero
  obtain ⟨i2, -, -, -, f2⟩ := h1 2 (tanh_pos_lstm two_pos).ne' two_ne_zero
  have f1' := f1 one_ne_zero
  have f2' := f2 two_ne_zero
  refine ⟨fun g => ?_, fun g => ?_⟩
  · cases g
    · linarith
    · linarith
    · exact o1
    · exact z1
  · cases g
    · linarith
    · linarith
    · exact q1

/-- The motion of LSTM cells as a function of the motions `e₁`, `e₂` of the arguments at the two
tokens and `π` of the peephole weights. -/
private noncomputable def lstmMotion (ς : Fin 2 × Gate × n → ℝ) (e : Fin 2 → Gate × n → ℝ)
    (π : Peep × n → ℝ) : Matrix (Fin 2) n ℝ :=
  Matrix.of fun t j => cellMove
    (gateNum (ς (0, .i, j)) (ς (0, .f, j)) (ς (0, .o, j)) (ς (0, .z, j)))
    (gateNum (ς (1, .i, j)) (ς (1, .f, j)) (ς (1, .o, j)) (ς (1, .z, j)))
    (fun t g => e t (g, j)) (fun g => π (g, j)) t

/-- The content of LSTM cells after each token. -/
private def lstmContent (ς : Fin 2 × Gate × n → ℝ) (t : Fin 2) (j : n) : ℝ :=
  if t = 0 then ς (0, .i, j) * ς (0, .z, j)
    else ς (1, .f, j) * (ς (0, .i, j) * ς (0, .z, j)) + ς (1, .i, j) * ς (1, .z, j)

/-- The outputs of LSTM cells. -/
private theorem freeLstm_out (p : Slot (Peep × n → ℝ)) (W : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) (ς : Fin 2 × Gate × n → ℝ) (t : Fin 2) (j : n) :
    (freeLstm p W K).out ς t j = ς (t, .o, j) * Real.tanh (lstmContent ς t j) := by
  fin_cases t <;> rfl

/-- The motion of LSTM cells. -/
private theorem freeLstm_move (p : Slot (Peep × n → ℝ)) (W : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) (v v' : Matrix (Fin 2) d ℝ) (ς : Fin 2 × Gate × n → ℝ)
    (w' : (lstm p : Cells d n ρ).Wt) : (freeLstm p W K).move v ς v' w'
      = lstmMotion ς (moveArg W w'.1 w'.2.1 w'.2.2.1 K v v' ((freeLstm p W K).out ς 0))
        (p.lin w'.2.2.2) := by
  have h0 : (freeLstm p W K).out ς 0
    = fun j => ς (0, .o, j) * Real.tanh (ς (0, .i, j) * ς (0, .z, j)) := rfl
  rw [h0]
  refine Matrix.ext fun t j => ?_
  fin_cases t
  · simp only [lstmMotion, cellMove, moveM_gateNum, Matrix.of_apply, Fin.zero_eta, ite_true,
      moveArg, freeLstm, Matrix.cons_val_zero]
    ring_nf
  · simp only [lstmMotion, cellMove, moveM_gateNum, newC_gateNum, Matrix.of_apply, Fin.mk_one,
      one_ne_zero, ite_false, moveArg, freeLstm, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_add]
    simp only [moveC, gateNum, ite_true]
    ring

omit [Fintype n] in
/-- A gate is the new content or not. -/
private theorem gateNum_self (s : Gate → ℝ) : gateNum (s .i) (s .f) (s .o) (2 * s .z - 1) = s := by
  funext g
  cases g
  · rfl
  · rfl
  · rfl
  · show (2 * s .z - 1 + 1) / 2 = s .z
    ring

/-- Numbers of LSTM cells with the outputs `M`, with other numbers `s₀`, `s₁` for the cell `j`. -/
private noncomputable def lstmPick [DecidableEq n] (M : Matrix (Fin 2) n ℝ) (j : n)
    (s : Fin 2 → Gate → ℝ) : Fin 2 × Gate × n → ℝ := fun i =>
  if i.2.2 = j then (match i.2.1 with | .z => 2 * s i.1 .z - 1 | g => s i.1 g)
    else match i.2.1 with
      | .i => 1
      | .f => 0
      | .o => M i.1 i.2.2 / Real.tanh 1
      | .z => 1

/-- Their outputs. -/
private theorem lstmPick_out [DecidableEq n] (p : Slot (Peep × n → ℝ)) (W : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) {M : Matrix (Fin 2) n ℝ} {j : n} {s : Fin 2 → Gate → ℝ}
    (h₀ : newM (s 0) 0 = M 0 j) (h₁ : newM (s 1) (newC (s 0) 0) = M 1 j) :
    (freeLstm p W K).out (lstmPick M j s) = M := by
  have ht := (tanh_pos_lstm one_pos).ne'
  refine Matrix.ext fun t k => ?_
  rw [freeLstm_out]
  by_cases hk : k = j
  · subst hk
    simp only [newM, newC, mul_zero, zero_add] at h₀ h₁
    fin_cases t
    · simpa [lstmPick, lstmContent] using h₀
    · simpa [lstmPick, lstmContent] using h₁
  · fin_cases t <;> simp [lstmPick, lstmContent, hk, ht]

omit [Fintype n] in
/-- The motion of the cell `k` at these numbers. -/
private theorem lstmPick_motion [DecidableEq n] (M : Matrix (Fin 2) n ℝ) (j : n)
    (s : Fin 2 → Gate → ℝ) (e : Fin 2 → Gate × n → ℝ) (π : Peep × n → ℝ) (t : Fin 2) (k : n) :
    lstmMotion (lstmPick M j s) e π t k = if k = j then
      cellMove (s 0) (s 1) (fun t g => e t (g, j)) (fun g => π (g, j)) t
      else cellMove (gateNum 1 0 (M 0 k / Real.tanh 1) 1) (gateNum 1 0 (M 1 k / Real.tanh 1) 1)
        (fun t g => e t (g, k)) (fun g => π (g, k)) t := by
  by_cases hk : k = j
  · subst hk
    simp only [lstmMotion, lstmPick, Matrix.of_apply, ite_true, gateNum_self]
  · simp only [lstmMotion, lstmPick, Matrix.of_apply, ite_eq_right hk]

/-- **Lemma 7 for LSTM cells,** the algebra for `a = 0`. -/
private theorem freeLstm_rigid [DecidableEq ρ] {p : Slot (Peep × n → ℝ)}
    {W : Matrix d (Gate × n) ℝ}
    (hW : ∀ g, (W.submatrix id fun j => (g, j)).rank = Fintype.card d) {K : Matrix n ρ ℝ}
    (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) {P : Matrix n d ℝ} (hrow : ∀ j, P j ≠ 0)
    {χ : Normalization} (hχ : χ.Pos) (Z : Matrix d d ℝ) (w' : (lstm p : Cells d n ρ).Wt)
    (h : ∀ h, ∀ ς ς' : Fin 2 × Gate × n → ℝ, (freeLstm p W K).out ς ∈ nonzero n →
      (freeLstm p W K).out ς = (freeLstm p W K).out ς' →
      (freeLstm p W K).move (χ.map h) ς (LinearHybrid.tangent χ Z (χ.map h)) w' * P
        = (freeLstm p W K).move (χ.map h) ς' (LinearHybrid.tangent χ Z (χ.map h)) w' * P) :
    Z ∈ χ.lie d ∧ w' - (freeLstm p W K).follow Z 0 ∈ (freeLstm p W K).silent := by
  classical
  -- one cell at a time
  have key : ∀ u (m : n → ℝ), (∀ k, m k ≠ 0) → ∀ j,
      (∀ g, moveArg W w'.1 w'.2.1 w'.2.2.1 K (χ.map u) (LinearHybrid.tangent χ Z (χ.map u)) m 1
        (g, j) = 0) ∧ ∀ g, p.lin w'.2.2.2 (g, j) = 0 := by
    intro u m hm j
    let M : Matrix (Fin 2) n ℝ := Matrix.of fun _ => m
    refine cell_rigid_free (M₀ := m j) (M₁ := m j) (hm j) (hm j)
      (a := fun t g => moveArg W w'.1 w'.2.1 w'.2.2.1 K (χ.map u)
        (LinearHybrid.tangent χ Z (χ.map u)) m t (g, j))
      (q := fun g => p.lin w'.2.2.2 (g, j)) fun s₀ s₁ s₀' s₁' e₀ e₁ e₀' e₁' t => ?_
    have h1 : (freeLstm p W K).out (lstmPick M j ![s₀, s₁]) = M := lstmPick_out p W K e₀ e₁
    have h2 : (freeLstm p W K).out (lstmPick M j ![s₀', s₁']) = M := lstmPick_out p W K e₀' e₁'
    have h3 := h u _ _ (by rw [h1]; exact fun _ k => hm k) (h1.trans h2.symm)
    rw [freeLstm_move, freeLstm_move, h1, h2] at h3
    have h4 := eq_of_mul_eq_free (hrow j) h3 (t := t) fun k hk => by
      rw [lstmPick_motion, lstmPick_motion, ite_eq_right hk, ite_eq_right hk]
    rw [lstmPick_motion, lstmPick_motion, ite_eq_left rfl, ite_eq_left rfl] at h4
    exact h4
  have hgate := fun i : Gate × n => gate_rigid hχ hK (j := i) fun u m hm => (key u m hm i.2).1 i.1
  have hZ : Z ∈ χ.lie d := mem_lie_of_rank (hW .i) fun j => (hgate (.i, j)).2.2.2
  have hp : w'.2.2.2 = 0 := p.lin_injective (by
    rw [map_zero]
    exact funext fun i => (key 0 1 (fun _ => one_ne_zero) i.2).2 i.1)
  refine ⟨hZ, ?_⟩
  have hw : w' = (freeLstm p W K).follow Z 0 := by
    refine Prod.ext (Matrix.ext fun l i => (hgate i).2.1 l) (Prod.ext
      (Matrix.ext fun l i => (hgate i).2.2.1 l) (Prod.ext (funext fun i => ?_) hp))
    refine (hgate i).1.trans ?_
    show 0 = -((0 : d → ℝ) ᵥ* W) i
    rw [zero_vecMul, Pi.zero_apply, neg_zero]
  rw [← hw, sub_self]
  exact zero_mem _

omit [Fintype n] in
/-- LSTM cells whose arguments and peephole weights stand still have outputs that stand still. -/
private theorem lstmMotion_zero (ς : Fin 2 × Gate × n → ℝ) : lstmMotion ς (fun _ => 0) 0 = 0 := by
  refine Matrix.ext fun t j => ?_
  show cellMove _ _ (fun _ _ => 0) (fun _ => 0) t = 0
  unfold cellMove moveM moveC
  split_ifs <;> ring

omit [Fintype n] in
/-- The motion of LSTM cells is continuous in the numbers and in the motion of the arguments. -/
private theorem continuous_lstmMotion {X : Type} [TopologicalSpace X]
    {ς : X → Fin 2 × Gate × n → ℝ} (hς : Continuous ς) {e : X → Fin 2 → Gate × n → ℝ}
    (he : Continuous e) (π : Peep × n → ℝ) : Continuous fun x => lstmMotion (ς x) (e x) π := by
  have h1 : ∀ i, Continuous fun x => ς x i := fun i => (continuous_apply i).comp hς
  have h2 : ∀ t i, Continuous fun x => e x t i := fun t i =>
    (continuous_apply i).comp ((continuous_apply t).comp he)
  refine continuous_pi fun t => continuous_pi fun j => ?_
  fin_cases t
  · simp only [lstmMotion, cellMove, moveM_gateNum, Matrix.of_apply, Fin.zero_eta, ite_true]
    fun_prop
  · simp only [lstmMotion, cellMove, moveM_gateNum, newC_gateNum, Matrix.of_apply, Fin.mk_one,
      one_ne_zero, ite_false, moveC, gateNum]
    fun_prop

/-- The outputs of LSTM cells are continuous in the numbers. -/
private theorem continuous_freeLstm_out (p : Slot (Peep × n → ℝ)) (W : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) : Continuous (freeLstm p W K).out := by
  refine continuous_pi fun t => continuous_pi fun j => ?_
  simp only [freeLstm_out]
  fin_cases t
  · simp only [lstmContent, Fin.zero_eta, ite_true]
    fun_prop
  · simp only [lstmContent, Fin.mk_one, one_ne_zero, ite_false]
    fun_prop

/-- The motion of the arguments is continuous in the inputs, their motion and the outputs. -/
private theorem continuous_moveArg {J X : Type} [TopologicalSpace X] (W W' : Matrix d J ℝ)
    (R' : Matrix ρ J ℝ) (b' : J → ℝ) (K : Matrix n ρ ℝ) {v v' : X → Matrix (Fin 2) d ℝ}
    (hv : Continuous v) (hv' : Continuous v') {m : X → n → ℝ} (hm : Continuous m) :
    Continuous fun x => moveArg W W' R' b' K (v x) (v' x) (m x) := by
  have h1 : ∀ t, Continuous fun x => v x t := fun t => (continuous_apply t).comp hv
  have h2 : ∀ t, Continuous fun x => v' x t := fun t => (continuous_apply t).comp hv'
  have h3 : ∀ {k l : Type} [Fintype k] (B : Matrix k l ℝ) {r : X → k → ℝ}, Continuous r →
      Continuous fun x => r x ᵥ* B := fun B r hr => hr.matrix_vecMul continuous_const
  refine continuous_pi fun t => ?_
  simp only [moveArg]
  split_ifs
  · exact ((h3 W (h2 0)).add (h3 W' (h1 0))).add continuous_const
  · exact (((h3 W (h2 1)).add (h3 W' (h1 1))).add continuous_const).add (h3 R' (h3 K hm))

/-- LSTM cells have what the proof of Lemma 7 uses. -/
private noncomputable def freeLstm_tame [DecidableEq ρ] {p : Slot (Peep × n → ℝ)}
    {W : Matrix d (Gate × n) ℝ}
    (hW : ∀ g, (W.submatrix id fun j => (g, j)).rank = Fintype.card d) {K : Matrix n ρ ℝ}
    (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) {P : Matrix n d ℝ} (hrow : ∀ j, P j ≠ 0)
    {χ : Normalization} (hχ : χ.Pos) : (freeLstm p W K).Tame P χ where
  good := nonzero n
  isOpen_good := isOpen_nonzero
  isOpen_dom := isOpen_univ
  continuousOn_out := (continuous_freeLstm_out p W K).continuousOn
  continuousOn_move w' := by
    simp only [freeLstm_move]
    exact (continuous_lstmMotion continuous_snd (continuous_moveArg W _ _ _ K continuous_fst.fst
      continuous_fst.snd ((continuous_apply 0).comp
        ((continuous_freeLstm_out p W K).comp continuous_snd))) _).continuousOn
  g₀ := .o
  push := scalePush fun ς => Matrix.of fun t j => Real.tanh (lstmContent ς t j)
  push_zero ς := Matrix.ext fun t j => zero_div _
  continuous_push := continuous_scalePush _
  continuousAt_push ς _ h := by
    refine continuousAt_scalePush (fun t j => Continuous.continuousAt ?_) fun t j h0 =>
      h t j (by rw [freeLstm_out]; exact mul_eq_zero_of_right _ h0)
    fin_cases t
    · simp only [lstmContent, Fin.zero_eta, ite_true, Matrix.of_apply]
      fun_prop
    · simp only [lstmContent, Fin.mk_one, one_ne_zero, ite_false, Matrix.of_apply]
      fun_prop
  out_push ς _ h k e := by
    have h1 : ∀ w t j, lstmContent (ς + FreeCells.gateMove (n := n) Gate.o w) t j
        = lstmContent ς t j := by
      intro w t j
      fin_cases t <;> simp [lstmContent, FreeCells.gateMove]
    have h2 : ∀ w t j, (ς + FreeCells.gateMove (n := n) Gate.o w) (t, .o, j)
        = ς (t, .o, j) + w t j :=
      fun w t j => by simp [FreeCells.gateMove]
    refine Matrix.ext fun t j => ?_
    have h3 : Real.tanh (lstmContent ς t j) ≠ 0 := fun h0 =>
      h t j (by rw [freeLstm_out]; exact mul_eq_zero_of_right _ h0)
    rw [Matrix.add_apply, freeLstm_out, freeLstm_out, h1, h1, h2, h2]
    show (ς (t, .o, j) + (k t j + e t j / Real.tanh (lstmContent ς t j))) * _ = _
    linear_combination div_mul_cancel₀ (e t j) h3
  onto M _ := by
    have ht := (tanh_pos_lstm one_pos).ne'
    refine ⟨fun i => match i.2.1 with
      | .i => 1
      | .f => 0
      | .o => M i.1 i.2.2 / Real.tanh 1
      | .z => 1, Set.mem_univ _, Matrix.ext fun t j => ?_⟩
    rw [freeLstm_out]
    fin_cases t <;> simp [lstmContent, ht]
  large := nonzero_large
  rigid Z w' h := freeLstm_rigid hW hK hrow hχ Z w' fun u ς ς' h1 h2 =>
    h u ς (Set.mem_univ _) ς' (Set.mem_univ _) h1 h2
  bias a := (0, 0, a ᵥ* W, 0)
  move_shift a v ς v' w' := by
    let β : (lstm p : Cells d n ρ).Wt := (0, 0, a ᵥ* W, 0)
    have h1 : w' + β = (w'.1, w'.2.1, w'.2.2.1 + a ᵥ* W, w'.2.2.2) :=
      Prod.ext (add_zero w'.1) (Prod.ext (add_zero w'.2.1) (Prod.ext rfl (add_zero w'.2.2.2)))
    show _ = (freeLstm p W K).move v ς v' (w' + β)
    rw [h1, freeLstm_move, moveArg_shift]
    exact (freeLstm_move p W K v v' ς (w'.1, w'.2.1, w'.2.2.1 + a ᵥ* W, w'.2.2.2)).symm
  follow_eq Z a := by
    refine Prod.ext (sub_zero (-(Z * W))).symm (Prod.ext (sub_zero (0 : Matrix ρ (Gate × n) ℝ)).symm
      (Prod.ext ?_ (sub_zero (0 : p.Q)).symm))
    show -(a ᵥ* W) = -((0 : d → ℝ) ᵥ* W) - a ᵥ* W
    rw [zero_vecMul, neg_zero, zero_sub]
  still Z w' h v ς _ := by
    have h0 : w' = (freeLstm p W K).follow Z 0 := sub_eq_zero.1 h
    have h1 : w'.1 = -(Z * W) := congrArg (fun w => w.1) h0
    have h2 : w'.2.1 = 0 := congrArg (fun w => w.2.1) h0
    have h3 : w'.2.2.1 = 0 := (congrArg (fun w => w.2.2.1) h0).trans (by
      show -((0 : d → ℝ) ᵥ* W) = 0
      rw [zero_vecMul, neg_zero])
    have h4 : w'.2.2.2 = 0 := congrArg (fun w => w.2.2.2) h0
    rw [freeLstm_move, h1, h2, h3, h4, moveArg_follow, map_zero]
    exact lstmMotion_zero ς

/-! ### sLSTM cells -/

/-- The motion of the output of one sLSTM cell after the first token, with the numbers `o`, `z` and
the motion `e` of the arguments. -/
private def slstmFirst (o z : ℝ) (e : Gate → ℝ) : ℝ :=
  o * (1 - o) * e .o * z + o * (e .i * z + (1 - z ^ 2) * e .z - z * e .i)

/-- The motion of its output after the second token, with the numbers `f`, `o`, `z` of this token
and `z₁` of the first. -/
private noncomputable def slstmSecond (f o z z₁ : ℝ) (e₁ e : Gate → ℝ) : ℝ :=
  o * (1 - o) * e .o * ((f * z₁ + z) / (f + 1))
    + o * ((f * (1 - f) * e .f * z₁ + f * (e₁ .i * z₁ + (1 - z₁ ^ 2) * e₁ .z) + e .i * z
        + (1 - z ^ 2) * e .z) / (f + 1)
      - (f * z₁ + z) * (f * (1 - f) * e .f + f * e₁ .i + e .i) / (f + 1) ^ 2)

/-- If the motion after a token is the same for the numbers `z` and `M/z`, the arguments of the
output gate and of the new content stand still. -/
private theorem slstm_token_rigid {M D a b : ℝ} (hM : M ≠ 0)
    (h : ∀ x : ℝ, x ≠ 0 → M / x * (1 - M / x) * a * x + M / x * ((1 - x ^ 2) * b) = D) :
    a = 0 ∧ b = 0 := by
  have e1 := h 1 one_ne_zero
  have e2 := h (-1) (neg_ne_zero.2 one_ne_zero)
  have e3 := h 2 two_ne_zero
  have ho : a = 0 := (mul_eq_zero.1 (show M ^ 2 * a = 0 by
    linear_combination (1 / 2) * e2 - (1 / 2) * e1)).resolve_left (pow_ne_zero 2 hM)
  rw [ho] at e1 e3
  exact ⟨ho, (mul_eq_zero.1 (show M * b = 0 by
    linear_combination (2 / 3) * e1 - (2 / 3) * e3)).resolve_left hM⟩

/-- **Two tokens of one cell:** if the motion of the outputs is the same for all numbers with the
outputs `M₀, M₁ ≠ 0`, then at the second token the arguments of `f`, `o` and `z` stand still, and
that of the input gate moves as at the first token. -/
private theorem slstm_cell_rigid {M₀ M₁ : ℝ} (hM₀ : M₀ ≠ 0) (hM₁ : M₁ ≠ 0) {e₁ e : Gate → ℝ}
    {D₁ D : ℝ} (h : ∀ o₁ z₁ f o z : ℝ, -1 < f → o₁ * z₁ = M₀ →
      o * ((f * z₁ + z) / (f + 1)) = M₁ →
        slstmFirst o₁ z₁ e₁ = D₁ ∧ slstmSecond f o z z₁ e₁ e = D) :
    (∀ g, g ≠ .i → e g = 0) ∧ e .i = e₁ .i := by
  -- the first token
  obtain ⟨-, hz₁⟩ := slstm_token_rigid (M := M₀) (D := D₁) (a := e₁ .o) (b := e₁ .z) hM₀
    fun x hx => by
      have h1 := (h (M₀ / x) x 0 M₁ 1 neg_one_lt_zero (div_mul_cancel₀ _ hx) (by ring)).1
      unfold slstmFirst at h1
      linear_combination h1
  -- the second token, after a first token with `z = 1`
  have h2 : ∀ f o z : ℝ, -1 < f → o * ((f * 1 + z) / (f + 1)) = M₁ →
      slstmSecond f o z 1 e₁ e = D := fun f o z hf hM => (h M₀ 1 f o z hf (mul_one _) hM).2
  obtain ⟨ho, hz⟩ := slstm_token_rigid (M := M₁) (D := D) (a := e .o) (b := e .z) hM₁
    fun x hx => by
      have h3 := h2 0 (M₁ / x) x neg_one_lt_zero (by
        rw [zero_mul, zero_add, zero_add, div_one, div_mul_cancel₀ _ hx])
      unfold slstmSecond at h3
      linear_combination h3
  -- the forget gates `0`, `1` and `2`
  have e0 := h2 0 M₁ 1 neg_one_lt_zero (by ring)
  have e1 := h2 1 (2 * M₁) 0 (by norm_num) (by ring)
  have e2 := h2 2 (3 / 2 * M₁) 0 (by norm_num) (by ring)
  unfold slstmSecond at e0 e1 e2
  rw [ho, hz, hz₁] at e0 e1 e2
  have hi : e .i = e₁ .i := sub_eq_zero.1 ((mul_eq_zero.1 (show M₁ * (e .i - e₁ .i) = 0 by
    linear_combination 2 * e0 - 2 * e1)).resolve_left hM₁)
  rw [hi] at e0 e2
  have hf : e .f = 0 := (mul_eq_zero.1 (show M₁ * e .f = 0 by
    linear_combination 3 * e0 - 3 * e2)).resolve_left hM₁
  refine ⟨fun g hg => ?_, hi⟩
  cases g
  · exact absurd rfl hg
  · exact hf
  · exact ho
  · exact hz

/-- The motion of sLSTM cells as a function of the motions of the arguments at the two tokens. -/
private noncomputable def slstmMotion (ς : Fin 2 × SGate × n → ℝ) (e : Fin 2 → Gate × n → ℝ) :
    Matrix (Fin 2) n ℝ :=
  Matrix.of fun t j => if t = 0 then slstmFirst (ς (0, .o, j)) (ς (0, .z, j)) fun g => e 0 (g, j)
    else slstmSecond (ς (1, .f, j)) (ς (1, .o, j)) (ς (1, .z, j)) (ς (0, .z, j))
      (fun g => e 0 (g, j)) fun g => e 1 (g, j)

/-- The content of sLSTM cells after each token, divided by the normalizer. -/
private noncomputable def slstmContent (ς : Fin 2 × SGate × n → ℝ) (t : Fin 2) (j : n) : ℝ :=
  if t = 0 then ς (0, .z, j)
    else (ς (1, .f, j) * ς (0, .z, j) + ς (1, .z, j)) / (ς (1, .f, j) + 1)

/-- The outputs of sLSTM cells. -/
private theorem freeSlstm_out (W : Matrix d (Gate × n) ℝ) (K : Matrix n ρ ℝ)
    (ς : Fin 2 × SGate × n → ℝ) (t : Fin 2) (j : n) :
    (freeSlstm W K).out ς t j = ς (t, .o, j) * slstmContent ς t j := by
  fin_cases t <;> rfl

/-- The motion of sLSTM cells. -/
private theorem freeSlstm_move (W : Matrix d (Gate × n) ℝ) (K : Matrix n ρ ℝ)
    (v v' : Matrix (Fin 2) d ℝ) (ς : Fin 2 × SGate × n → ℝ) (w' : (slstm : Cells d n ρ).Wt) :
    (freeSlstm W K).move v ς v' w'
      = slstmMotion ς (moveArg W w'.1 w'.2.1 w'.2.2 K v v' ((freeSlstm W K).out ς 0)) := by
  refine Matrix.ext fun t j => ?_
  fin_cases t <;> rfl

/-- Numbers of sLSTM cells with the outputs `M`, with other numbers for the cell `j`. -/
private noncomputable def slstmPick [DecidableEq n] (M : Matrix (Fin 2) n ℝ) (j : n)
    (s : Fin 2 → SGate → ℝ) : Fin 2 × SGate × n → ℝ := fun i =>
  if i.2.2 = j then s i.1 i.2.1 else match i.2.1 with
    | .f => 0
    | .o => M i.1 i.2.2
    | .z => 1

/-- **The input gate of one cell:** its weights stand still, if its argument moves by the same
amount at both tokens and does not depend on the input. -/
private theorem input_rigid [DecidableEq ρ] {J : Type} {χ : Normalization} (hχ : χ.Pos)
    {Z : Matrix d d ℝ} {W W' : Matrix d J ℝ} {R' : Matrix ρ J ℝ} {b' : J → ℝ} {K : Matrix n ρ ℝ}
    (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) {j : J} (hj : ∀ l, W l j = 0)
    (h : ∀ u (m : n → ℝ), (∀ k, m k ≠ 0) →
      moveArg W W' R' b' K (χ.map u) (LinearHybrid.tangent χ Z (χ.map u)) m 1 j
        = moveArg W W' R' b' K (χ.map u) (LinearHybrid.tangent χ Z (χ.map u)) m 0 j) :
    (∀ l, W' l j = 0) ∧ ∀ l, R' l j = 0 := by
  classical
  have h0 : ∀ v : d → ℝ, (v ᵥ* W) j = 0 := fun v => by
    simp only [vecMul, dotProduct, hj, mul_zero, Finset.sum_const_zero]
  have h1 : ∀ u : Matrix (Fin 2) d ℝ,
      χ.map u 1 ⬝ᵥ (fun l => W' l j) - χ.map u 0 ⬝ᵥ (fun l => W' l j) = 0
      ∧ K *ᵥ (fun l => R' l j) = 0 := fun u => row_rigid fun m hm => by
    have h2 := h u m hm
    have h3 : ((m ᵥ* K) ᵥ* R') j = m ⬝ᵥ (K *ᵥ fun l => R' l j) :=
      (dotProduct_mulVec m K fun l => R' l j).symm
    simp only [moveArg, one_ne_zero, ite_false, ite_true, Pi.add_apply, h3, h0] at h2
    have h4 : ∀ v : d → ℝ, (v ᵥ* W') j = v ⬝ᵥ fun l => W' l j := fun _ => rfl
    rw [h4, h4] at h2
    linear_combination h2
  refine ⟨fun l => ?_, fun l => ?_⟩
  · have h2 := LinearHybrid.eq_zero_of_comp_map hχ (T := Fin 2) (f := fun v : Matrix (Fin 2) d ℝ =>
      v 1 ⬝ᵥ (fun l => W' l j) - v 0 ⬝ᵥ fun l => W' l j) (fun v _ =>
        (Finset.analyticAt_fun_sum _ fun l _ => (LinearHybrid.analyticAt_entry
          analyticAt_id 1 l).fun_mul analyticAt_const).fun_sub
        (Finset.analyticAt_fun_sum _ fun l _ => (LinearHybrid.analyticAt_entry
          analyticAt_id 0 l).fun_mul analyticAt_const)) (fun u => (h1 u).1)
      (Matrix.of fun t => if t = 1 then Pi.single l 1 else 0)
    have h3 : (Matrix.of fun t : Fin 2 => if t = 1 then (Pi.single l 1 : d → ℝ) else 0) 1
      = Pi.single l 1 := rfl
    have h4 : (Matrix.of fun t : Fin 2 => if t = 1 then (Pi.single l 1 : d → ℝ) else 0) 0
      = 0 := rfl
    simp only [h3, h4, single_one_dotProduct, zero_dotProduct, sub_zero] at h2
    exact h2
  · obtain ⟨K', hK'⟩ := hK
    have h2 := congrArg (fun x => K' *ᵥ x) (h1 0).2
    simp only [mulVec_mulVec, hK', one_mulVec, mulVec_zero] at h2
    exact congrFun h2 l

/-- **Lemma 7 for sLSTM cells,** the algebra for `a = 0`. -/
private theorem freeSlstm_rigid [DecidableEq ρ] {W : Matrix d (Gate × n) ℝ}
    (hWi : ∀ l j, W l (.i, j) = 0)
    (hW : ∀ g, g ≠ .i → (W.submatrix id fun j => (g, j)).rank = Fintype.card d) {K : Matrix n ρ ℝ}
    (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) {P : Matrix n d ℝ} (hrow : ∀ j, P j ≠ 0)
    {χ : Normalization} (hχ : χ.Pos) (Z : Matrix d d ℝ) (w' : (slstm : Cells d n ρ).Wt)
    (h : ∀ h, ∀ ς ∈ (freeSlstm W K).dom, ∀ ς' ∈ (freeSlstm W K).dom,
      (freeSlstm W K).out ς ∈ nonzero n → (freeSlstm W K).out ς = (freeSlstm W K).out ς' →
      (freeSlstm W K).move (χ.map h) ς (LinearHybrid.tangent χ Z (χ.map h)) w' * P
        = (freeSlstm W K).move (χ.map h) ς' (LinearHybrid.tangent χ Z (χ.map h)) w' * P) :
    Z ∈ χ.lie d ∧ w' - (freeSlstm W K).follow Z 0 ∈ (freeSlstm W K).silent := by
  classical
  -- one cell at a time
  have key : ∀ u (m : n → ℝ), (∀ k, m k ≠ 0) → ∀ j,
      (∀ g, g ≠ .i → moveArg W w'.1 w'.2.1 w'.2.2 K (χ.map u)
        (LinearHybrid.tangent χ Z (χ.map u)) m 1 (g, j) = 0)
      ∧ moveArg W w'.1 w'.2.1 w'.2.2 K (χ.map u) (LinearHybrid.tangent χ Z (χ.map u)) m 1 (.i, j)
        = moveArg W w'.1 w'.2.1 w'.2.2 K (χ.map u) (LinearHybrid.tangent χ Z (χ.map u)) m 0
          (.i, j) := by
    intro u m hm j
    let M : Matrix (Fin 2) n ℝ := Matrix.of fun _ => m
    let N : (o₁ z₁ f o z : ℝ) → Fin 2 × SGate × n → ℝ := fun o₁ z₁ f o z =>
      slstmPick M j ![fun g => match g with | .f => 0 | .o => o₁ | .z => z₁,
        fun g => match g with | .f => f | .o => o | .z => z]
    have hN : ∀ o₁ z₁ f o z : ℝ, -1 < f → o₁ * z₁ = m j → o * ((f * z₁ + z) / (f + 1)) = m j →
        N o₁ z₁ f o z ∈ (freeSlstm W K).dom ∧ (freeSlstm W K).out (N o₁ z₁ f o z) = M := by
      intro o₁ z₁ f o z hf h₁ h₂
      refine ⟨fun k => ?_, Matrix.ext fun t k => ?_⟩
      · by_cases hk : k = j <;> simp [N, slstmPick, hk, hf]
      · rw [freeSlstm_out]
        by_cases hk : k = j
        · subst hk
          fin_cases t
          · simpa [N, M, slstmPick, slstmContent] using h₁
          · simpa [N, M, slstmPick, slstmContent] using h₂
        · fin_cases t <;> simp [N, M, slstmPick, slstmContent, hk]
    have hbase := hN (m j) 1 0 (m j) 1 neg_one_lt_zero (mul_one _) (by ring)
    refine slstm_cell_rigid (M₀ := m j) (M₁ := m j) (hm j) (hm j)
      (e₁ := fun g => moveArg W w'.1 w'.2.1 w'.2.2 K (χ.map u)
        (LinearHybrid.tangent χ Z (χ.map u)) m 0 (g, j))
      (e := fun g => moveArg W w'.1 w'.2.1 w'.2.2 K (χ.map u)
        (LinearHybrid.tangent χ Z (χ.map u)) m 1 (g, j))
      (D₁ := slstmFirst (m j) 1 fun g => moveArg W w'.1 w'.2.1 w'.2.2 K (χ.map u)
        (LinearHybrid.tangent χ Z (χ.map u)) m 0 (g, j))
      (D := slstmSecond 0 (m j) 1 1 (fun g => moveArg W w'.1 w'.2.1 w'.2.2 K (χ.map u)
        (LinearHybrid.tangent χ Z (χ.map u)) m 0 (g, j)) fun g => moveArg W w'.1 w'.2.1 w'.2.2 K
          (χ.map u) (LinearHybrid.tangent χ Z (χ.map u)) m 1 (g, j))
      fun o₁ z₁ f o z hf h₁ h₂ => ?_
    obtain ⟨hd, ho⟩ := hN o₁ z₁ f o z hf h₁ h₂
    have h3 := h u _ hd _ hbase.1 (by rw [ho]; exact fun _ k => hm k) (ho.trans hbase.2.symm)
    rw [freeSlstm_move, freeSlstm_move, ho, hbase.2] at h3
    have h4 := fun t => eq_of_mul_eq_free (hrow j) h3 (t := t) fun k hk => by
      fin_cases t <;> simp [slstmMotion, N, slstmPick, hk]
    have h5 := h4 0
    have h6 := h4 1
    simp only [slstmMotion, N, slstmPick, Matrix.of_apply, ite_true, one_ne_zero, ite_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h5 h6
    exact ⟨h5, h6⟩
  have hgate := fun (g : Gate) (hg : g ≠ .i) (j : n) => gate_rigid hχ hK (j := (g, j))
    fun u m hm => (key u m hm j).1 g hg
  have hinput := fun j : n => input_rigid hχ hK (j := ((.i, j) : Gate × n)) (fun l => hWi l j)
    fun u m hm => (key u m hm j).2
  have hZ : Z ∈ χ.lie d := mem_lie_of_rank (hW .f (by decide)) fun j =>
    (hgate .f (by decide) j).2.2.2
  refine ⟨hZ, Matrix.ext fun l i => ?_, Matrix.ext fun l i => ?_, fun g j hg => ?_⟩
  · obtain ⟨g, j⟩ := i
    show w'.1 l (g, j) - (-(Z * W)) l (g, j) = 0
    by_cases hg : g = .i
    · subst hg
      rw [(hinput j).1 l, Matrix.neg_apply, Matrix.mul_apply]
      simp only [hWi, mul_zero, Finset.sum_const_zero, neg_zero, sub_zero]
    · rw [(hgate g hg j).2.1 l, Matrix.neg_apply, sub_self]
  · obtain ⟨g, j⟩ := i
    show w'.2.1 l (g, j) - 0 = 0
    rw [sub_zero]
    by_cases hg : g = .i
    · subst hg
      exact (hinput j).2 l
    · exact (hgate g hg j).2.2.1 l
  · show w'.2.2 (g, j) - -((0 : d → ℝ) ᵥ* W) (g, j) = 0
    rw [zero_vecMul, Pi.zero_apply, neg_zero, sub_zero]
    exact (hgate g hg j).1

/-- The motion of one cell after the second token is continuous where its normalizer is not
zero. -/
private theorem continuousOn_slstmSecond {X : Type} [TopologicalSpace X] {S : Set X}
    {f o z z₁ : X → ℝ} {e₁ e : X → Gate → ℝ} (hf : ContinuousOn f S) (ho : ContinuousOn o S)
    (hz : ContinuousOn z S) (hz₁ : ContinuousOn z₁ S) (he₁ : ∀ g, ContinuousOn (fun x => e₁ x g) S)
    (he : ∀ g, ContinuousOn (fun x => e x g) S) (h0 : ∀ x ∈ S, f x + 1 ≠ 0) :
    ContinuousOn (fun x => slstmSecond (f x) (o x) (z x) (z₁ x) (e₁ x) (e x)) S := by
  have hν : ContinuousOn (fun x => f x + 1) S := hf.add continuousOn_const
  have hc : ContinuousOn (fun x => f x * z₁ x + z x) S := (hf.mul hz₁).add hz
  have h1 : ContinuousOn (fun x => 1 - f x) S := continuousOn_const.sub hf
  have h2 : ContinuousOn (fun x => o x * (1 - o x) * e x .o) S :=
    (ho.mul (continuousOn_const.sub ho)).mul (he .o)
  have h3 : ContinuousOn (fun x => f x * (1 - f x) * e x .f) S := (hf.mul h1).mul (he .f)
  have h4 : ContinuousOn (fun x => e₁ x .i * z₁ x + (1 - z₁ x ^ 2) * e₁ x .z) S :=
    ((he₁ .i).mul hz₁).add ((continuousOn_const.sub (hz₁.pow 2)).mul (he₁ .z))
  have h5 : ContinuousOn (fun x => f x * (1 - f x) * e x .f * z₁ x
      + f x * (e₁ x .i * z₁ x + (1 - z₁ x ^ 2) * e₁ x .z) + e x .i * z x
        + (1 - z x ^ 2) * e x .z) S :=
    (((h3.mul hz₁).add (hf.mul h4)).add ((he .i).mul hz)).add
      ((continuousOn_const.sub (hz.pow 2)).mul (he .z))
  have h6 : ContinuousOn (fun x => f x * (1 - f x) * e x .f + f x * e₁ x .i + e x .i) S :=
    (h3.add (hf.mul (he₁ .i))).add (he .i)
  exact (h2.mul (hc.div hν h0)).add (ho.mul ((h5.div hν h0).sub ((hc.mul h6).div (hν.pow 2)
    fun x hx => pow_ne_zero 2 (h0 x hx))))

/-- The motion of the arguments is continuous where the outputs `M` are. -/
private theorem continuousOn_moveArg {J X : Type} [TopologicalSpace X] {S : Set X}
    (W W' : Matrix d J ℝ) (R' : Matrix ρ J ℝ) (b' : J → ℝ) (K : Matrix n ρ ℝ)
    {v v' : X → Matrix (Fin 2) d ℝ} (hv : Continuous v) (hv' : Continuous v')
    {M : X → Matrix (Fin 2) n ℝ} (hM : ContinuousOn M S) :
    ContinuousOn (fun x => moveArg W W' R' b' K (v x) (v' x) (M x 0)) S := by
  have h1 : Continuous fun q : (Matrix (Fin 2) d ℝ × Matrix (Fin 2) d ℝ) × Matrix (Fin 2) n ℝ =>
      moveArg W W' R' b' K q.1.1 q.1.2 (q.2 0) :=
    continuous_moveArg W W' R' b' K continuous_fst.fst continuous_fst.snd
      ((continuous_apply 0).comp continuous_snd)
  have h2 : ContinuousOn (fun x => ((v x, v' x), M x)) S :=
    (hv.prodMk hv').continuousOn.prodMk hM
  have h3 := h1.comp_continuousOn h2
  exact h3

omit [Fintype n] in
/-- The motion of sLSTM cells is continuous where the normalizers are positive. -/
private theorem continuousOn_slstmMotion {X : Type} [TopologicalSpace X]
    {ς : X → Fin 2 × SGate × n → ℝ} (hς : Continuous ς) {e : X → Fin 2 → Gate × n → ℝ} {S : Set X}
    (he : ContinuousOn e S) (h0 : ∀ x ∈ S, ∀ j, ς x (1, .f, j) + 1 ≠ 0) :
    ContinuousOn (fun x => slstmMotion (ς x) (e x)) S := by
  have h1 : ∀ i, ContinuousOn (fun x => ς x i) S := fun i =>
    ((continuous_apply i).comp hς).continuousOn
  have h2 : ∀ t i, ContinuousOn (fun x => e x t i) S := fun t i =>
    Continuous.comp_continuousOn (g := fun E : Fin 2 → Gate × n → ℝ => E t i) (by fun_prop) he
  refine continuousOn_pi.2 fun t => continuousOn_pi.2 fun j => ?_
  fin_cases t
  · simp only [slstmMotion, slstmFirst, Matrix.of_apply, Fin.zero_eta, ite_true]
    fun_prop
  · have h3 := continuousOn_slstmSecond (h1 (1, .f, j)) (h1 (1, .o, j)) (h1 (1, .z, j))
      (h1 (0, .z, j)) (e₁ := fun x g => e x 0 (g, j)) (e := fun x g => e x 1 (g, j))
      (fun g => h2 0 (g, j)) (fun g => h2 1 (g, j)) fun x hx => h0 x hx j
    simp only [slstmMotion, Matrix.of_apply, Fin.mk_one, one_ne_zero, ite_false]
    exact h3

/-- The factor of the output gates is continuous where the normalizers are positive. -/
private theorem continuousOn_slstmContent (W : Matrix d (Gate × n) ℝ) (K : Matrix n ρ ℝ)
    (t : Fin 2) (j : n) :
    ContinuousOn (fun ς : Fin 2 × SGate × n → ℝ => slstmContent ς t j) (freeSlstm W K).dom := by
  have h0 : ∀ ς ∈ (freeSlstm W K).dom, ς (1, .f, j) + 1 ≠ 0 := fun ς hς => by
    have h1 : -1 < ς (1, .f, j) := hς j
    exact (by linarith : 0 < ς (1, .f, j) + 1).ne'
  fin_cases t
  · simp only [slstmContent, Fin.zero_eta, ite_true]
    fun_prop
  · simp only [slstmContent, Fin.mk_one, one_ne_zero, ite_false]
    fun_prop (disch := exact h0)

/-- The outputs of sLSTM cells are continuous where the normalizers are positive. -/
private theorem continuousOn_freeSlstm_out (W : Matrix d (Gate × n) ℝ) (K : Matrix n ρ ℝ) :
    ContinuousOn (freeSlstm W K).out (freeSlstm W K).dom := by
  refine continuousOn_pi.2 fun t => continuousOn_pi.2 fun j => ?_
  simp only [freeSlstm_out]
  exact (continuous_apply _).continuousOn.mul (continuousOn_slstmContent W K t j)

/-- The numbers of sLSTM cells form an open set. -/
private theorem isOpen_freeSlstm_dom (W : Matrix d (Gate × n) ℝ) (K : Matrix n ρ ℝ) :
    IsOpen (freeSlstm W K).dom := by
  simp only [freeSlstm, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply _)

/-- sLSTM cells have what the proof of Lemma 7 uses. -/
private noncomputable def freeSlstm_tame [DecidableEq ρ] {W : Matrix d (Gate × n) ℝ}
    (hWi : ∀ l j, W l (.i, j) = 0)
    (hW : ∀ g, g ≠ .i → (W.submatrix id fun j => (g, j)).rank = Fintype.card d) {K : Matrix n ρ ℝ}
    (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) {P : Matrix n d ℝ} (hrow : ∀ j, P j ≠ 0)
    {χ : Normalization} (hχ : χ.Pos) : (freeSlstm W K).Tame P χ where
  good := nonzero n
  isOpen_good := isOpen_nonzero
  isOpen_dom := isOpen_freeSlstm_dom W K
  continuousOn_out := continuousOn_freeSlstm_out W K
  continuousOn_move w' := by
    simp only [freeSlstm_move]
    refine continuousOn_slstmMotion continuous_snd ?_ fun x hx j => ?_
    · exact continuousOn_moveArg W _ _ _ K continuous_fst.fst continuous_fst.snd
        (ContinuousOn.comp (g := (freeSlstm W K).out) (t := (freeSlstm W K).dom)
          (continuousOn_freeSlstm_out W K) continuous_snd.continuousOn fun x hx => hx.2)
    · have h1 : -1 < x.2 (1, .f, j) := hx.2 j
      exact (by linarith : 0 < x.2 (1, .f, j) + 1).ne'
  g₀ := .o
  push := scalePush fun ς => Matrix.of fun t j => slstmContent ς t j
  push_zero ς := Matrix.ext fun t j => zero_div _
  continuous_push := continuous_scalePush _
  continuousAt_push ς hς h := continuousAt_scalePush
    (fun t j => (continuousOn_slstmContent W K t j).continuousAt
      ((isOpen_freeSlstm_dom W K).mem_nhds hς)) fun t j h0 =>
        h t j (by rw [freeSlstm_out]; exact mul_eq_zero_of_right _ h0)
  out_push ς _ h k e := by
    have h1 : ∀ w t j, slstmContent (ς + FreeCells.gateMove (n := n) SGate.o w) t j
        = slstmContent ς t j := by
      intro w t j
      fin_cases t <;> simp [slstmContent, FreeCells.gateMove]
    have h2 : ∀ w t j, (ς + FreeCells.gateMove (n := n) SGate.o w) (t, .o, j)
        = ς (t, .o, j) + w t j := fun w t j => by simp [FreeCells.gateMove]
    refine Matrix.ext fun t j => ?_
    have h3 : slstmContent ς t j ≠ 0 := fun h0 =>
      h t j (by rw [freeSlstm_out]; exact mul_eq_zero_of_right _ h0)
    rw [Matrix.add_apply, freeSlstm_out, freeSlstm_out, h1, h1, h2, h2]
    show (ς (t, .o, j) + (k t j + e t j / slstmContent ς t j)) * _ = _
    linear_combination div_mul_cancel₀ (e t j) h3
  onto M _ := by
    refine ⟨fun i => match i.2.1 with
      | .f => 0
      | .o => M i.1 i.2.2
      | .z => 1, fun j => neg_one_lt_zero, Matrix.ext fun t j => ?_⟩
    rw [freeSlstm_out]
    fin_cases t <;> simp [slstmContent]
  large := nonzero_large
  rigid Z w' h := freeSlstm_rigid hWi hW hK hrow hχ Z w' h
  bias a := (0, 0, a ᵥ* W)
  move_shift a v ς v' w' := by
    let β : (slstm : Cells d n ρ).Wt := (0, 0, a ᵥ* W)
    have h1 : w' + β = (w'.1, w'.2.1, w'.2.2 + a ᵥ* W) :=
      Prod.ext (add_zero w'.1) (Prod.ext (add_zero w'.2.1) rfl)
    show _ = (freeSlstm W K).move v ς v' (w' + β)
    rw [h1, freeSlstm_move, moveArg_shift]
    exact (freeSlstm_move W K v v' ς (w'.1, w'.2.1, w'.2.2 + a ᵥ* W)).symm
  follow_eq Z a := by
    refine Prod.ext (sub_zero (-(Z * W))).symm (Prod.ext (sub_zero (0 : Matrix ρ (Gate × n) ℝ)).symm
      ?_)
    show -(a ᵥ* W) = -((0 : d → ℝ) ᵥ* W) - a ᵥ* W
    rw [zero_vecMul, neg_zero, zero_sub]
  still Z w' h v ς hς := by
    have h1 : w'.1 = -(Z * W) := sub_eq_zero.1 h.1
    have h2 : w'.2.1 = 0 := sub_eq_zero.1 h.2.1
    have h3 : ∀ g j, g ≠ .i → w'.2.2 (g, j) = 0 := fun g j hg => by
      have h4 : w'.2.2 (g, j) - -((0 : d → ℝ) ᵥ* W) (g, j) = 0 := h.2.2 g j hg
      rwa [zero_vecMul, Pi.zero_apply, neg_zero, sub_zero] at h4
    rw [freeSlstm_move, h1, h2, moveArg_follow]
    refine Matrix.ext fun t j => ?_
    have h5 : -1 < ς (1, .f, j) := hς j
    have h6 : ς (1, .f, j) + 1 ≠ 0 := (by linarith : 0 < ς (1, .f, j) + 1).ne'
    rw [Matrix.zero_apply]
    fin_cases t
    · simp only [slstmMotion, slstmFirst, Matrix.of_apply, Fin.zero_eta, ite_true,
        h3 .o j (by decide), h3 .z j (by decide)]
      ring
    · simp only [slstmMotion, slstmSecond, Matrix.of_apply, Fin.mk_one, one_ne_zero, ite_false,
        h3 .o j (by decide), h3 .z j (by decide), h3 .f j (by decide)]
      field_simp
      ring

/-! ### GRU cells -/

/-- The motion of the arguments of the gates of GRU cells at the token `t`, without what is read
back: `v̇_t W + v_t Ẇ + ḃ`. -/
private def gruArg (W W' : Matrix d (GruGate × n) ℝ) (b' : GruGate × n → ℝ)
    (v v' : Matrix (Fin 2) d ℝ) (t : Fin 2) : GruGate × n → ℝ :=
  v' t ᵥ* W + v t ᵥ* W' + b'

/-- The motion of the first outputs of GRU cells. -/
private def gruMu (ς : Fin 2 × GruGate × n → ℝ) (e : Fin 2 → GruGate × n → ℝ) (j : n) : ℝ :=
  ς (0, .u, j) * (1 - ς (0, .u, j)) * e 0 (.u, j) * ς (0, .z, j)
    + ς (0, .u, j) * ((1 - ς (0, .z, j) ^ 2) * e 0 (.z, j))

/-- The motion of the arguments of `u` and `q` at the second token, after the outputs `m`. -/
private def gruGate (e : Fin 2 → GruGate × n → ℝ) (R' : Matrix n (GruGate × n) ℝ) (m : n → ℝ)
    (i : GruGate × n) : ℝ :=
  e 1 i + (m ᵥ* R') i

/-- The motion of the argument of the new content at the second token, after the outputs `m` with
the motion `μ`, where the gates `q` are `q`. -/
private def gruNew (Rz : Matrix n n ℝ) (e : Fin 2 → GruGate × n → ℝ)
    (R' : Matrix n (GruGate × n) ℝ) (m μ q : n → ℝ) (j : n) : ℝ :=
  e 1 (.z, j) + ((fun l => q l * m l) ᵥ* R') (.z, j)
    + ((fun l => q l * (1 - q l) * gruGate e R' m (.q, l) * m l + q l * μ l) ᵥ* Rz) j

/-- The motion of GRU cells as a function of the motion of the arguments. -/
private def gruMotion (Rz : Matrix n n ℝ) (ς : Fin 2 × GruGate × n → ℝ)
    (e : Fin 2 → GruGate × n → ℝ) (R' : Matrix n (GruGate × n) ℝ) (m : n → ℝ) :
    Matrix (Fin 2) n ℝ :=
  Matrix.of fun t j => if t = 0 then gruMu ς e j
    else -(ς (1, .u, j) * (1 - ς (1, .u, j)) * gruGate e R' m (.u, j)) * m j
      + (1 - ς (1, .u, j)) * gruMu ς e j
      + ς (1, .u, j) * (1 - ς (1, .u, j)) * gruGate e R' m (.u, j) * ς (1, .z, j)
      + ς (1, .u, j) * ((1 - ς (1, .z, j) ^ 2)
        * gruNew Rz e R' m (gruMu ς e) (fun l => ς (1, .q, l)) j)

/-- The first outputs of GRU cells. -/
private theorem freeGru_out_zero (W : Matrix d (GruGate × n) ℝ) (Rz : Matrix n n ℝ)
    (ς : Fin 2 × GruGate × n → ℝ) (j : n) :
    (freeGru W Rz).out ς 0 j = ς (0, .u, j) * ς (0, .z, j) := rfl

/-- The second outputs of GRU cells. -/
private theorem freeGru_out_one (W : Matrix d (GruGate × n) ℝ) (Rz : Matrix n n ℝ)
    (ς : Fin 2 × GruGate × n → ℝ) (j : n) :
    (freeGru W Rz).out ς 1 j = (1 - ς (1, .u, j)) * (ς (0, .u, j) * ς (0, .z, j))
      + ς (1, .u, j) * ς (1, .z, j) := rfl

/-- The motion of GRU cells. -/
private theorem freeGru_move (W : Matrix d (GruGate × n) ℝ) (Rz : Matrix n n ℝ)
    (v v' : Matrix (Fin 2) d ℝ) (ς : Fin 2 × GruGate × n → ℝ) (w' : (gru : Cells d n n).Wt) :
    (freeGru W Rz).move v ς v' w'
      = gruMotion Rz ς (gruArg W w'.1 w'.2.2 v v') w'.2.1 ((freeGru W Rz).out ς 0) := by
  refine Matrix.ext fun t j => ?_
  fin_cases t <;> rfl

/-- **The second token of one GRU cell:** if the motion of the output is the same for all numbers
`u` and `z = m + m/u`, which give the output `2 m`, the arguments of `u` and `z` stand still. -/
private theorem gru_token_rigid {m a b D : ℝ} (hm : m ≠ 0)
    (h : ∀ u : ℝ, u ≠ 0 → (1 - u) * m * a + u * ((1 - (m + m / u) ^ 2) * b) = D) :
    a = 0 ∧ b = 0 := by
  have e1 := h 1 one_ne_zero
  have e2 := h (-1) (neg_ne_zero.2 one_ne_zero)
  have e3 := h 2 two_ne_zero
  have hb : b = 0 := (mul_eq_zero.1 (show m ^ 2 * b = 0 by
    linear_combination (1 / 3) * e2 - e1 + (2 / 3) * e3)).resolve_left (pow_ne_zero 2 hm)
  rw [hb] at e1 e2
  exact ⟨(mul_eq_zero.1 (show m * a = 0 by
    linear_combination (1 / 2) * e2 - (1 / 2) * e1)).resolve_left hm, hb⟩

/-- The outputs of GRU cells at which no denominator of the proof vanishes. -/
private def gruGood (n : Type) : Set (Matrix (Fin 2) n ℝ) :=
  {M | ∀ j, M 0 j ≠ 0 ∧ M 1 j - M 0 j ≠ 0}

/-- **Lemma 7 for GRU cells,** the algebra for `a = 0`. -/
private theorem freeGru_rigid [DecidableEq n] {W : Matrix d (GruGate × n) ℝ}
    (hW : ∀ g, (W.submatrix id fun j => (g, j)).rank = Fintype.card d) {Rz : Matrix n n ℝ}
    (hR : ∀ j, Rz j ≠ 0) {χ : Normalization} (hχ : χ.Pos) (Z : Matrix d d ℝ)
    (w' : (gru : Cells d n n).Wt)
    (h : ∀ h, ∀ ς ς' : Fin 2 × GruGate × n → ℝ, (freeGru W Rz).out ς ∈ gruGood n →
      (freeGru W Rz).out ς = (freeGru W Rz).out ς' →
      (freeGru W Rz).move (χ.map h) ς (LinearHybrid.tangent χ Z (χ.map h)) w'
        = (freeGru W Rz).move (χ.map h) ς' (LinearHybrid.tangent χ Z (χ.map h)) w') :
    Z ∈ χ.lie d ∧ w' - (freeGru W Rz).follow Z 0 ∈ (freeGru W Rz).silent := by
  -- the motion of the arguments at the hidden state `u`
  let E : Matrix (Fin 2) d ℝ → Fin 2 → GruGate × n → ℝ := fun u =>
    gruArg W w'.1 w'.2.2 (χ.map u) (LinearHybrid.tangent χ Z (χ.map u))
  -- numbers with the outputs `m` and `2 m`
  let N : (n → ℝ) → (u₁ z₁ u z q : n → ℝ) → Fin 2 × GruGate × n → ℝ := fun _ u₁ z₁ u z q i =>
    if i.1 = 0 then (match i.2.1 with | .u => u₁ i.2.2 | .q => 0 | .z => z₁ i.2.2)
      else match i.2.1 with | .u => u i.2.2 | .q => q i.2.2 | .z => z i.2.2
  have hN : ∀ m u₁ z₁ u z q : n → ℝ, (∀ k, m k ≠ 0) → (∀ k, u₁ k * z₁ k = m k) →
      (∀ k, (1 - u k) * m k + u k * z k = 2 * m k) →
      (freeGru W Rz).out (N m u₁ z₁ u z q) = Matrix.of (fun t => if t = 0 then m else 2 • m)
        ∧ (freeGru W Rz).out (N m u₁ z₁ u z q) ∈ gruGood n := by
    intro m u₁ z₁ u z q hm h₁ h₂
    have h3 : ∀ k, (freeGru W Rz).out (N m u₁ z₁ u z q) 0 k = m k := h₁
    have h4 : ∀ k, (freeGru W Rz).out (N m u₁ z₁ u z q) 1 k = 2 * m k := fun k => by
      rw [freeGru_out_one]
      show (1 - u k) * (u₁ k * z₁ k) + u k * z k = _
      rw [h₁, h₂]
    refine ⟨Matrix.ext fun t k => ?_, fun k => ?_⟩
    · fin_cases t
      · exact h3 k
      · refine (h4 k).trans ?_
        show 2 * m k = (2 • m) k
        rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    · rw [h3, h4]
      exact ⟨hm k, by
        have h5 : 2 * m k - m k = m k := by ring
        rw [h5]
        exact hm k⟩
  have hmove : ∀ u (m u₁ z₁ u₂ z q u₁' z₁' u' z' q' : n → ℝ), (∀ k, m k ≠ 0) →
      (∀ k, u₁ k * z₁ k = m k) → (∀ k, (1 - u₂ k) * m k + u₂ k * z k = 2 * m k) →
      (∀ k, u₁' k * z₁' k = m k) → (∀ k, (1 - u' k) * m k + u' k * z' k = 2 * m k) →
      gruMotion Rz (N m u₁ z₁ u₂ z q) (E u) w'.2.1 m
        = gruMotion Rz (N m u₁' z₁' u' z' q') (E u) w'.2.1 m := by
    intro u m u₁ z₁ u₂ z q u₁' z₁' u' z' q' hm a1 a2 a3 a4
    obtain ⟨b1, b2⟩ := hN m u₁ z₁ u₂ z q hm a1 a2
    obtain ⟨b3, -⟩ := hN m u₁' z₁' u' z' q' hm a3 a4
    have h1 := h u _ _ b2 (b1.trans b3.symm)
    rw [freeGru_move, freeGru_move, b1, b3] at h1
    exact h1
  -- the first token
  have first : ∀ u j, E u 0 (.u, j) = 0 ∧ E u 0 (.z, j) = 0 := by
    intro u j
    refine slstm_token_rigid (M := 1) (D := 1 * (1 - 1) * E u 0 (.u, j) * 1
      + 1 * ((1 - 1 ^ 2) * E u 0 (.z, j))) one_ne_zero fun x hx => ?_
    have h1 := hmove u 1 (fun k => if k = j then 1 / x else 1) (fun k => if k = j then x else 1)
      1 2 0 1 1 1 2 0 (fun _ => one_ne_zero)
      (fun k => by
        by_cases hk : k = j <;> simp [hk, hx]) (fun k => by simp) (fun k => by simp)
      (fun k => by simp)
    have h2 := congrFun (congrFun h1 0) j
    have h3 : ∀ u₁ z₁ u₂ z q : n → ℝ, gruMotion Rz (N 1 u₁ z₁ u₂ z q) (E u) w'.2.1 1 0 j
        = u₁ j * (1 - u₁ j) * E u 0 (.u, j) * z₁ j
          + u₁ j * ((1 - z₁ j ^ 2) * E u 0 (.z, j)) := fun _ _ _ _ _ => rfl
    have h4 := (h3 (fun k => if k = j then 1 / x else 1) (fun k => if k = j then x else 1)
      1 2 0).symm.trans (h2.trans (h3 1 1 1 2 0))
    simpa only [ite_true, Pi.one_apply] using h4
  have hmu : ∀ u ς, gruMu ς (E u) = 0 := fun u ς => funext fun j => by
    rw [gruMu, (first u j).1, (first u j).2, mul_zero, zero_mul, mul_zero, mul_zero, add_zero]
    rfl
  -- the second token, for any numbers `q`
  have second : ∀ u (m : n → ℝ), (∀ k, m k ≠ 0) → ∀ (q : n → ℝ) j,
      gruGate (E u) w'.2.1 m (.u, j) = 0 ∧ gruNew Rz (E u) w'.2.1 m 0 q j = 0 := by
    intro u m hm q j
    have h3 : ∀ u₂ z : n → ℝ, gruMotion Rz (N m 1 m u₂ z q) (E u) w'.2.1 m 1 j
        = -(u₂ j * (1 - u₂ j) * gruGate (E u) w'.2.1 m (.u, j)) * m j + (1 - u₂ j) * 0
          + u₂ j * (1 - u₂ j) * gruGate (E u) w'.2.1 m (.u, j) * z j
          + u₂ j * ((1 - z j ^ 2) * gruNew Rz (E u) w'.2.1 m 0 q j) := fun u₂ z => by
      have h4 : gruMotion Rz (N m 1 m u₂ z q) (E u) w'.2.1 m 1 j
        = -(u₂ j * (1 - u₂ j) * gruGate (E u) w'.2.1 m (.u, j)) * m j
          + (1 - u₂ j) * gruMu (N m 1 m u₂ z q) (E u) j
          + u₂ j * (1 - u₂ j) * gruGate (E u) w'.2.1 m (.u, j) * z j
          + u₂ j * ((1 - z j ^ 2)
            * gruNew Rz (E u) w'.2.1 m (gruMu (N m 1 m u₂ z q) (E u)) q j) := rfl
      rw [h4, hmu]
      rfl
    refine gru_token_rigid (m := m j) (D := gruMotion Rz (N m 1 m 1 (2 • m) q) (E u) w'.2.1 m 1 j)
      (hm j) fun x hx => ?_
    have h1 := hmove u m 1 m (fun k => if k = j then x else 1)
      (fun k => if k = j then m j + m j / x else 2 * m k) q 1 m 1 (2 • m) q hm
      (fun k => by simp)
      (fun k => by
        by_cases hk : k = j
        · subst hk
          simp only [ite_true]
          field_simp
          ring
        · simp [hk]) (fun k => by simp) (fun k => by simp)
    have h2 := congrFun (congrFun h1 1) j
    refine Eq.trans ?_ ((h3 (fun k => if k = j then x else 1)
      fun k => if k = j then m j + m j / x else 2 * m k).symm.trans h2)
    simp only [ite_true]
    field_simp
    ring
  -- the recurrent weights of the new content
  have hz0 : ∀ u j, E u 1 (.z, j) = 0 := fun u j => by
    have h1 := (second u 1 (fun _ => one_ne_zero) 0 j).2
    have h0 : (fun _ => 0 : n → ℝ) = 0 := rfl
    simpa only [gruNew, Pi.zero_apply, zero_mul, add_zero, h0, zero_vecMul] using h1
  have hsingle : ∀ u (m : n → ℝ), (∀ k, m k ≠ 0) → ∀ (k j : n) (s : ℝ),
      s * m k * w'.2.1 k (.z, j)
        + s * (1 - s) * gruGate (E u) w'.2.1 m (.q, k) * m k * Rz k j = 0 := by
    intro u m hm k j s
    have h1 := (second u m hm (fun l => if l = k then s else 0) j).2
    rw [gruNew, hz0, zero_add] at h1
    simpa only [vecMul, dotProduct, Pi.zero_apply, mul_zero, add_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h1
  have hRz : ∀ k j, w'.2.1 k (.z, j) = 0 := fun k j => by
    have h1 := hsingle 0 1 (fun _ => one_ne_zero) k j 1
    rw [Pi.one_apply] at h1
    linear_combination h1
  have hq : ∀ u (m : n → ℝ), (∀ k, m k ≠ 0) → ∀ k, gruGate (E u) w'.2.1 m (.q, k) = 0 := by
    intro u m hm k
    obtain ⟨j, hj⟩ : ∃ j, Rz k j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hR k (funext hall)
    have h1 := hsingle u m hm k j 2
    rw [hRz] at h1
    exact (mul_eq_zero.1 (show (m k * Rz k j) * gruGate (E u) w'.2.1 m (.q, k) = 0 by
      linear_combination (-1 / 2) * h1)).resolve_left (mul_ne_zero (hm k) hj)
  -- from the arguments to the weights
  have harg : ∀ u m i, moveArg W w'.1 w'.2.1 w'.2.2 (1 : Matrix n n ℝ) (χ.map u)
      (LinearHybrid.tangent χ Z (χ.map u)) m 1 i = gruGate (E u) w'.2.1 m i := fun u m i => by
    simp only [moveArg, one_ne_zero, ite_false, vecMul_one]
    rfl
  have hone : ∃ K' : Matrix n n ℝ, K' * (1 : Matrix n n ℝ) = 1 := ⟨1, Matrix.mul_one 1⟩
  have gu := fun j => gate_rigid hχ hone (j := ((.u, j) : GruGate × n)) fun u m hm =>
    (harg u m _).trans (second u m hm 0 j).1
  have gq := fun j => gate_rigid hχ hone (j := ((.q, j) : GruGate × n)) fun u m hm =>
    (harg u m _).trans (hq u m hm j)
  have gz := fun j => column_rigid hχ 0 (Z := Z) (w := fun l => W l (.z, j))
    (w' := fun l => w'.1 l (.z, j)) (β := w'.2.2 (.z, j)) fun u => (first u j).2
  have hZ : Z ∈ χ.lie d := mem_lie_of_rank (hW .u) fun j => (gu j).2.2.2
  refine ⟨hZ, ?_⟩
  have hw : w' = (freeGru W Rz).follow Z 0 := by
    refine Prod.ext (Matrix.ext fun l i => ?_) (Prod.ext (Matrix.ext fun l i => ?_)
      (funext fun i => ?_))
    · obtain ⟨g, j⟩ := i
      cases g
      · exact (gu j).2.1 l
      · exact (gq j).2.1 l
      · exact congrFun (gz j).2.1 l
    · obtain ⟨g, j⟩ := i
      cases g
      · exact (gu j).2.2.1 l
      · exact (gq j).2.2.1 l
      · exact hRz l j
    · have h1 : w'.2.2 i = 0 := by
        obtain ⟨g, j⟩ := i
        cases g
        · exact (gu j).1
        · exact (gq j).1
        · exact (gz j).1
      refine h1.trans ?_
      show 0 = -((0 : d → ℝ) ᵥ* W) i
      rw [zero_vecMul, Pi.zero_apply, neg_zero]
  rw [← hw, sub_self]
  exact zero_mem _

/-- The motion of GRU cells is continuous in the numbers, the motion of the arguments and the first
outputs. -/
private theorem continuous_gruMotion {X : Type} [TopologicalSpace X] (Rz : Matrix n n ℝ)
    (R' : Matrix n (GruGate × n) ℝ) {ς : X → Fin 2 × GruGate × n → ℝ} (hς : Continuous ς)
    {e : X → Fin 2 → GruGate × n → ℝ} (he : Continuous e) {m : X → n → ℝ} (hm : Continuous m) :
    Continuous fun x => gruMotion Rz (ς x) (e x) R' (m x) := by
  have h1 : ∀ i, Continuous fun x => ς x i := fun i => (continuous_apply i).comp hς
  have h2 : ∀ t i, Continuous fun x => e x t i := fun t i =>
    (continuous_apply i).comp ((continuous_apply t).comp he)
  have h3 : ∀ j, Continuous fun x => m x j := fun j => (continuous_apply j).comp hm
  -- a row times a fixed matrix
  have hv : ∀ {J : Type} (B : Matrix n J ℝ) {r : X → n → ℝ}, (∀ l, Continuous fun x => r x l) →
      ∀ i, Continuous fun x => (r x ᵥ* B) i := fun B r hr i =>
    continuous_finsetSum _ fun l _ => (hr l).mul continuous_const
  have hmu : ∀ j, Continuous fun x => gruMu (ς x) (e x) j := fun j =>
    ((((h1 _).mul (continuous_const.sub (h1 _))).mul (h2 _ _)).mul (h1 _)).add
      ((h1 _).mul ((continuous_const.sub ((h1 _).pow 2)).mul (h2 _ _)))
  have hg : ∀ i, Continuous fun x => gruGate (e x) R' (m x) i := fun i =>
    (h2 _ _).add (hv R' h3 i)
  have hz : ∀ j, Continuous fun x => gruNew Rz (e x) R' (m x) (gruMu (ς x) (e x))
      (fun l => ς x (1, .q, l)) j := fun j =>
    ((h2 _ _).add (hv R' (fun l => (h1 _).mul (h3 l)) _)).add (hv Rz (fun l =>
      ((((h1 _).mul (continuous_const.sub (h1 _))).mul (hg _)).mul (h3 l)).add
        ((h1 _).mul (hmu l))) j)
  refine continuous_pi fun t => continuous_pi fun j => ?_
  by_cases ht : t = 0
  · subst ht
    exact hmu j
  · have h4 : Continuous fun x => ς x (1, .u, j) * (1 - ς x (1, .u, j))
        * gruGate (e x) R' (m x) (.u, j) :=
      ((h1 _).mul (continuous_const.sub (h1 _))).mul (hg _)
    simp only [gruMotion, Matrix.of_apply, ite_eq_right ht]
    exact (((h4.neg.mul (h3 j)).add ((continuous_const.sub (h1 _)).mul (hmu j))).add
      (h4.mul (h1 _))).add ((h1 _).mul ((continuous_const.sub ((h1 _).pow 2)).mul (hz j)))

/-- The outputs of GRU cells are continuous in the numbers. -/
private theorem continuous_freeGru_out (W : Matrix d (GruGate × n) ℝ) (Rz : Matrix n n ℝ) :
    Continuous (freeGru W Rz).out := by
  have h1 : ∀ i, Continuous fun ς : Fin 2 × GruGate × n → ℝ => ς i := continuous_apply
  refine continuous_pi fun t => continuous_pi fun j => ?_
  fin_cases t
  · exact (h1 (0, .u, j)).mul (h1 (0, .z, j))
  · exact ((continuous_const.sub (h1 (1, .u, j))).mul ((h1 (0, .u, j)).mul (h1 (0, .z, j)))).add
      ((h1 (1, .u, j)).mul (h1 (1, .z, j)))

omit [Fintype n] in
/-- The motion of the arguments of GRU cells is continuous in the inputs and their motion. -/
private theorem continuous_gruArg {X : Type} [TopologicalSpace X] (W W' : Matrix d (GruGate × n) ℝ)
    (b' : GruGate × n → ℝ) {v v' : X → Matrix (Fin 2) d ℝ} (hv : Continuous v)
    (hv' : Continuous v') : Continuous fun x => gruArg W W' b' (v x) (v' x) :=
  continuous_pi fun t => ((((continuous_apply t).comp hv').matrix_vecMul continuous_const).add
    (((continuous_apply t).comp hv).matrix_vecMul continuous_const)).add continuous_const

omit [Fintype n] in
/-- Where the outputs are good, the gates `u` are not zero. -/
private theorem gru_gate_ne {W : Matrix d (GruGate × n) ℝ} [Fintype n] {Rz : Matrix n n ℝ}
    {ς : Fin 2 × GruGate × n → ℝ} (h : (freeGru W Rz).out ς ∈ gruGood n) (t : Fin 2) (j : n) :
    ς (t, .u, j) ≠ 0 := by
  obtain ⟨h1, h2⟩ := h j
  rw [freeGru_out_zero] at h1 h2
  rw [freeGru_out_one] at h2
  intro h0
  fin_cases t
  · have h3 : ς (0, .u, j) = 0 := h0
    exact h1 (by rw [h3, zero_mul])
  · have h3 : ς (1, .u, j) = 0 := h0
    exact h2 (by rw [h3]; ring)

/-- The shift of the new contents that moves the outputs of GRU cells by `e`. -/
private noncomputable def gruPush (ς : Fin 2 × GruGate × n → ℝ) (e : Matrix (Fin 2) n ℝ) :
    Matrix (Fin 2) n ℝ :=
  Matrix.of fun t j => (if t = 0 then e 0 j else e 1 j - (1 - ς (1, .u, j)) * e 0 j)
    / ς (t, .u, j)

/-- GRU cells have what the proof of Lemma 7 uses, in a plain layer. -/
private noncomputable def freeGru_tame [DecidableEq d] {W : Matrix d (GruGate × d) ℝ}
    (hW : ∀ g, (W.submatrix id fun j => (g, j)).rank = Fintype.card d) {Rz : Matrix d d ℝ}
    (hR : ∀ j, Rz j ≠ 0) {χ : Normalization} (hχ : χ.Pos) :
    (freeGru W Rz).Tame (1 : Matrix d d ℝ) χ where
  good := gruGood d
  isOpen_good := by
    simp only [gruGood, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_ne_fun (by fun_prop) continuous_const).inter
      (isOpen_ne_fun (by fun_prop) continuous_const)
  isOpen_dom := isOpen_univ
  continuousOn_out := (continuous_freeGru_out W Rz).continuousOn
  continuousOn_move w' := by
    simp only [freeGru_move]
    exact (continuous_gruMotion Rz _ continuous_snd (continuous_gruArg W _ _ continuous_fst.fst
      continuous_fst.snd) ((continuous_apply 0).comp
        ((continuous_freeGru_out W Rz).comp continuous_snd))).continuousOn
  g₀ := .z
  push := gruPush
  push_zero ς := Matrix.ext fun t j => by
    show (if t = 0 then (0 : ℝ) else 0 - (1 - ς (1, .u, j)) * 0) / _ = 0
    rw [mul_zero, sub_zero, ite_self, zero_div]
  continuous_push ς := by
    refine continuous_pi fun t => continuous_pi fun j => Continuous.div_const ?_ _
    have h1 : ∀ t, Continuous fun e : Matrix (Fin 2) d ℝ => e t j := fun t =>
      (continuous_apply j).comp (continuous_apply t)
    fin_cases t
    · exact h1 0
    · exact (h1 1).sub (continuous_const.mul (h1 0))
  continuousAt_push ς _ h := by
    refine continuousAt_pi.2 fun t => continuousAt_pi.2 fun j => ContinuousAt.div
      (Continuous.continuousAt ?_)
      (((continuous_apply _).comp continuous_fst).continuousAt) (gru_gate_ne h t j)
    have h1 : ∀ t, Continuous fun p : (Fin 2 × GruGate × d → ℝ) × Matrix (Fin 2) d ℝ =>
        p.2 t j := fun t =>
      (continuous_apply j).comp ((continuous_apply t).comp continuous_snd)
    fin_cases t
    · exact h1 0
    · exact (h1 1).sub ((continuous_const.sub ((continuous_apply _).comp continuous_fst)).mul
        (h1 0))
  out_push ς _ h k e := by
    have hu : ∀ w t j, (ς + FreeCells.gateMove (n := d) GruGate.z w) (t, .u, j) = ς (t, .u, j) :=
      fun w t j => by simp [FreeCells.gateMove]
    have hz : ∀ w t j, (ς + FreeCells.gateMove (n := d) GruGate.z w) (t, .z, j)
        = ς (t, .z, j) + w t j := fun w t j => by simp [FreeCells.gateMove]
    have h0 : ∀ j, (k + gruPush ς e) 0 j = k 0 j + e 0 j / ς (0, .u, j) := fun j => rfl
    have h1 : ∀ j, (k + gruPush ς e) 1 j
      = k 1 j + (e 1 j - (1 - ς (1, .u, j)) * e 0 j) / ς (1, .u, j) := fun j => rfl
    refine Matrix.ext fun t j => ?_
    have h2 := gru_gate_ne h 0 j
    have h3 := gru_gate_ne h 1 j
    rw [Matrix.add_apply]
    fin_cases t
    · show (freeGru W Rz).out _ 0 j = (freeGru W Rz).out _ 0 j + e 0 j
      rw [freeGru_out_zero, freeGru_out_zero, hu, hu, hz, hz, h0]
      field_simp
      ring
    · show (freeGru W Rz).out _ 1 j = (freeGru W Rz).out _ 1 j + e 1 j
      rw [freeGru_out_one, freeGru_out_one]
      simp only [hu, hz, h0, h1]
      field_simp
      ring
  onto M _ := by
    refine ⟨fun i => match i.2.1 with
      | .u => 1
      | .q => 0
      | .z => M i.1 i.2.2, Set.mem_univ _, Matrix.ext fun t j => ?_⟩
    fin_cases t
    · exact one_mul _
    · show (1 - 1) * (1 * M 0 j) + 1 * M 1 j = M 1 j
      ring
  large k := by
    obtain ⟨c, hc, hk⟩ := exists_large k
    refine ⟨Matrix.of fun t _ => if t = 0 then c else 3 * c, fun j => ⟨hc.ne', ?_⟩, fun j => ?_⟩
    · show 3 * c - c ≠ 0
      linarith
    · have h1 := abs_lt.1 (hk 0 j)
      have h2 := abs_lt.1 (hk 1 j)
      show c + k 0 j ≠ 0 ∧ 3 * c + k 1 j - (c + k 0 j) ≠ 0
      exact ⟨(by linarith : 0 < c + k 0 j).ne',
        (by linarith : 0 < 3 * c + k 1 j - (c + k 0 j)).ne'⟩
  rigid Z w' h := freeGru_rigid hW hR hχ Z w' fun u ς ς' h1 h2 => by
    have h3 := h u ς (Set.mem_univ _) ς' (Set.mem_univ _) h1 h2
    rwa [Matrix.mul_one, Matrix.mul_one] at h3
  bias a := (0, 0, a ᵥ* W)
  move_shift a v ς v' w' := by
    let β : (gru : Cells d d d).Wt := (0, 0, a ᵥ* W)
    have h1 : w' + β = (w'.1, w'.2.1, w'.2.2 + a ᵥ* W) :=
      Prod.ext (add_zero w'.1) (Prod.ext (add_zero w'.2.1) rfl)
    have h2 : gruArg W w'.1 w'.2.2 v (v' + Matrix.of fun _ => a)
        = gruArg W w'.1 (w'.2.2 + a ᵥ* W) v v' := by
      have h3 : ∀ t, (v' + Matrix.of fun _ => a : Matrix (Fin 2) d ℝ) t = v' t + a := fun _ => rfl
      funext t
      simp only [gruArg, h3, add_vecMul]
      abel
    show _ = (freeGru W Rz).move v ς v' (w' + β)
    rw [h1, freeGru_move, h2]
    exact (freeGru_move W Rz v v' ς (w'.1, w'.2.1, w'.2.2 + a ᵥ* W)).symm
  follow_eq Z a := by
    refine Prod.ext (sub_zero (-(Z * W))).symm (Prod.ext
      (sub_zero (0 : Matrix d (GruGate × d) ℝ)).symm ?_)
    show -(a ᵥ* W) = -((0 : d → ℝ) ᵥ* W) - a ᵥ* W
    rw [zero_vecMul, neg_zero, zero_sub]
  still Z w' h v ς _ := by
    have h0 : w' = (freeGru W Rz).follow Z 0 := sub_eq_zero.1 h
    have h1 : w'.1 = -(Z * W) := congrArg (fun w => w.1) h0
    have h2 : w'.2.1 = 0 := congrArg (fun w => w.2.1) h0
    have h3 : w'.2.2 = 0 := (congrArg (fun w => w.2.2) h0).trans (by
      show -((0 : d → ℝ) ᵥ* W) = 0
      rw [zero_vecMul, neg_zero])
    have h4 : gruArg W (-(Z * W)) 0 v (v * Z) = 0 := by
      have h5 : ∀ t, (v * Z) t = v t ᵥ* Z := fun _ => rfl
      funext t
      simp only [gruArg, h5, vecMul_vecMul, vecMul_neg, add_zero, add_neg_cancel]
      rfl
    have h6 : (fun _ => 0 : d → ℝ) = 0 := rfl
    have h7 : gruMu ς (0 : Fin 2 → GruGate × d → ℝ) = 0 := funext fun j => by
      simp only [gruMu, Pi.zero_apply, mul_zero, zero_mul, add_zero]
    rw [freeGru_move, h1, h2, h3, h4]
    refine Matrix.ext fun t j => ?_
    simp only [gruMotion, gruNew, gruGate, h7, Matrix.of_apply, Pi.zero_apply, vecMul_zero,
      mul_zero, zero_mul, add_zero, neg_zero, h6, zero_vecMul, ite_self, Matrix.zero_apply]

/-! ### Lemma 7 for the three kinds of cells -/

/-- **Lemma 7 for LSTM layers,** plain or projected, with or without peephole weights. The matrix
`P` has rank `d` and no zero row, the rows `m K` fill their space, and the matrices `W_g` have rank
`d`. The skip `A` is any matrix. -/
theorem lstm_oneLayer [DecidableEq d] [DecidableEq ρ] {p : Slot (Peep × n → ℝ)}
    {W : Matrix d (Gate × n) ℝ}
    (hW : ∀ g, (W.submatrix id fun j => (g, j)).rank = Fintype.card d) {K : Matrix n ρ ℝ}
    (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) {P : Matrix n d ℝ} (hP : P.rank = Fintype.card d)
    (hrow : ∀ j, P j ≠ 0) (A : Matrix d d ℝ) {χ : Normalization} (hχ : χ.Pos)
    (ν : Measure (Matrix (Fin 2) d ℝ × (Fin 2 × Gate × n → ℝ))) [ν.IsAddHaarMeasure] :
    (freeLstm p W K).OneLayer P A χ ν := by
  classical
  exact (freeLstm_tame hW hK hrow hχ).oneLayer hχ hP A ν

/-- **Lemma 7 for GRU layers.** The matrix `R_z` has no zero row, and the matrices `W_g` have rank
`d`. The skip `A` is any matrix. -/
theorem gru_oneLayer [DecidableEq d] {W : Matrix d (GruGate × d) ℝ}
    (hW : ∀ g, (W.submatrix id fun j => (g, j)).rank = Fintype.card d) {Rz : Matrix d d ℝ}
    (hR : ∀ j, Rz j ≠ 0) (A : Matrix d d ℝ) {χ : Normalization} (hχ : χ.Pos)
    (ν : Measure (Matrix (Fin 2) d ℝ × (Fin 2 × GruGate × d → ℝ))) [ν.IsAddHaarMeasure] :
    (freeGru W Rz).OneLayer 1 A χ ν := by
  exact (freeGru_tame hW hR hχ).oneLayer hχ Matrix.rank_one A ν

/-- **Lemma 7 for sLSTM layers,** plain or projected. The matrix `W_i` is zero, and the matrices
`W_g` for the other gates have rank `d`. The skip `A` is any matrix. -/
theorem slstm_oneLayer [DecidableEq d] [DecidableEq ρ] {W : Matrix d (Gate × n) ℝ}
    (hWi : ∀ l j, W l (.i, j) = 0)
    (hW : ∀ g, g ≠ .i → (W.submatrix id fun j => (g, j)).rank = Fintype.card d)
    {K : Matrix n ρ ℝ} (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) {P : Matrix n d ℝ}
    (hP : P.rank = Fintype.card d) (hrow : ∀ j, P j ≠ 0) (A : Matrix d d ℝ) {χ : Normalization}
    (hχ : χ.Pos) (ν : Measure (Matrix (Fin 2) d ℝ × (Fin 2 × SGate × n → ℝ)))
    [ν.IsAddHaarMeasure] : (freeSlstm W K).OneLayer P A χ ν := by
  classical
  exact (freeSlstm_tame hWi hW hK hrow hχ).oneLayer hχ hP A ν

omit [Fintype n] [Fintype ρ] in
/-- **"In particular `Z' = 0` for a plain layer and `Z' = Z` for an identity skip."** In a plain
layer `P = I` and `Ṗ = 0`, and an identity skip has `A = I` and `Ȧ = 0`. -/
theorem oneLayer_next [DecidableEq d] (Z Z' : Matrix d d ℝ) :
    ((1 : Matrix d d ℝ) * Z' = 0 → Z' = 0) ∧ ((1 : Matrix d d ℝ) * Z' = Z * 1 + 0 → Z' = Z) := by
  rw [Matrix.one_mul, Matrix.mul_one, add_zero]
  exact ⟨id, id⟩

end LSTM
