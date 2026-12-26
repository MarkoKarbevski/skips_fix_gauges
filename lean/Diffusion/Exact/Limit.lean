import Diffusion.Exact.Directions

/-!
# Theorem 5: small writes

Paper, Appendix B.5, "Small writes and free variables": "Multiply the matrices `W_write` of all
layers after the first attention layer by a number `δ`, and divide by `δ` the columns of the
Jacobian at the matrices `W_read` and gains of these layers and at the columns of the pathway
matrices that give `s'` and `g'`. This does not change its rank. As `δ → 0` the Jacobian on a batch
converges […]. In the limit, a direction is in the kernel if and only if, at all inputs, (equation)
Here `ḣ` is the derivative of `h`, and `Λ̇` is the derivative of the sum of the outputs of all later
layers, read at the hidden states after the first layer, along the direction at their own matrices
and, for MLP layers, at the columns of the pathway matrices that give `s'` and `g'`. In the limit
the entries of the direction at `A` and `B` do not enter `Λ̇`."

* `role`, `small`, `smallDir`: the three roles of the weights, and the rescaled weights and
  directions.
* `Numbers`: attention weights and gate numbers for all layers and tokens.
* `state₁`, `state₁Dir`: the hidden states after the first layer, for given attention weights.
* `limitDir`: the limit of the derivative, for given numbers of all layers. The scores of the block
  `b` move `l b` times as much, and the arguments of its gates `m b` times.
* `tendsto_fderiv_eval`: the limit, at the numbers `realNumbers` of the layers.
* `scaleWts`: "the gains `γ_Q` and the gate columns grow by a factor `λ`, and the rows `a_j` shrink
  by it". `limitDir_scaleWts`, `realNumbers_scaleWts`: the limit at these weights.
-/

namespace Diffusion.Qwen21.Design

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {N : Design} [NeZero N.B]

/-! ### Small writes -/

/-- **The roles of the weights in the limit of small writes.** -/
inductive Role
  /-- the embeddings, the first attention layer, the pathway without `s'` and `g'`, and the readout
  -/
  | first
  /-- what the later layers read through, and the columns of the pathway that give `s'` and `g'` -/
  | read
  /-- what the later layers write through -/
  | write
  deriving DecidableEq

/-- The role of every entry of the weights. -/
def role : N.Entry → Role
  | .WQ b _ _ _ => if b = 0 then .first else .read
  | .WK b _ _ _ => if b = 0 then .first else .read
  | .WV b _ _ _ => if b = 0 then .first else .read
  | .gQ b _ => if b = 0 then .first else .read
  | .gK b _ => if b = 0 then .first else .read
  | .WO b _ _ _ => if b = 0 then .first else .write
  | .gate _ _ _ => .read
  | .value _ _ _ => .read
  | .output _ _ _ => .write
  | .M k _ _ => if k = 2 ∨ k = 3 then .read else .first
  | _ => .first

/-- The weights with small writes: those of the later layers are multiplied by `δ`. -/
noncomputable def small (δ : ℝ) (θ : N.Wts) : N.Wts :=
  fun e => if role e = .write then δ * θ e else θ e

/-- The rescaled direction: the components at the reads of the later layers are divided by `δ`. -/
noncomputable def smallDir (δ : ℝ) (η : N.Wts) : N.Wts :=
  fun e => if role e = .read then δ⁻¹ * η e else η e

/-! ### The limit for given numbers of all layers -/

/-- **The numbers of all layers** for `n` tokens: the attention weight `w.1 b r i q` that the token
`r` gives to the token `q` in the head `i` of the block `b`, and the number `w.2 b r j` of the gate
of the hidden unit `j` in the block `b` at the token `r`. -/
abbrev Numbers (N : Design) (n : ℕ) : Type :=
  (Fin N.B → Fin n → Fin N.H → Fin n → ℝ) × (Fin N.B → Fin n → Fin N.hid → ℝ)

section Limit

variable (θ η : N.Wts) (Λ : Layout) (u : Tokens N Λ.n) (t : ℝ)

/-- **The hidden states after the first attention layer,** for given attention weights `π`. -/
noncomputable def state₁ (π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ) (r : Fin Λ.n) : Fin N.d → ℝ :=
  rows θ Λ u r
    + heads θ 0 (π r) (attRead θ Λ t (rows θ Λ u)) * gates θ 1 (time Λ t r)

/-- Their derivative, if the scores move `l` times as much. -/
noncomputable def state₁Dir (l : ℝ) (π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ) (r : Fin Λ.n) :
    Fin N.d → ℝ :=
  rowsDir θ η Λ u r
    + headsDir θ η 0 (π r)
        (fun i => softmaxDir (π r i) fun q => l * scoreDir θ η Λ 0 i (attRead θ Λ t (rows θ Λ u))
          (attReadDir θ η Λ t (rows θ Λ u) (rowsDir θ η Λ u)) r q)
        (attRead θ Λ t (rows θ Λ u)) (attReadDir θ η Λ t (rows θ Λ u) (rowsDir θ η Λ u))
      * gates θ 1 (time Λ t r)
    + heads θ 0 (π r) (attRead θ Λ t (rows θ Λ u)) * gatesDir θ η 1 (time Λ t r)

/-- **The derivative of the output of a later attention layer** at the fixed hidden states `h`,
along the direction at its own matrices and gains, for given attention weights `π` of the token `r`.
-/
noncomputable def attentionDir (l : ℝ) (b : Fin N.B) (π : Fin N.H → Fin Λ.n → ℝ)
    (h : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) : Fin N.d → ℝ :=
  headsDir θ η b π
      (fun i => softmaxDir (π i) fun q => l * scoreDir θ η Λ b i (attRead θ Λ t h) 0 r q)
      (attRead θ Λ t h) 0 * gates θ 1 (time Λ t r)

/-- **The derivative of the output of a SwiGLU layer** at the fixed hidden state `h` of a token with
the timestep `t`, along the direction at its own matrices and at `M_3` and `M_4`, for given numbers
`y`. -/
noncomputable def swigluDir (m : ℝ) (b : Fin N.B) (y : Fin N.hid → ℝ) (h : Fin N.d → ℝ) :
    Fin N.d → ℝ :=
  unitsDir θ η b y
      (fun j => y j * (1 - y j)
        * (m * gateArgDir θ η b (mlpRead θ t h) (lnRow N.ε h * (φ θ t ᵥ* mM η 2)) j))
      (mlpRead θ t h) (lnRow N.ε h * (φ θ t ᵥ* mM η 2)) * gates θ 3 t
    + units θ b y (mlpRead θ t h)
      * fun j => (1 - Real.tanh (mod θ 3 t j) ^ 2) * (φ θ t ᵥ* mM η 3) j

/-- **The limit of the derivative of the output** at the token `r` as the writes of the later layers
tend to zero, for given numbers `w` of all layers. -/
noncomputable def limitDir (l m : Fin N.B → ℝ) (r : Fin Λ.n) (w : Numbers N Λ.n) :
    Fin N.dOut → ℝ :=
  outDir θ η t (state₁ θ Λ u t (w.1 0) r)
    (state₁Dir θ η Λ u t (l 0) (w.1 0) r
      + ∑ b, (if b = 0 then 0
          else attentionDir θ η Λ t (l b) b (w.1 b r) (state₁ θ Λ u t (w.1 0)) r)
      + ∑ b, swigluDir θ η (time Λ t r) (m b) b (w.2 b r) (state₁ θ Λ u t (w.1 0) r))

/-- The attention weights of the first layer, for scores that are multiplied by `l`. -/
noncomputable def firstWeights (l : ℝ) (r : Fin Λ.n) (i : Fin N.H) : Fin Λ.n → ℝ :=
  softmaxRow (Λ.sees r) fun q => l * score θ Λ 0 i (attRead θ Λ t (rows θ Λ u)) r q

/-- **The numbers of the layers in the limit of small writes,** for scores of the block `b` that are
multiplied by `l b` and arguments of the gates that are multiplied by `m b`. The later layers read
the hidden states after the first layer. -/
noncomputable def realNumbers (l m : Fin N.B → ℝ) : Numbers N Λ.n :=
  (fun b r i => if b = 0 then firstWeights θ Λ u t (l 0) r i
      else softmaxRow (Λ.sees r) fun q => l b
        * score θ Λ b i (attRead θ Λ t (state₁ θ Λ u t (firstWeights θ Λ u t (l 0)))) r q,
    fun b r j => Real.sigmoid (m b
      * (mlpRead θ (time Λ t r) (state₁ θ Λ u t (firstWeights θ Λ u t (l 0)) r) ⬝ᵥ (mGate θ b)ᵀ j)))

end Limit

/-! ### The operations and their derivatives are continuous -/

section Continuity

variable {X : Type*} [TopologicalSpace X]

omit [NeZero N.B]

/-- LayerNorm is continuous. -/
theorem continuous_lnRow_of {d : Type*} [Fintype d] {ε : ℝ} (hε : 0 < ε) {h : X → d → ℝ}
    (hh : Continuous h) : Continuous fun x => lnRow ε (h x) :=
  (contDiff_lnRow_of (n := 0) hε contDiff_id).continuous.comp hh

/-- The derivative of LayerNorm is continuous in the row and the direction. -/
theorem continuous_lnDir_of {d : Type*} [Fintype d] {ε : ℝ} (hε : 0 < ε) {h h' : X → d → ℝ}
    (hh : Continuous h) (hh' : Continuous h') : Continuous fun x => lnDir ε (h x) (h' x) := by
  have h1 : ContDiff ℝ 1 (lnRow ε : (d → ℝ) → d → ℝ) := contDiff_lnRow_of hε contDiff_id
  have h2 : Continuous fun p : (d → ℝ) × (d → ℝ) => lnDir ε p.1 p.2 :=
    h1.continuous_fderiv_apply one_ne_zero
  have h3 := h2.comp (hh.prodMk hh')
  exact h3

/-- The derivative of attention weights is continuous in the weights and the scores. -/
theorem continuous_softmaxDir_of {Q : Type*} [Fintype Q] {w z : X → Q → ℝ} (hw : Continuous w)
    (hz : Continuous z) : Continuous fun x => softmaxDir (w x) (z x) :=
  continuous_pi fun q => ((continuous_apply q).comp hw).mul (((continuous_apply q).comp hz).sub
    (continuous_finsetSum _ fun p _ =>
      ((continuous_apply p).comp hw).mul ((continuous_apply p).comp hz)))

variable (θ η : N.Wts)

/-- The scores are continuous in the rows. -/
theorem continuous_score_of (hεq : 0 < N.εq) (Λ : Layout) (b : Fin N.B) (i : Fin N.H)
    {v : X → Fin Λ.n → Fin N.d → ℝ} (hv : Continuous v) (r : Fin Λ.n) :
    Continuous fun x => score θ Λ b i (v x) r :=
  (contDiff_pi.2 fun q => contDiff_score_of (n := 0) hεq contDiff_const Λ b i
    contDiff_id r q).continuous.comp hv

/-- The derivatives of the scores are continuous in the rows and their directions. -/
theorem continuous_scoreDir_of (hεq : 0 < N.εq) (Λ : Layout) (b : Fin N.B) (i : Fin N.H)
    {v v' : X → Fin Λ.n → Fin N.d → ℝ} (hv : Continuous v) (hv' : Continuous v') (r : Fin Λ.n) :
    Continuous fun x => scoreDir θ η Λ b i (v x) (v' x) r := by
  refine continuous_pi fun q => Continuous.div_const ?_ _
  -- the point and the direction at which the derivative is taken
  have h1 : Continuous fun x =>
      ((scoreWts θ b i, v x r, v x q), (scoreWts η b i, v' x r, v' x q)) :=
    (continuous_const.prodMk (((continuous_apply r).comp hv).prodMk
      ((continuous_apply q).comp hv))).prodMk (continuous_const.prodMk
        (((continuous_apply r).comp hv').prodMk ((continuous_apply q).comp hv')))
  have h2 := (contDiff_qkScore (d := Fin N.d) (n := 1) hεq
    (rotPlanes (angles N.axis N.freq (Λ.pos q - Λ.pos r)))).continuous_fderiv_apply one_ne_zero
  have h3 := h2.comp h1
  exact h3

/-- The output of a head is continuous in the row. -/
theorem continuous_headOut_of (b : Fin N.B) (i : Fin N.H) {v : X → Fin N.d → ℝ}
    (hv : Continuous v) : Continuous fun x => headOut θ b i (v x) :=
  (hv.matrix_vecMul continuous_const).matrix_vecMul continuous_const

/-- The sum of the heads is continuous in the attention weights and the rows. -/
theorem continuous_heads_of (b : Fin N.B) {Q : Type*} [Fintype Q] {π : X → Fin N.H → Q → ℝ}
    {v : X → Q → Fin N.d → ℝ} (hπ : Continuous π) (hv : Continuous v) :
    Continuous fun x => heads θ b (π x) (v x) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun q _ =>
    ((continuous_apply_apply i q).comp hπ).smul
      (continuous_headOut_of θ b i ((continuous_apply q).comp hv))

/-- The derivative of the sum of the heads is continuous in the attention weights, the rows and
their directions. -/
theorem continuous_headsDir_of (b : Fin N.B) {Q : Type*} [Fintype Q] {π π' : X → Fin N.H → Q → ℝ}
    {v v' : X → Q → Fin N.d → ℝ} (hπ : Continuous π) (hπ' : Continuous π') (hv : Continuous v)
    (hv' : Continuous v') : Continuous fun x => headsDir θ η b (π x) (π' x) (v x) (v' x) := by
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun q _ => ?_
  have h1 : Continuous fun x => v x q := (continuous_apply q).comp hv
  have h2 : Continuous fun x => v' x q := (continuous_apply q).comp hv'
  refine (((continuous_apply_apply i q).comp hπ).smul ?_).add
    (((continuous_apply_apply i q).comp hπ').smul (continuous_headOut_of θ b i h1))
  exact (((h2.matrix_vecMul continuous_const).add
    (h1.matrix_vecMul continuous_const)).matrix_vecMul continuous_const).add
      ((h1.matrix_vecMul continuous_const).matrix_vecMul continuous_const)

/-- The sum of the hidden units is continuous in the numbers `y_j` and the row. -/
theorem continuous_units_of (b : Fin N.B) {y : X → Fin N.hid → ℝ} {v : X → Fin N.d → ℝ}
    (hy : Continuous y) (hv : Continuous v) : Continuous fun x => units θ b (y x) (v x) :=
  continuous_finsetSum _ fun j _ => ((((continuous_apply j).comp hy).mul
    (hv.dotProduct continuous_const)).mul (hv.dotProduct continuous_const)).smul continuous_const

/-- The derivative of the argument of a gate is continuous in the row and its direction. -/
theorem continuous_gateArgDir_of (b : Fin N.B) {v v' : X → Fin N.d → ℝ} (hv : Continuous v)
    (hv' : Continuous v') (j : Fin N.hid) :
    Continuous fun x => gateArgDir θ η b (v x) (v' x) j :=
  (hv'.dotProduct continuous_const).add (hv.dotProduct continuous_const)

/-- The derivative of the sum of the hidden units is continuous in the numbers `y_j`, the row and
their directions. -/
theorem continuous_unitsDir_of (b : Fin N.B) {y y' : X → Fin N.hid → ℝ} {v v' : X → Fin N.d → ℝ}
    (hy : Continuous y) (hy' : Continuous y') (hv : Continuous v) (hv' : Continuous v') :
    Continuous fun x => unitsDir θ η b (y x) (y' x) (v x) (v' x) := by
  have h1 : ∀ w : Fin N.d → ℝ, Continuous fun x => v x ⬝ᵥ w := fun w =>
    hv.dotProduct continuous_const
  have h2 : ∀ w : Fin N.d → ℝ, Continuous fun x => v' x ⬝ᵥ w := fun w =>
    hv'.dotProduct continuous_const
  refine continuous_finsetSum _ fun j _ => ?_
  have h3 : Continuous fun x => y x j := (continuous_apply j).comp hy
  have h4 : Continuous fun x => y' x j := (continuous_apply j).comp hy'
  exact ((((((h4.mul (h1 _)).mul (h1 _)).add ((h3.mul ((h2 _).add (h1 _))).mul (h1 _))).add
    ((h3.mul (h1 _)).mul ((h2 _).add (h1 _)))).smul continuous_const).add
      (((h3.mul (h1 _)).mul (h1 _)).smul continuous_const))

/-- What an attention layer reads is continuous in the hidden states. -/
theorem continuous_attRead_of (hε : 0 < N.ε) (Λ : Layout) (t : ℝ) {h : X → Fin Λ.n → Fin N.d → ℝ}
    (hh : Continuous h) : Continuous fun x => attRead θ Λ t (h x) :=
  continuous_pi fun q =>
    (continuous_lnRow_of hε ((continuous_apply q).comp hh)).mul continuous_const

/-- The derivative of what an attention layer reads is continuous in the hidden states and their
directions. -/
theorem continuous_attReadDir_of (hε : 0 < N.ε) (Λ : Layout) (t : ℝ)
    {h h' : X → Fin Λ.n → Fin N.d → ℝ} (hh : Continuous h) (hh' : Continuous h') :
    Continuous fun x => attReadDir θ η Λ t (h x) (h' x) :=
  continuous_pi fun q =>
    ((continuous_lnDir_of hε ((continuous_apply q).comp hh) ((continuous_apply q).comp hh')).mul
      continuous_const).add
        ((continuous_lnRow_of hε ((continuous_apply q).comp hh)).mul continuous_const)

/-- The attention weights are continuous in the hidden states. -/
theorem continuous_attWeights_of (hε : 0 < N.ε) (hεq : 0 < N.εq) (Λ : Layout) (t : ℝ) (b : Fin N.B)
    {h : X → Fin Λ.n → Fin N.d → ℝ} (hh : Continuous h) (r : Fin Λ.n) :
    Continuous fun x => attWeights θ Λ t b (h x) r :=
  continuous_pi fun i => (contDiff_softmaxRow_of (n := 0) (Λ.sees r) contDiff_id).continuous.comp
    (continuous_score_of θ hεq Λ b i (continuous_attRead_of θ hε Λ t hh) r)

/-- The numbers of the gates are continuous in the row. -/
theorem continuous_gateNums_of (b : Fin N.B) {v : X → Fin N.d → ℝ} (hv : Continuous v) :
    Continuous fun x => gateNums θ b (v x) :=
  continuous_pi fun _ => continuous_sigmoid.comp (hv.dotProduct continuous_const)

/-- The derivative of the readout is continuous in the hidden state and its direction. -/
theorem continuous_outDir_of (hε : 0 < N.ε) (t : ℝ) {h h' : X → Fin N.d → ℝ} (hh : Continuous h)
    (hh' : Continuous h') : Continuous fun x => outDir θ η t (h x) (h' x) :=
  ((((continuous_lnDir_of hε hh hh').mul continuous_const).add
    ((continuous_lnRow_of hε hh).mul continuous_const)).matrix_vecMul continuous_const).add
      (((continuous_lnRow_of hε hh).mul continuous_const).matrix_vecMul continuous_const)

end Continuity

/-! ### The layers at small writes -/

section SmallLayers

variable (δ : ℝ) (θ η : N.Wts)

/-- The pathway matrices do not write. -/
private theorem mM_small (k : Fin 5) : mM (small δ θ) k = mM θ k := by
  ext i j
  show small δ θ (.M k i j) = θ (.M k i j)
  simp only [small, role]
  split_ifs <;> simp_all

/-- The columns of the pathway that give `s` and `g` for the attention layers, and `s''`. -/
private theorem mM_smallDir_first {k : Fin 5} (hk : ¬(k = 2 ∨ k = 3)) :
    mM (smallDir δ η) k = mM η k := by
  ext i j
  show smallDir δ η (.M k i j) = η (.M k i j)
  simp only [smallDir, role, ite_eq_right hk]
  rfl

/-- The columns of the pathway that give `s'` and `g'`. -/
private theorem mM_smallDir_read {k : Fin 5} (hk : k = 2 ∨ k = 3) :
    mM (smallDir δ η) k = δ⁻¹ • mM η k := by
  ext i j
  show smallDir δ η (.M k i j) = δ⁻¹ * η (.M k i j)
  simp only [smallDir, role, ite_eq_left hk, ite_true]

/-- `φ(t)` does not depend on `δ`. -/
private theorem φ_small (t : ℝ) : φ (small δ θ) t = φ θ t := rfl

/-- The derivative of `φ(t)` does not depend on `δ`. -/
private theorem φDir_small (t : ℝ) : φDir (small δ θ) (smallDir δ η) t = φDir θ η t := rfl

/-- The rows `φ(t) M_k` do not depend on `δ`. -/
private theorem mod_small (k : Fin 5) (t : ℝ) : mod (small δ θ) k t = mod θ k t := by
  show φ (small δ θ) t ᵥ* mM (small δ θ) k = φ θ t ᵥ* mM θ k
  rw [φ_small, mM_small]

/-- The scales do not depend on `δ`. -/
private theorem scale_small (k : Fin 5) (t : ℝ) : scale (small δ θ) k t = scale θ k t := by
  funext j
  rw [scale, mod_small]
  rfl

/-- The gates do not depend on `δ`. -/
private theorem gates_small (k : Fin 5) (t : ℝ) : gates (small δ θ) k t = gates θ k t := by
  funext j
  rw [gates, mod_small]
  rfl

/-- The derivatives of `s`, `g` of the attention layers and of `s''` do not depend on `δ`. -/
private theorem modDir_small_first {k : Fin 5} (hk : ¬(k = 2 ∨ k = 3)) (t : ℝ) :
    modDir (small δ θ) (smallDir δ η) k t = modDir θ η k t := by
  rw [modDir, φDir_small, φ_small, mM_small, mM_smallDir_first δ η hk]
  rfl

/-- The derivative of the gate of the attention layers does not depend on `δ`. -/
private theorem gatesDir_small_first {k : Fin 5} (hk : ¬(k = 2 ∨ k = 3)) (t : ℝ) :
    gatesDir (small δ θ) (smallDir δ η) k t = gatesDir θ η k t := by
  funext j
  rw [gatesDir, mod_small, modDir_small_first δ θ η hk]
  rfl

/-- The derivatives of `φ(t) M_3` and `φ(t) M_4` have a part with the factor `δ⁻¹`. -/
private theorem modDir_small_read {k : Fin 5} (hk : k = 2 ∨ k = 3) (t : ℝ) :
    modDir (small δ θ) (smallDir δ η) k t
      = φDir θ η t ᵥ* mM θ k + δ⁻¹ • (φ θ t ᵥ* mM η k) := by
  rw [modDir, φDir_small, φ_small, mM_small, mM_smallDir_read δ η hk, vecMul_smul]

/-- The embedded rows do not depend on `δ`. -/
private theorem rows_small (Λ : Layout) (u : Tokens N Λ.n) : rows (small δ θ) Λ u = rows θ Λ u :=
  rfl

/-- The derivatives of the embedded rows do not depend on `δ`. -/
private theorem rowsDir_small (Λ : Layout) (u : Tokens N Λ.n) :
    rowsDir (small δ θ) (smallDir δ η) Λ u = rowsDir θ η Λ u := rfl

/-- The derivative of the readout at given hidden states does not depend on `δ`. -/
private theorem outDir_small (t : ℝ) (h h' : Fin N.d → ℝ) :
    outDir (small δ θ) (smallDir δ η) t h h' = outDir θ η t h h' := by
  rw [outDir, scale_small, modDir_small_first δ θ η (by decide)]
  rfl

/-- What an attention layer reads at given hidden states does not depend on `δ`. -/
private theorem attRead_small (Λ : Layout) (t : ℝ) (h : Fin Λ.n → Fin N.d → ℝ) :
    attRead (small δ θ) Λ t h = attRead θ Λ t h := by
  funext q
  rw [attRead, scale_small]
  rfl

/-- The derivative of what an attention layer reads does not depend on `δ`. -/
private theorem attReadDir_small (Λ : Layout) (t : ℝ) (h h' : Fin Λ.n → Fin N.d → ℝ) :
    attReadDir (small δ θ) (smallDir δ η) Λ t h h' = attReadDir θ η Λ t h h' := by
  funext q
  rw [attReadDir, scale_small, modDir_small_first δ θ η (by decide)]
  rfl

/-- What a SwiGLU layer reads at a given hidden state does not depend on `δ`. -/
private theorem mlpRead_small (t : ℝ) (h : Fin N.d → ℝ) :
    mlpRead (small δ θ) t h = mlpRead θ t h := by
  rw [mlpRead, scale_small]
  rfl

/-! The matrices of the layers. -/

/-- An entry that does not write keeps its value. -/
private theorem small_of_ne {e : N.Entry} (he : role e ≠ .write) : small δ θ e = θ e :=
  ite_eq_right he

/-- An entry that writes is multiplied by `δ`. -/
private theorem small_of_eq {e : N.Entry} (he : role e = .write) : small δ θ e = δ * θ e :=
  ite_eq_left he

/-- An entry that does not read keeps its derivative. -/
private theorem smallDir_of_ne {e : N.Entry} (he : role e ≠ .read) : smallDir δ η e = η e :=
  ite_eq_right he

/-- The derivative at an entry that reads is divided by `δ`. -/
private theorem smallDir_of_eq {e : N.Entry} (he : role e = .read) :
    smallDir δ η e = δ⁻¹ * η e := ite_eq_left he

/-- The weights in the scores do not write. -/
private theorem scoreWts_small (b : Fin N.B) (i : Fin N.H) :
    scoreWts (small δ θ) b i = scoreWts θ b i := by
  have h1 : ∀ c : Prop, [Decidable c] → (if c then Role.first else Role.read) ≠ .write :=
    fun c _ => by split_ifs <;> decide
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact Matrix.ext fun a x => small_of_ne δ θ (h1 _)
  · exact Matrix.ext fun a x => small_of_ne δ θ (h1 _)
  · exact funext fun x => small_of_ne δ θ (h1 _)
  · exact funext fun x => small_of_ne δ θ (h1 _)

/-- The matrices `W_V` do not write. -/
private theorem mWV_small (b : Fin N.B) (i : Fin N.H) : mWV (small δ θ) b i = mWV θ b i := by
  refine Matrix.ext fun a x => small_of_ne δ θ ?_
  simp only [role]
  split_ifs <;> decide

/-- The matrices `W_O` of the first layer keep their values. -/
private theorem mWO_small_zero (i : Fin N.H) : mWO (small δ θ) 0 i = mWO θ 0 i :=
  Matrix.ext fun x a => small_of_ne δ θ (e := .WO 0 i x a) (by simp [role])

/-- The matrices `W_O` of the later layers are multiplied by `δ`. -/
private theorem mWO_small {b : Fin N.B} (hb : b ≠ 0) (i : Fin N.H) :
    mWO (small δ θ) b i = δ • mWO θ b i :=
  Matrix.ext fun x a => small_of_eq δ θ (e := .WO b i x a) (ite_eq_right hb)

/-- The derivatives of the weights in the scores of the first layer keep their values. -/
private theorem scoreWts_smallDir_zero (i : Fin N.H) :
    scoreWts (smallDir δ η) 0 i = scoreWts η 0 i := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact Matrix.ext fun a x => smallDir_of_ne δ η (e := .WQ 0 i a x) (by simp [role])
  · exact Matrix.ext fun a x => smallDir_of_ne δ η (e := .WK 0 i a x) (by simp [role])
  · exact funext fun x => smallDir_of_ne δ η (e := .gQ 0 x) (by simp [role])
  · exact funext fun x => smallDir_of_ne δ η (e := .gK 0 x) (by simp [role])

/-- The derivatives of the weights in the scores of the later layers are divided by `δ`. -/
private theorem scoreWts_smallDir {b : Fin N.B} (hb : b ≠ 0) (i : Fin N.H) :
    scoreWts (smallDir δ η) b i = δ⁻¹ • scoreWts η b i := by
  have h1 : (if b = 0 then Role.first else Role.read) = .read := ite_eq_right hb
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact Matrix.ext fun a x => smallDir_of_eq δ η h1
  · exact Matrix.ext fun a x => smallDir_of_eq δ η h1
  · exact funext fun x => smallDir_of_eq δ η h1
  · exact funext fun x => smallDir_of_eq δ η h1

/-- The derivatives of `W_V` in the first layer keep their values. -/
private theorem mWV_smallDir_zero (i : Fin N.H) : mWV (smallDir δ η) 0 i = mWV η 0 i :=
  Matrix.ext fun a x => smallDir_of_ne δ η (e := .WV 0 i a x) (by simp [role])

/-- The derivatives of `W_V` in the later layers are divided by `δ`. -/
private theorem mWV_smallDir {b : Fin N.B} (hb : b ≠ 0) (i : Fin N.H) :
    mWV (smallDir δ η) b i = δ⁻¹ • mWV η b i :=
  Matrix.ext fun a x => smallDir_of_eq δ η (e := .WV b i a x) (ite_eq_right hb)

/-- The derivatives of `W_O` keep their values. -/
private theorem mWO_smallDir (b : Fin N.B) (i : Fin N.H) :
    mWO (smallDir δ η) b i = mWO η b i := by
  refine Matrix.ext fun x a => smallDir_of_ne δ η ?_
  simp only [role]
  split_ifs <;> decide

/-! The first attention layer does not depend on `δ`. -/

/-- The scores at given rows do not depend on `δ`. -/
private theorem score_small (Λ : Layout) (b : Fin N.B) (i : Fin N.H)
    (v : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) :
    score (small δ θ) Λ b i v r = score θ Λ b i v r := by
  funext q
  rw [score, scoreWts_small]
  rfl

/-- The attention weights at given hidden states do not depend on `δ`. -/
private theorem attWeights_small (Λ : Layout) (t : ℝ) (b : Fin N.B) (h : Fin Λ.n → Fin N.d → ℝ)
    (r : Fin Λ.n) : attWeights (small δ θ) Λ t b h r = attWeights θ Λ t b h r := by
  funext i
  rw [attWeights, attRead_small, score_small]
  rfl

/-- The outputs of the heads of the first layer do not depend on `δ`. -/
private theorem headOut_small_zero (i : Fin N.H) (v : Fin N.d → ℝ) :
    headOut (small δ θ) 0 i v = headOut θ 0 i v := by
  show (v ᵥ* mWV (small δ θ) 0 i) ᵥ* mWO (small δ θ) 0 i = (v ᵥ* mWV θ 0 i) ᵥ* mWO θ 0 i
  rw [mWV_small, mWO_small_zero]

/-- Their derivatives do not depend on `δ`. -/
private theorem headDir_small_zero (i : Fin N.H) (v v' : Fin N.d → ℝ) :
    headDir (small δ θ) (smallDir δ η) 0 i v v' = headDir θ η 0 i v v' := by
  rw [headDir, mWV_small, mWO_small_zero, mWV_smallDir_zero, mWO_smallDir]
  rfl

/-- The derivatives of the scores of the first layer do not depend on `δ`. -/
private theorem scoreDir_small_zero (Λ : Layout) (i : Fin N.H) (v v' : Fin Λ.n → Fin N.d → ℝ)
    (r : Fin Λ.n) :
    scoreDir (small δ θ) (smallDir δ η) Λ 0 i v v' r = scoreDir θ η Λ 0 i v v' r := by
  funext q
  rw [scoreDir, scoreWts_small, scoreWts_smallDir_zero]
  rfl

/-- The first attention layer does not depend on `δ`. -/
private theorem stepAttention_small_zero (Λ : Layout) (t : ℝ) (h : Fin Λ.n → Fin N.d → ℝ) :
    stepAttention (small δ θ) Λ t 0 h = stepAttention θ Λ t 0 h := by
  funext r
  rw [stepAttention_eq, stepAttention_eq, attWeights_small, attRead_small, gates_small]
  simp only [heads, headOut_small_zero]

/-- The derivative of the first attention layer does not depend on `δ`. -/
private theorem stepAttentionDir_small_zero (Λ : Layout) (t : ℝ) (h h' : Fin Λ.n → Fin N.d → ℝ) :
    stepAttentionDir (small δ θ) (smallDir δ η) Λ t 0 h h' = stepAttentionDir θ η Λ t 0 h h' := by
  funext r
  simp only [stepAttentionDir, attWeights_small, attRead_small, gates_small, attReadDir_small,
    scoreDir_small_zero, gatesDir_small_first δ θ η (k := 1) (by decide), heads, headsDir,
    headOut_small_zero, headDir_small_zero]

/-! A later attention layer. -/

variable {δ}

/-- The outputs of the heads of a later layer have the factor `δ`. -/
private theorem headOut_small {b : Fin N.B} (hb : b ≠ 0) (i : Fin N.H) (v : Fin N.d → ℝ) :
    headOut (small δ θ) b i v = δ • headOut θ b i v := by
  show (v ᵥ* mWV (small δ θ) b i) ᵥ* mWO (small δ θ) b i = δ • ((v ᵥ* mWV θ b i) ᵥ* mWO θ b i)
  rw [mWV_small, mWO_small δ θ hb, vecMul_smul]

/-- So has their sum. -/
private theorem heads_small {b : Fin N.B} (hb : b ≠ 0) {Q : Type*} [Fintype Q]
    (π : Fin N.H → Q → ℝ) (v : Q → Fin N.d → ℝ) :
    heads (small δ θ) b π v = δ • heads θ b π v := by
  simp only [heads, headOut_small θ hb, Finset.smul_sum, smul_comm δ]

/-- The derivative of a head of a later layer, split by powers of `δ`. -/
private theorem headDir_small (hδ : δ ≠ 0) {b : Fin N.B} (hb : b ≠ 0) (i : Fin N.H)
    (v v' : Fin N.d → ℝ) : headDir (small δ θ) (smallDir δ η) b i v v'
      = headDir θ η b i v 0 + δ • headDir θ 0 b i v v' := by
  have h1 : mWV (0 : N.Wts) b i = 0 := rfl
  have h2 : mWO (0 : N.Wts) b i = 0 := rfl
  simp only [headDir, mWV_small, mWO_small δ θ hb, mWV_smallDir δ η hb, mWO_smallDir, h1, h2,
    vecMul_smul, add_vecMul, smul_vecMul, vecMul_zero, zero_vecMul, smul_add, smul_smul,
    mul_inv_cancel₀ hδ, one_smul, add_zero, zero_add]
  abel

/-- The derivative of the sum of the heads of a later layer, split by powers of `δ`. -/
private theorem headsDir_small (hδ : δ ≠ 0) {b : Fin N.B} (hb : b ≠ 0) {Q : Type*} [Fintype Q]
    (π z z' : Fin N.H → Q → ℝ) (v v' : Q → Fin N.d → ℝ) :
    headsDir (small δ θ) (smallDir δ η) b π (fun i => δ⁻¹ • z i + z' i) v v'
      = headsDir θ η b π z v 0 + δ • headsDir θ 0 b π z' v v' := by
  simp only [headsDir, headDir_small θ η hδ hb, headOut_small θ hb, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  have h1 : (δ⁻¹ * z i q + z' i q) * δ = z i q + δ * z' i q := by
    field_simp
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, smul_smul, h1]
  module

/-- The derivative of a softmax is linear in the derivatives of the scores. -/
private theorem softmaxDir_smul_add {Q : Type*} [Fintype Q] (w z z' : Q → ℝ) (c : ℝ) :
    softmaxDir w (c • z + z') = c • softmaxDir w z + softmaxDir w z' := by
  have h1 : ∑ p, w p * (c * z p + z' p) = c * ∑ p, w p * z p + ∑ p, w p * z' p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  funext q
  simp only [softmaxDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1]
  ring

/-- The derivatives of the scores of a later layer, split by powers of `δ`. -/
private theorem scoreDir_small {b : Fin N.B} (hb : b ≠ 0) (Λ : Layout) (i : Fin N.H)
    (v v' : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) :
    scoreDir (small δ θ) (smallDir δ η) Λ b i v v' r
      = δ⁻¹ • scoreDir θ η Λ b i v 0 r + scoreDir θ 0 Λ b i v v' r := by
  funext q
  -- the direction is a sum of one of the weights and one of the rows
  have h1 : ((δ⁻¹ • scoreWts η b i, v' r, v' q)
        : ScoreWts (Fin N.d) N.Head × (Fin N.d → ℝ) × (Fin N.d → ℝ))
      = δ⁻¹ • (scoreWts η b i, (0 : Fin Λ.n → Fin N.d → ℝ) r, (0 : Fin Λ.n → Fin N.d → ℝ) q)
        + (scoreWts (0 : N.Wts) b i, v' r, v' q) := by
    have h2 : scoreWts (0 : N.Wts) b i = 0 := rfl
    simp [h2]
  rw [scoreDir, scoreWts_small, scoreWts_smallDir δ η hb, h1, map_add, map_smul, add_div,
    smul_div_assoc]
  rfl

/-- **A later attention layer at small writes** is the identity up to a term with the factor `δ`. -/
private theorem stepAttention_small {b : Fin N.B} (hb : b ≠ 0) (Λ : Layout) (t : ℝ)
    (h : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) : stepAttention (small δ θ) Λ t b h r
      = h r + δ • (heads θ b (attWeights θ Λ t b h r) (attRead θ Λ t h)
        * gates θ 1 (time Λ t r)) := by
  rw [stepAttention_eq, attWeights_small, attRead_small, gates_small, heads_small θ hb,
    smul_mul_assoc]

/-- **The derivative of a later attention layer at small writes** is `h' + attentionDir` up to a
term with the factor `δ`. -/
private theorem stepAttentionDir_small (hδ : δ ≠ 0) {b : Fin N.B} (hb : b ≠ 0) (Λ : Layout) (t : ℝ)
    (h h' : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) :
    stepAttentionDir (small δ θ) (smallDir δ η) Λ t b h h' r
      = h' r + attentionDir θ η Λ t 1 b (attWeights θ Λ t b h r) h r
        + δ • (headsDir θ 0 b (attWeights θ Λ t b h r)
            (fun i => softmaxDir (attWeights θ Λ t b h r i)
              (scoreDir θ 0 Λ b i (attRead θ Λ t h) (attReadDir θ η Λ t h h') r))
            (attRead θ Λ t h) (attReadDir θ η Λ t h h') * gates θ 1 (time Λ t r)
          + heads θ b (attWeights θ Λ t b h r) (attRead θ Λ t h)
            * gatesDir θ η 1 (time Λ t r)) := by
  simp only [stepAttentionDir, attWeights_small, attRead_small, gates_small, attReadDir_small,
    scoreDir_small θ η hb, softmaxDir_smul_add, headsDir_small θ η hδ hb, heads_small θ hb,
    gatesDir_small_first δ θ η (k := 1) (by decide), attentionDir, one_mul, add_mul,
    smul_mul_assoc, smul_add, add_assoc]

/-! A SwiGLU layer. -/

/-- The output of a SwiGLU layer at given numbers has the factor `δ`. -/
private theorem units_small (b : Fin N.B) (y : Fin N.hid → ℝ) (v : Fin N.d → ℝ) :
    units (small δ θ) b y v = δ • units θ b y v := by
  have h1 : mOutput (small δ θ) b = δ • mOutput θ b := rfl
  have h2 : mGate (small δ θ) b = mGate θ b := rfl
  have h3 : mValue (small δ θ) b = mValue θ b := rfl
  rw [units, units, h1, h2, h3, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ δ _

/-- The derivative of the argument of a gate, split by powers of `δ`. -/
private theorem gateArgDir_small (b : Fin N.B) (v p w : Fin N.d → ℝ) (j : Fin N.hid) :
    gateArgDir (small δ θ) (smallDir δ η) b v (δ⁻¹ • p + w) j
      = δ⁻¹ * gateArgDir θ η b v p j + gateArgDir θ 0 b v w j := by
  have h1 : (mGate (smallDir δ η) b)ᵀ j = δ⁻¹ • (mGate η b)ᵀ j := rfl
  have h2 : mGate (small δ θ) b = mGate θ b := rfl
  have h3 : (mGate (0 : N.Wts) b)ᵀ j = 0 := rfl
  rw [gateArgDir, gateArgDir, gateArgDir, h1, h2, h3]
  simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_zero, smul_eq_mul]
  ring

/-- The derivative of the sum of the hidden units, split by powers of `δ`. -/
private theorem unitsDir_small (hδ : δ ≠ 0) (b : Fin N.B) (y z z' : Fin N.hid → ℝ)
    (v p w : Fin N.d → ℝ) :
    unitsDir (small δ θ) (smallDir δ η) b y (fun j => δ⁻¹ * z j + z' j) v (δ⁻¹ • p + w)
      = unitsDir θ η b y z v p + δ • unitsDir θ 0 b y z' v w := by
  rw [unitsDir, unitsDir, unitsDir, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (mGate (smallDir δ η) b)ᵀ j = δ⁻¹ • (mGate η b)ᵀ j := rfl
  have h2 : (mValue (smallDir δ η) b)ᵀ j = δ⁻¹ • (mValue η b)ᵀ j := rfl
  have h3 : mOutput (smallDir δ η) b j = mOutput η b j := rfl
  have h4 : mOutput (small δ θ) b j = δ • mOutput θ b j := rfl
  have h5 : mGate (small δ θ) b = mGate θ b := rfl
  have h6 : mValue (small δ θ) b = mValue θ b := rfl
  have h7 : (mGate (0 : N.Wts) b)ᵀ j = 0 := rfl
  have h8 : (mValue (0 : N.Wts) b)ᵀ j = 0 := rfl
  have h9 : mOutput (0 : N.Wts) b j = 0 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_zero, smul_eq_mul,
    smul_zero, add_zero, smul_smul]
  -- compare the coefficients of the two rows
  have h10 : ∀ (A B C D : ℝ) (x x' : Fin N.d → ℝ), A = C + D →
      A • x + B • x' = C • x + B • x' + D • x := fun A B C D x x' h => by
    rw [h]
    module
  refine h10 _ _ _ _ _ _ ?_
  field_simp
  ring

/-- What does not have the factor `δ⁻¹` in the derivative of what a SwiGLU layer reads. -/
private noncomputable def restRead (t : ℝ) (h h' : Fin N.d → ℝ) : Fin N.d → ℝ :=
  lnDir N.ε h h' * scale θ 2 t + lnRow N.ε h * (φDir θ η t ᵥ* mM θ 2)

/-- The derivative of what a SwiGLU layer reads, split by powers of `δ`. -/
private theorem mlpReadDir_small (t : ℝ) (h h' : Fin N.d → ℝ) :
    mlpReadDir (small δ θ) (smallDir δ η) t h h'
      = δ⁻¹ • (lnRow N.ε h * (φ θ t ᵥ* mM η 2)) + restRead θ η t h h' := by
  rw [mlpReadDir, scale_small, modDir_small_read δ θ η (by decide), mul_add, mul_smul_comm,
    restRead]
  abel

/-- The derivative of the gate of the SwiGLU layers, split by powers of `δ`. -/
private theorem gatesDir_small_read (t : ℝ) :
    gatesDir (small δ θ) (smallDir δ η) 3 t
      = δ⁻¹ • (fun j => (1 - Real.tanh (mod θ 3 t j) ^ 2) * (φ θ t ᵥ* mM η 3) j)
        + fun j => (1 - Real.tanh (mod θ 3 t j) ^ 2) * (φDir θ η t ᵥ* mM θ 3) j := by
  funext j
  rw [gatesDir, mod_small, modDir_small_read δ θ η (by decide)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The numbers of the gates at a given row do not depend on `δ`. -/
private theorem gateNums_small (b : Fin N.B) (v : Fin N.d → ℝ) :
    gateNums (small δ θ) b v = gateNums θ b v := rfl

/-- **A SwiGLU layer at small writes** is the identity up to a term with the factor `δ`. -/
private theorem stepSwiglu_small (Λ : Layout) (t : ℝ) (b : Fin N.B) (h : Fin Λ.n → Fin N.d → ℝ)
    (r : Fin Λ.n) : stepSwiglu (small δ θ) Λ t b h r
      = h r + δ • (units θ b (gateNums θ b (mlpRead θ (time Λ t r) (h r)))
        (mlpRead θ (time Λ t r) (h r)) * gates θ 3 (time Λ t r)) := by
  rw [stepSwiglu_eq, mlpRead_small, gateNums_small, units_small, gates_small, smul_mul_assoc]

/-- **The derivative of a SwiGLU layer at small writes** is `h' + swigluDir` up to a term with the
factor `δ`. -/
private theorem stepSwigluDir_small (hδ : δ ≠ 0) (Λ : Layout) (t : ℝ) (b : Fin N.B)
    (h h' : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) :
    stepSwigluDir (small δ θ) (smallDir δ η) Λ t b h h' r
      = h' r + swigluDir θ η (time Λ t r) 1 b
          (gateNums θ b (mlpRead θ (time Λ t r) (h r))) (h r)
        + δ • (unitsDir θ 0 b (gateNums θ b (mlpRead θ (time Λ t r) (h r)))
            (fun j => gateNums θ b (mlpRead θ (time Λ t r) (h r)) j
              * (1 - gateNums θ b (mlpRead θ (time Λ t r) (h r)) j)
              * gateArgDir θ 0 b (mlpRead θ (time Λ t r) (h r))
                (restRead θ η (time Λ t r) (h r) (h' r)) j)
            (mlpRead θ (time Λ t r) (h r)) (restRead θ η (time Λ t r) (h r) (h' r))
              * gates θ 3 (time Λ t r)
          + units θ b (gateNums θ b (mlpRead θ (time Λ t r) (h r)))
              (mlpRead θ (time Λ t r) (h r))
            * fun j => (1 - Real.tanh (mod θ 3 (time Λ t r) j) ^ 2)
              * (φDir θ η (time Λ t r) ᵥ* mM θ 3) j) := by
  have h1 : ∀ (c : Fin N.hid → ℝ) (z z' : Fin N.hid → ℝ), (fun j => c j * (1 - c j)
      * (δ⁻¹ * z j + z' j)) = fun j => δ⁻¹ * (c j * (1 - c j) * z j) + c j * (1 - c j) * z' j :=
    fun c z z' => funext fun j => by ring
  rw [stepSwigluDir, mlpRead_small, gateNums_small, gates_small, mlpReadDir_small, units_small,
    gatesDir_small_read]
  simp only [gateArgDir_small]
  rw [h1, unitsDir_small θ η hδ, swigluDir]
  simp only [one_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    inv_mul_cancel₀ hδ, one_smul]
  abel

end SmallLayers

/-! ### The limit of the hidden states and of their derivatives -/

section SmallLimit

variable (θ η : N.Wts) (Λ : Layout) (t : ℝ)

omit [NeZero N.B] in
/-- **The derivative of the output** along a direction in terms of the hidden states. -/
theorem fderiv_eval_eq (hε : 0 < N.ε) (hεq : 0 < N.εq) (hact : AnalyticOnNhd ℝ N.act Set.univ)
    (u : Tokens N Λ.n) (r : Fin Λ.n) :
    fderiv ℝ (fun θ => eval θ (input Λ u t r)) θ η
      = outDir θ η t (hidden θ (input Λ u t r) N.B le_rfl r)
        (hiddenDir θ η Λ t u r N.B le_rfl r) := by
  have h0 : θ + (0 : ℝ) • η = θ := by rw [zero_smul, add_zero]
  have hline : HasDerivAt (fun s : ℝ => θ + s • η) η 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const η).const_add θ).congr_deriv (one_smul ℝ η)
  have h1 : DifferentiableAt ℝ (fun θ => eval θ (input Λ u t r)) θ :=
    (analyticOnNhd_eval hε hεq hact (input Λ u t r) θ (Set.mem_univ θ)).differentiableAt
  exact (h1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline h0.symm).unique
    (hasDerivAt_eval θ η Λ t hε hεq (fun x => (hact x (Set.mem_univ x)).differentiableAt) u r)

/-- A term with the factor `δ` does not enter the limit `δ → 0`. -/
private theorem tendsto_add_smul {H : Type*} [TopologicalSpace H] {F : Type*} [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F] {f R : H → F}
    (hf : Continuous f) (hR : Continuous R) {h : ℝ → H} {h₀ : H}
    (hh : Tendsto h (𝓝[≠] 0) (𝓝 h₀)) :
    Tendsto (fun δ : ℝ => f (h δ) + δ • R (h δ)) (𝓝[≠] 0) (𝓝 (f h₀)) := by
  have h1 : Tendsto (fun δ : ℝ => δ) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h2 := ((hf.tendsto h₀).comp hh).add (h1.smul ((hR.tendsto h₀).comp hh))
  rw [zero_smul, add_zero] at h2
  exact h2

variable {θ η Λ t} {h h' : ℝ → Fin Λ.n → Fin N.d → ℝ} {h₀ h₀' : Fin Λ.n → Fin N.d → ℝ}

/-- A later attention layer does not change the limit of the hidden states. -/
private theorem tendsto_stepAttention_small (hε : 0 < N.ε) (hεq : 0 < N.εq) {b : Fin N.B}
    (hb : b ≠ 0) (hh : Tendsto h (𝓝[≠] 0) (𝓝 h₀)) :
    Tendsto (fun δ => stepAttention (small δ θ) Λ t b (h δ)) (𝓝[≠] 0) (𝓝 h₀) := by
  refine tendsto_pi_nhds.2 fun r => ?_
  simp only [stepAttention_small θ hb]
  exact tendsto_add_smul (f := fun h : Fin Λ.n → Fin N.d → ℝ => h r) (continuous_apply r)
    ((continuous_heads_of θ b (continuous_attWeights_of θ hε hεq Λ t b continuous_id r)
      (continuous_attRead_of θ hε Λ t continuous_id)).mul continuous_const) hh

/-- A SwiGLU layer does not change the limit of the hidden states. -/
private theorem tendsto_stepSwiglu_small (hε : 0 < N.ε) (b : Fin N.B)
    (hh : Tendsto h (𝓝[≠] 0) (𝓝 h₀)) :
    Tendsto (fun δ => stepSwiglu (small δ θ) Λ t b (h δ)) (𝓝[≠] 0) (𝓝 h₀) := by
  refine tendsto_pi_nhds.2 fun r => ?_
  simp only [stepSwiglu_small θ]
  have hv : Continuous fun h : Fin Λ.n → Fin N.d → ℝ => mlpRead θ (time Λ t r) (h r) :=
    (continuous_lnRow_of hε (continuous_apply r)).mul continuous_const
  exact tendsto_add_smul (f := fun h : Fin Λ.n → Fin N.d → ℝ => h r) (continuous_apply r)
    ((continuous_units_of θ b (continuous_gateNums_of θ b hv) hv).mul continuous_const) hh

/-- A later attention layer adds `attentionDir` to the limit of the derivatives. -/
private theorem tendsto_stepAttentionDir_small (hε : 0 < N.ε) (hεq : 0 < N.εq) {b : Fin N.B}
    (hb : b ≠ 0) (hh : Tendsto h (𝓝[≠] 0) (𝓝 h₀)) (hh' : Tendsto h' (𝓝[≠] 0) (𝓝 h₀')) :
    Tendsto (fun δ => stepAttentionDir (small δ θ) (smallDir δ η) Λ t b (h δ) (h' δ)) (𝓝[≠] 0)
      (𝓝 fun r => h₀' r + attentionDir θ η Λ t 1 b (attWeights θ Λ t b h₀ r) h₀ r) := by
  refine tendsto_pi_nhds.2 fun r => ?_
  -- what the layer reads, its derivative and the attention weights are continuous in `(h, h')`
  have hv := continuous_attRead_of θ hε Λ t
    (continuous_fst (X := Fin Λ.n → Fin N.d → ℝ) (Y := Fin Λ.n → Fin N.d → ℝ))
  have hv' := continuous_attReadDir_of θ η hε Λ t
    (continuous_fst (X := Fin Λ.n → Fin N.d → ℝ) (Y := Fin Λ.n → Fin N.d → ℝ)) continuous_snd
  have hπ := continuous_attWeights_of θ hε hεq Λ t b
    (continuous_fst (X := Fin Λ.n → Fin N.d → ℝ) (Y := Fin Λ.n → Fin N.d → ℝ)) r
  have hπi := fun i => (continuous_apply i).comp hπ
  have h1 := tendsto_add_smul
    (f := fun p : (Fin Λ.n → Fin N.d → ℝ) × (Fin Λ.n → Fin N.d → ℝ) =>
      p.2 r + attentionDir θ η Λ t 1 b (attWeights θ Λ t b p.1 r) p.1 r)
    (R := fun p => headsDir θ 0 b (attWeights θ Λ t b p.1 r)
            (fun i => softmaxDir (attWeights θ Λ t b p.1 r i)
              (scoreDir θ 0 Λ b i (attRead θ Λ t p.1) (attReadDir θ η Λ t p.1 p.2) r))
            (attRead θ Λ t p.1) (attReadDir θ η Λ t p.1 p.2) * gates θ 1 (time Λ t r)
          + heads θ b (attWeights θ Λ t b p.1 r) (attRead θ Λ t p.1)
            * gatesDir θ η 1 (time Λ t r))
    (((continuous_apply r).comp continuous_snd).add
      ((continuous_headsDir_of θ η b hπ (continuous_pi fun i => continuous_softmaxDir_of (hπi i)
        (continuous_const.mul (continuous_scoreDir_of θ η hεq Λ b i hv continuous_const r)))
          hv continuous_const).mul continuous_const))
    (((continuous_headsDir_of θ 0 b hπ (continuous_pi fun i => continuous_softmaxDir_of (hπi i)
      (continuous_scoreDir_of θ 0 hεq Λ b i hv hv' r)) hv hv').mul continuous_const).add
        ((continuous_heads_of θ b hπ hv).mul continuous_const))
    (hh.prodMk_nhds hh')
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (stepAttentionDir_small θ η hδ hb Λ t (h δ) (h' δ) r).symm

/-- A SwiGLU layer adds `swigluDir` to the limit of the derivatives. -/
private theorem tendsto_stepSwigluDir_small (hε : 0 < N.ε) (b : Fin N.B)
    (hh : Tendsto h (𝓝[≠] 0) (𝓝 h₀)) (hh' : Tendsto h' (𝓝[≠] 0) (𝓝 h₀')) :
    Tendsto (fun δ => stepSwigluDir (small δ θ) (smallDir δ η) Λ t b (h δ) (h' δ)) (𝓝[≠] 0)
      (𝓝 fun r => h₀' r + swigluDir θ η (time Λ t r) 1 b
        (gateNums θ b (mlpRead θ (time Λ t r) (h₀ r))) (h₀ r)) := by
  refine tendsto_pi_nhds.2 fun r => ?_
  -- the row, what the layer reads and the numbers of the gates are continuous in `(h, h')`
  have hr : Continuous fun p : (Fin Λ.n → Fin N.d → ℝ) × (Fin Λ.n → Fin N.d → ℝ) => p.1 r :=
    (continuous_apply r).comp continuous_fst
  have hr' : Continuous fun p : (Fin Λ.n → Fin N.d → ℝ) × (Fin Λ.n → Fin N.d → ℝ) => p.2 r :=
    (continuous_apply r).comp continuous_snd
  have hv : Continuous fun p : (Fin Λ.n → Fin N.d → ℝ) × (Fin Λ.n → Fin N.d → ℝ) =>
      mlpRead θ (time Λ t r) (p.1 r) := (continuous_lnRow_of hε hr).mul continuous_const
  have hp : Continuous fun p : (Fin Λ.n → Fin N.d → ℝ) × (Fin Λ.n → Fin N.d → ℝ) =>
      lnRow N.ε (p.1 r) * (φ θ (time Λ t r) ᵥ* mM η 2) :=
    (continuous_lnRow_of hε hr).mul continuous_const
  have hw : Continuous fun p : (Fin Λ.n → Fin N.d → ℝ) × (Fin Λ.n → Fin N.d → ℝ) =>
      restRead θ η (time Λ t r) (p.1 r) (p.2 r) :=
    ((continuous_lnDir_of hε hr hr').mul continuous_const).add
      ((continuous_lnRow_of hε hr).mul continuous_const)
  have hy := continuous_gateNums_of θ b hv
  have hyj := fun j => (continuous_apply j).comp hy
  have h1 := tendsto_add_smul
    (f := fun p : (Fin Λ.n → Fin N.d → ℝ) × (Fin Λ.n → Fin N.d → ℝ) =>
      p.2 r + swigluDir θ η (time Λ t r) 1 b
        (gateNums θ b (mlpRead θ (time Λ t r) (p.1 r))) (p.1 r))
    (R := fun p => unitsDir θ 0 b (gateNums θ b (mlpRead θ (time Λ t r) (p.1 r)))
            (fun j => gateNums θ b (mlpRead θ (time Λ t r) (p.1 r)) j
              * (1 - gateNums θ b (mlpRead θ (time Λ t r) (p.1 r)) j)
              * gateArgDir θ 0 b (mlpRead θ (time Λ t r) (p.1 r))
                (restRead θ η (time Λ t r) (p.1 r) (p.2 r)) j)
            (mlpRead θ (time Λ t r) (p.1 r)) (restRead θ η (time Λ t r) (p.1 r) (p.2 r))
              * gates θ 3 (time Λ t r)
          + units θ b (gateNums θ b (mlpRead θ (time Λ t r) (p.1 r)))
              (mlpRead θ (time Λ t r) (p.1 r))
            * fun j => (1 - Real.tanh (mod θ 3 (time Λ t r) j) ^ 2)
              * (φDir θ η (time Λ t r) ᵥ* mM θ 3) j)
    (hr'.add (((continuous_unitsDir_of θ η b hy (continuous_pi fun j =>
      ((hyj j).mul (continuous_const.sub (hyj j))).mul (continuous_const.mul
        (continuous_gateArgDir_of θ η b hv hp j))) hv hp).mul continuous_const).add
          ((continuous_units_of θ b hy hv).mul continuous_const)))
    (((continuous_unitsDir_of θ 0 b hy (continuous_pi fun j =>
      ((hyj j).mul (continuous_const.sub (hyj j))).mul
        (continuous_gateArgDir_of θ 0 b hv hw j)) hv hw).mul continuous_const).add
          ((continuous_units_of θ b hy hv).mul continuous_const))
    (hh.prodMk_nhds hh')
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (stepSwigluDir_small θ η hδ Λ t b (h δ) (h' δ) r).symm

variable (θ η Λ t)

/-- What the block `b` adds to the limit of the derivatives, at the hidden states `h` after the
first layer. -/
private noncomputable def blockTerm (h : Fin Λ.n → Fin N.d → ℝ) (b : Fin N.B) (r : Fin Λ.n) :
    Fin N.d → ℝ :=
  (if b = 0 then 0 else attentionDir θ η Λ t 1 b (attWeights θ Λ t b h r) h r)
    + swigluDir θ η (time Λ t r) 1 b (gateNums θ b (mlpRead θ (time Λ t r) (h r))) (h r)

omit [NeZero N.B] in
/-- The sum over the first `b + 1` blocks. -/
private theorem sum_blocks_succ {F : Type*} [AddCommMonoid F] (f : Fin N.B → F) {b : ℕ}
    (hb : b < N.B) : ∑ b' : Fin N.B, (if (b' : ℕ) < b + 1 then f b' else 0)
      = (∑ b' : Fin N.B, if (b' : ℕ) < b then f b' else 0) + f ⟨b, hb⟩ := by
  have h1 : ∀ b' : Fin N.B, (if (b' : ℕ) < b + 1 then f b' else 0)
      = (if (b' : ℕ) < b then f b' else 0) + if b' = ⟨b, hb⟩ then f b' else 0 := fun b' => by
    by_cases h2 : (b' : ℕ) < b
    · have h3 : b' ≠ ⟨b, hb⟩ := fun h => by
        rw [h] at h2
        exact lt_irrefl _ h2
      rw [ite_eq_left h2, ite_eq_left (Nat.lt_succ_of_lt h2), ite_eq_right h3, add_zero]
    · by_cases h3 : b' = ⟨b, hb⟩
      · subst h3
        simp
      · have h4 : ¬ (b' : ℕ) < b + 1 := fun h => h3 (Fin.ext (by
          show (b' : ℕ) = b
          omega))
        rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, add_zero]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The limits after `b + 1` blocks:** the hidden states tend to those after the first attention
layer, and to the derivative every block adds its term. -/
private theorem tendsto_hidden_small (hε : 0 < N.ε) (hεq : 0 < N.εq) (u : Tokens N Λ.n)
    (r₀ : Fin Λ.n) (b : ℕ) (hb : b + 1 ≤ N.B) :
    Tendsto (fun δ => hidden (small δ θ) (input Λ u t r₀) (b + 1) hb) (𝓝[≠] 0)
        (𝓝 (stepAttention θ Λ t 0 (rows θ Λ u)))
      ∧ Tendsto (fun δ => hiddenDir (small δ θ) (smallDir δ η) Λ t u r₀ (b + 1) hb) (𝓝[≠] 0)
        (𝓝 fun r => stepAttentionDir θ η Λ t 0 (rows θ Λ u) (rowsDir θ η Λ u) r
          + ∑ b' : Fin N.B, if (b' : ℕ) < b + 1
            then blockTerm θ η Λ t (stepAttention θ Λ t 0 (rows θ Λ u)) b' r else 0) := by
  induction b with
  | zero =>
    -- the first attention layer does not depend on `δ`
    have h0 : (⟨0, hb⟩ : Fin N.B) = 0 := Fin.ext (by simp)
    have h1 : ∀ δ : ℝ, hidden (small δ θ) (input Λ u t r₀) (0 + 1) hb
        = stepSwiglu (small δ θ) Λ t ⟨0, hb⟩ (stepAttention θ Λ t 0 (rows θ Λ u)) := fun δ => by
      show stepSwiglu (small δ θ) Λ t ⟨0, hb⟩ (stepAttention (small δ θ) Λ t ⟨0, hb⟩
        (rows (small δ θ) Λ u)) = _
      rw [h0, rows_small, stepAttention_small_zero]
    have h2 : ∀ δ : ℝ, hiddenDir (small δ θ) (smallDir δ η) Λ t u r₀ (0 + 1) hb
        = stepSwigluDir (small δ θ) (smallDir δ η) Λ t ⟨0, hb⟩ (stepAttention θ Λ t 0 (rows θ Λ u))
          (stepAttentionDir θ η Λ t 0 (rows θ Λ u) (rowsDir θ η Λ u)) := fun δ => by
      show stepSwigluDir (small δ θ) (smallDir δ η) Λ t ⟨0, hb⟩ (stepAttention (small δ θ) Λ t
        ⟨0, hb⟩ (rows (small δ θ) Λ u)) (stepAttentionDir (small δ θ) (smallDir δ η) Λ t ⟨0, hb⟩
          (rows (small δ θ) Λ u) (rowsDir (small δ θ) (smallDir δ η) Λ u)) = _
      rw [h0, rows_small, rowsDir_small, stepAttention_small_zero, stepAttentionDir_small_zero]
    simp only [h1, h2]
    refine ⟨tendsto_stepSwiglu_small hε _ tendsto_const_nhds, ?_⟩
    have h3 := tendsto_stepSwigluDir_small (θ := θ) (η := η) (Λ := Λ) (t := t) hε ⟨0, hb⟩
      (tendsto_const_nhds (x := stepAttention θ Λ t 0 (rows θ Λ u)))
      (tendsto_const_nhds (x := stepAttentionDir θ η Λ t 0 (rows θ Λ u) (rowsDir θ η Λ u)))
    simp only [sum_blocks_succ _ (Nat.lt_of_succ_le hb), Nat.not_lt_zero, ite_false,
      Finset.sum_const_zero, zero_add, blockTerm, h0, ite_true]
    rw [h0] at h3
    exact h3
  | succ b ih =>
    -- a later block
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hb)
    have h0 : (⟨b + 1, hb⟩ : Fin N.B) ≠ 0 := fun h => by
      have h3 := congrArg Fin.val h
      simp at h3
    have h3 := tendsto_stepAttention_small (θ := θ) (Λ := Λ) (t := t) hε hεq h0 h1
    have h4 := tendsto_stepAttentionDir_small (θ := θ) (η := η) (Λ := Λ) (t := t) hε hεq h0 h1 h2
    refine ⟨tendsto_stepSwiglu_small hε ⟨b + 1, hb⟩ h3, ?_⟩
    have h5 := tendsto_stepSwigluDir_small (θ := θ) (η := η) (Λ := Λ) (t := t) hε ⟨b + 1, hb⟩ h3 h4
    simp only [sum_blocks_succ _ (Nat.lt_of_succ_le hb), blockTerm, h0, ite_false]
    simp only [add_assoc, blockTerm] at h5 ⊢
    exact h5

/-- The attention weights of the first layer. -/
private theorem firstWeights_one (u : Tokens N Λ.n) :
    firstWeights θ Λ u t 1 = attWeights θ Λ t 0 (rows θ Λ u) := by
  funext r i
  simp only [firstWeights, one_mul]
  rfl

/-- The hidden states after the first layer. -/
private theorem state₁_one (u : Tokens N Λ.n) :
    state₁ θ Λ u t (firstWeights θ Λ u t 1) = stepAttention θ Λ t 0 (rows θ Λ u) := by
  rw [firstWeights_one]
  rfl

/-- The derivative of the hidden states after the first layer. -/
private theorem state₁Dir_one (u : Tokens N Λ.n) :
    state₁Dir θ η Λ u t 1 (firstWeights θ Λ u t 1)
      = stepAttentionDir θ η Λ t 0 (rows θ Λ u) (rowsDir θ η Λ u) := by
  rw [firstWeights_one]
  funext r
  simp only [state₁Dir, one_mul]
  rfl

end SmallLimit

section Limit

variable (θ η : N.Wts) (Λ : Layout) (u : Tokens N Λ.n) (t : ℝ)

/-- **Small writes:** the derivative of the output at the weights `small δ θ` along `smallDir δ η`
tends to `limitDir` as `δ → 0`. -/
theorem tendsto_fderiv_eval (hε : 0 < N.ε) (hεq : 0 < N.εq)
    (hact : AnalyticOnNhd ℝ N.act Set.univ) (r : Fin Λ.n) :
    Tendsto (fun δ : ℝ => fderiv ℝ (fun θ => eval θ (input Λ u t r)) (small δ θ) (smallDir δ η))
      (𝓝[≠] 0) (𝓝 (limitDir θ η Λ u t 1 1 r (realNumbers θ Λ u t 1 1))) := by
  -- the hidden states and their derivatives after all blocks
  obtain ⟨B, hB⟩ : ∃ B, N.B = B + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N.B)
  have h1 : Tendsto (fun δ => hidden (small δ θ) (input Λ u t r) N.B le_rfl) (𝓝[≠] 0)
        (𝓝 (stepAttention θ Λ t 0 (rows θ Λ u)))
      ∧ Tendsto (fun δ => hiddenDir (small δ θ) (smallDir δ η) Λ t u r N.B le_rfl) (𝓝[≠] 0)
        (𝓝 fun r => stepAttentionDir θ η Λ t 0 (rows θ Λ u) (rowsDir θ η Λ u) r
          + ∑ b, blockTerm θ η Λ t (stepAttention θ Λ t 0 (rows θ Λ u)) b r) := by
    have h2 := tendsto_hidden_small θ η Λ t hε hεq u r B hB.ge
    have h3 : ∀ b : Fin N.B, (b : ℕ) < B + 1 := fun b => hB ▸ b.2
    simp only [h3, ite_true] at h2
    have h4 : ∀ (n : ℕ) (hn : n ≤ N.B), n = N.B → (∀ ζ : N.Wts,
        hidden ζ (input Λ u t r) n hn = hidden ζ (input Λ u t r) N.B le_rfl)
          ∧ ∀ ζ ξ : N.Wts, hiddenDir ζ ξ Λ t u r n hn = hiddenDir ζ ξ Λ t u r N.B le_rfl := by
      intro n hn h
      subst h
      exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    simp only [(h4 _ hB.ge hB.symm).1, (h4 _ hB.ge hB.symm).2] at h2
    exact h2
  -- the readout is continuous
  have h2 := ((continuous_outDir_of θ η hε t continuous_fst continuous_snd).tendsto _).comp
    ((tendsto_pi_nhds.1 h1.1 r).prodMk_nhds (tendsto_pi_nhds.1 h1.2 r))
  simp only [fderiv_eval_eq _ _ Λ t hε hεq hact, outDir_small]
  suffices h6 : limitDir θ η Λ u t 1 1 r (realNumbers θ Λ u t 1 1) = outDir θ η t
      (stepAttention θ Λ t 0 (rows θ Λ u) r)
      (stepAttentionDir θ η Λ t 0 (rows θ Λ u) (rowsDir θ η Λ u) r
        + ∑ b, blockTerm θ η Λ t (stepAttention θ Λ t 0 (rows θ Λ u)) b r) by
    rw [h6]
    exact h2
  -- the numbers of the layers
  have h3 : (realNumbers θ Λ u t 1 1).1 0 = firstWeights θ Λ u t 1 := by
    funext r i
    simp only [realNumbers, ite_true, Pi.one_apply]
  have h4 : ∀ b r, b ≠ 0 → (realNumbers θ Λ u t 1 1).1 b r
      = attWeights θ Λ t b (stepAttention θ Λ t 0 (rows θ Λ u)) r := fun b r hb => by
    funext i
    simp only [realNumbers, hb, ite_false, Pi.one_apply, one_mul, state₁_one]
    rfl
  have h5 : ∀ b r, (realNumbers θ Λ u t 1 1).2 b r = gateNums θ b
      (mlpRead θ (time Λ t r) (stepAttention θ Λ t 0 (rows θ Λ u) r)) := fun b r => by
    funext j
    simp only [realNumbers, Pi.one_apply, one_mul, state₁_one]
    rfl
  rw [limitDir, h3, state₁_one]
  simp only [Pi.one_apply, state₁Dir_one, h5, blockTerm, Finset.sum_add_distrib, add_assoc]
  congr 3
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b = 0
  · rw [ite_eq_left hb, ite_eq_left hb]
  · rw [ite_eq_right hb, ite_eq_right hb, h4 b r hb]

end Limit

/-! ### Larger gains and gates -/

/-- **The rescaled weights:** in the block `b` the gain `γ_Q` is multiplied by `l b`, the gate
columns by `m b`, and the output rows are divided by `m b`. -/
noncomputable def scaleWts (l m : Fin N.B → ℝ) (θ : N.Wts) : N.Wts
  | .gQ b x => l b * θ (.gQ b x)
  | .gate b a j => m b * θ (.gate b a j)
  | .output b j a => (m b)⁻¹ * θ (.output b j a)
  | e => θ e

/-! ### The limit at the rescaled weights -/

section Scale

variable (l m : Fin N.B → ℝ) (θ η : N.Wts)

omit [NeZero N.B] in
/-- The derivative of the rescaled weights along a curve of weights. -/
private theorem hasDerivAt_scaleWts {Θ : ℝ → N.Wts} {s : ℝ} (hΘ : HasDerivAt Θ η s) :
    HasDerivAt (fun s => scaleWts l m (Θ s)) (scaleWts l m η) s := by
  refine hasDerivAt_pi.2 fun e => ?_
  cases e <;> first
    | exact hasDerivAt_pi.1 hΘ _
    | exact (hasDerivAt_pi.1 hΘ _).const_mul _

omit [NeZero N.B] in
/-- The scores of the block `b` are multiplied by `l b`. -/
theorem score_scaleWts (Λ : Layout) (b : Fin N.B) (i : Fin N.H) (v : Fin Λ.n → Fin N.d → ℝ)
    (r q : Fin Λ.n) : score (scaleWts l m θ) Λ b i v r q = l b * score θ Λ b i v r q := by
  -- the gain `γ_Q` enters as a factor
  have h1 : ∀ (R : Matrix N.Head N.Head ℝ) (w : ScoreWts (Fin N.d) N.Head) (c : ℝ)
      (a a' : Fin N.d → ℝ), qkScore N.εq R (w.1, (c • w.2.1, w.2.2)) a a'
        = c * qkScore N.εq R w a a' := fun R w c a a' => by
    simp only [qkScore, mul_smul_comm, smul_vecMul, smul_dotProduct, smul_eq_mul]
  rw [score, score, ← mul_div_assoc, ← h1]
  rfl

omit [NeZero N.B] in
/-- The derivatives of the scores of the block `b` are multiplied by `l b`. -/
theorem scoreDir_scaleWts (hεq : 0 < N.εq) (Λ : Layout) (b : Fin N.B) (i : Fin N.H)
    (v v' : Fin Λ.n → Fin N.d → ℝ) (r q : Fin Λ.n) :
    scoreDir (scaleWts l m θ) (scaleWts l m η) Λ b i v v' r q
      = l b * scoreDir θ η Λ b i v v' r q := by
  -- the weights and the rows move along lines
  have hline : HasDerivAt (fun s : ℝ => θ + s • η) η 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const η).const_add θ).congr_deriv (one_smul ℝ η)
  have hv : HasDerivAt (fun s : ℝ => v + s • v') v' 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v').const_add v).congr_deriv (one_smul ℝ v')
  have h1 := hasDerivAt_pi.1
    (hasDerivAt_score hεq (hasDerivAt_scaleWts l m η hline) Λ b i hv r) q
  have h2 := (hasDerivAt_pi.1 (hasDerivAt_score hεq hline Λ b i hv r) q).const_mul (l b)
  simp only [score_scaleWts] at h1
  simpa only [zero_smul, add_zero] using h1.unique h2

omit [NeZero N.B] in
/-- The derivatives of the arguments of the gates of the block `b` are multiplied by `m b`. -/
theorem gateArgDir_scaleWts (b : Fin N.B) (v v' : Fin N.d → ℝ) (j : Fin N.hid) :
    gateArgDir (scaleWts l m θ) (scaleWts l m η) b v v' j = m b * gateArgDir θ η b v v' j := by
  have h1 : ∀ ζ : N.Wts, (mGate (scaleWts l m ζ) b)ᵀ j = m b • (mGate ζ b)ᵀ j := fun _ => rfl
  rw [gateArgDir, h1, h1, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_add]
  rfl

omit [NeZero N.B] in
/-- The output of a SwiGLU layer at given numbers does not change. -/
theorem units_scaleWts {b : Fin N.B} (hm : m b ≠ 0) (y : Fin N.hid → ℝ) (v : Fin N.d → ℝ) :
    units (scaleWts l m θ) b y v = units θ b y v := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (mGate (scaleWts l m θ) b)ᵀ j = m b • (mGate θ b)ᵀ j := rfl
  have h2 : mOutput (scaleWts l m θ) b j = (m b)⁻¹ • mOutput θ b j := rfl
  have h3 : mValue (scaleWts l m θ) b = mValue θ b := rfl
  rw [h1, h2, h3, dotProduct_smul, smul_smul, smul_eq_mul]
  congr 1
  field_simp

omit [NeZero N.B] in
/-- The derivative of a SwiGLU layer at given numbers `y` and `y'` does not change. -/
theorem unitsDir_scaleWts {b : Fin N.B} (hm : m b ≠ 0) (y y' : Fin N.hid → ℝ)
    (v v' : Fin N.d → ℝ) :
    unitsDir (scaleWts l m θ) (scaleWts l m η) b y y' v v' = unitsDir θ η b y y' v v' := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ ζ : N.Wts, (mGate (scaleWts l m ζ) b)ᵀ j = m b • (mGate ζ b)ᵀ j := fun _ => rfl
  have h2 : ∀ ζ : N.Wts, mOutput (scaleWts l m ζ) b j = (m b)⁻¹ • mOutput ζ b j := fun _ => rfl
  have h3 : ∀ ζ : N.Wts, mValue (scaleWts l m ζ) b = mValue ζ b := fun _ => rfl
  simp only [h1, h2, h3, dotProduct_smul, smul_smul, smul_eq_mul]
  congr 2 <;> field_simp

/-- The hidden states after the first layer do not change, for given attention weights. -/
theorem state₁_scaleWts (Λ : Layout) (u : Tokens N Λ.n) (t : ℝ) :
    state₁ (scaleWts l m θ) Λ u t = state₁ θ Λ u t := rfl

/-- Their derivative: the scores move `l 0` times as much. -/
theorem state₁Dir_scaleWts (hεq : 0 < N.εq) (Λ : Layout) (u : Tokens N Λ.n) (t : ℝ) :
    state₁Dir (scaleWts l m θ) (scaleWts l m η) Λ u t 1 = state₁Dir θ η Λ u t (l 0) := by
  funext π r
  simp only [state₁Dir, scoreDir_scaleWts l m θ η hεq, one_mul]
  rfl

omit [NeZero N.B] in
/-- The derivative of a later attention layer: the scores move `l b` times as much. -/
theorem attentionDir_scaleWts (hεq : 0 < N.εq) (Λ : Layout) (t : ℝ) (b : Fin N.B)
    (π : Fin N.H → Fin Λ.n → ℝ) (h : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) :
    attentionDir (scaleWts l m θ) (scaleWts l m η) Λ t 1 b π h r
      = attentionDir θ η Λ t (l b) b π h r := by
  simp only [attentionDir, scoreDir_scaleWts l m θ η hεq, one_mul]
  rfl

omit [NeZero N.B] in
/-- The derivative of a SwiGLU layer: the arguments of the gates move `m b` times as much. -/
theorem swigluDir_scaleWts (t : ℝ) {b : Fin N.B} (hm : m b ≠ 0) (y : Fin N.hid → ℝ)
    (h : Fin N.d → ℝ) : swigluDir (scaleWts l m θ) (scaleWts l m η) t 1 b y h
      = swigluDir θ η t (m b) b y h := by
  simp only [swigluDir, unitsDir_scaleWts l m θ η hm, units_scaleWts l m θ hm,
    gateArgDir_scaleWts, one_mul]
  rfl

end Scale

/-- The limit of the derivative at the rescaled weights along the rescaled direction. -/
theorem limitDir_scaleWts (hεq : 0 < N.εq) {l m : Fin N.B → ℝ} (hm : ∀ b, m b ≠ 0) (θ η : N.Wts)
    (Λ : Layout) (u : Tokens N Λ.n) (t : ℝ) (r : Fin Λ.n) (w : Numbers N Λ.n) :
    limitDir (scaleWts l m θ) (scaleWts l m η) Λ u t 1 1 r w = limitDir θ η Λ u t l m r w := by
  have h1 : ∀ h h', outDir (scaleWts l m θ) (scaleWts l m η) t h h' = outDir θ η t h h' :=
    fun _ _ => rfl
  simp only [limitDir, h1, state₁_scaleWts, Pi.one_apply, state₁Dir_scaleWts l m θ η hεq,
    attentionDir_scaleWts l m θ η hεq, swigluDir_scaleWts l m θ η _ (hm _)]

/-- The numbers of the layers at the rescaled weights. -/
theorem realNumbers_scaleWts (l m : Fin N.B → ℝ) (θ : N.Wts) (Λ : Layout)
    (u : Tokens N Λ.n) (t : ℝ) :
    realNumbers (scaleWts l m θ) Λ u t 1 1 = realNumbers θ Λ u t l m := by
  -- the first layer
  have h1 : firstWeights (scaleWts l m θ) Λ u t 1 = firstWeights θ Λ u t (l 0) := by
    funext r i
    simp only [firstWeights, score_scaleWts, one_mul]
    rfl
  refine Prod.ext (funext fun b => funext fun r => funext fun i => ?_)
    (funext fun b => funext fun r => funext fun j => ?_)
  · simp only [realNumbers, Pi.one_apply, h1, state₁_scaleWts, score_scaleWts, one_mul]
    rfl
  · simp only [realNumbers, Pi.one_apply, h1, state₁_scaleWts, one_mul]
    -- the gate columns grow by the factor `m b`
    have h2 : (mGate (scaleWts l m θ) b)ᵀ j = m b • (mGate θ b)ᵀ j := rfl
    rw [h2, dotProduct_smul, smul_eq_mul]
    rfl

end Diffusion.Qwen21.Design
