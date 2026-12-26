import LinearHybrid.Layers.ReducedParts

/-!
# The exact reduction of a layer

The parts of a layer (`LinearHybrid/Layers/ReducedParts.lean`) put together: every layer with output
gates, and the MLP layers, are `Reducible`.

* `gated_reducible`: a memory, output gates `g_t ⊙ p_t`, and the write.
* `gatedNorm_reducible`: an output normalization after the gates, as in Mamba-2.
* `mlpLayer_reducible`, `gatedLayer_reducible`: the MLP layers. "For the other layers see" Appendix
  B of the companion paper: layers with `tanh` and GELU have no maps, and in a SwiGLU or GeGLU layer
  the first entry of the second column of every hidden unit becomes `1`.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

variable {d N : ℕ} {T J : Type} [Fintype J]

/-- **A layer with output gates** (Gated DeltaNet, Kimi Delta Attention, Mamba-3, and softmax
attention with an output gate). -/
theorem gated_reducible {K : Core T J} {G : Gate J} {E : Entries (K.Wt (Fin d))}
    {E' : Entries (G.Wt (Fin d))} (hK : K.Scaled E) (hG : G.Strict E') (act : Act)
    (num : J → Fin N) : Reducible (gated (d := Fin d) K G act) (E.prod E') num := by
  refine Reducible.of_diagonal (s := gated (d := Fin d) K G act)
    ((ReducibleBy.prod hK hG).mono ?_) num
  rintro B x x' ⟨⟨a, h1, h2⟩, h3⟩
  refine ⟨a, h1, fun v t (j : J) => ?_⟩
  have h4 : v * B * G.col x.2 = v * G.col x'.2 := by rw [h3, Matrix.mul_assoc]
  show act.fn ((v * B * G.col x.2) t j) * K.val x.1 (v * B) t j
    = a j * (act.fn ((v * G.col x'.2) t j) * K.val x'.1 v t j)
  rw [h4, h2]
  ring

/-- **A layer with an output normalization after the gates** (Mamba-2): all gains become `1`. -/
theorem gatedNorm_reducible {B' : Type} [DecidableEq B'] {K : Core T J} {G : Gate J}
    {E : Entries (K.Wt (Fin d))} {E' : Entries (G.Wt (Fin d))} (hK : K.Strict E) (hG : G.Strict E')
    (act : Act) (grp : J → B') (ε : B' → ℝ) (num : J → Fin N) :
    Reducible (gatedNorm (d := Fin d) K G act grp ε)
      ((E.prod E').prod (.row (id : J → J) fun _ => 1)) num := by
  refine Reducible.of_diagonal (s := gatedNorm (d := Fin d) K G act grp ε)
    (((ReducibleBy.prod hK hG).prod (reducibleBy_ones J)).mono ?_) num
  rintro B x x' ⟨⟨h1, h2⟩, h3, h4⟩
  refine ⟨x.2, h3, fun v t (j : J) => ?_⟩
  have h5 : v * B * G.col x.1.2 = v * G.col x'.1.2 := by rw [h2, Matrix.mul_assoc]
  have h6 : x'.2 j = 1 := congrFun h4 j
  show x.2 j * rmsGroups grp ε (fun l => act.fn ((v * B * G.col x.1.2) t l)
      * K.val x.1.1 (v * B) t l) j
    = x.2 j * (x'.2 j * rmsGroups grp ε (fun l => act.fn ((v * G.col x'.1.2) t l)
      * K.val x'.1.1 v t l) j)
  rw [h5, h1 v, h6, one_mul]

/-- **An MLP layer** with `tanh` or GELU has no maps, and no entries become fixed. -/
theorem mlpLayer_reducible (σ : ℝ → ℝ) (num : J → Fin N) :
    Reducible (mlpLayer T (Fin d) σ J) .none num := by
  refine Reducible.of_diagonal (s := mlpLayer T (Fin d) σ J) (.free fun B
    (W : Matrix (Fin d) J ℝ) => ⟨(B * W : Matrix (Fin d) J ℝ), fun _ => 1, fun _ => one_ne_zero,
      fun v t (j : J) => ?_⟩) num
  show σ ((v * B * W) t j) = 1 * σ ((v * (B * W)) t j)
  rw [one_mul, Matrix.mul_assoc]

/-- **A gated MLP layer:** the first entry of the second column of every hidden unit becomes `1`. -/
theorem gatedLayer_reducible (hd : 0 < d) (σ : ℝ → ℝ) (num : J → Fin N) :
    Reducible (gatedLayer T (Fin d) σ J)
      (.prod .none (.oneRow (id : J → J)) : Entries (Matrix (Fin d) J ℝ × Matrix (Fin d) J ℝ))
        num := by
  have h0 : ReducibleBy (d := d) (E := Matrix (Fin d) J ℝ) .none fun B W W' => W' = B * W :=
    .free fun B W => ⟨B * W, rfl⟩
  refine Reducible.of_diagonal (s := gatedLayer T (Fin d) σ J)
    ((h0.prod (reducibleBy_columns hd (id : J → J))).mono ?_) num
  rintro B x x' ⟨h1, b, h2, h3, -⟩
  refine ⟨fun j => (b j)⁻¹, fun j => inv_ne_zero (h2 j), fun v t (j : J) => ?_⟩
  have h4 : (v * x'.2) t j = b j * (v * (B * x.2)) t j := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (congrArg (v t i * ·) (h3 i j)).trans
      (mul_left_comm _ _ _)
  show σ ((v * B * x.1) t j) * (v * B * x.2) t j
    = (b j)⁻¹ * (σ ((v * x'.1) t j) * (v * x'.2) t j)
  rw [h4, h1, Matrix.mul_assoc, Matrix.mul_assoc]
  have := h2 j
  field_simp

end LinearHybrid
