import SkipsLean.EqualRows.StepRMS
import SkipsLean.EqualRows.DataMlpRMS
import SkipsLean.EqualRows.DataGatedRMS
import SkipsLean.PositionDepth.DataAttentionRMS

/-!
# Good weights stay good, one block earlier, for `ε > 0`

Paper (dimension paper), Appendix D, Proposition D.3 "The step": "Weights that are good at `k + 1`
become good at `k` with suitable weights of block `k + 1`", in the case (+), pre-RMSNorm with `ε >
0`, for every kind of block of the paper: attention with a position kernel and a bias on the
scores, `tanh`, GELU, SwiGLU and GeGLU. The number that comes with "good" (condition (G3)) grows by
`d (d - 1) / 2` and by `s`: `dim commutant(R) + d_h²` for each head, one for each hidden unit of a
gated block, the dimension of the symmetries inside the block for the kernels of the paper. The
later blocks and the readout are arbitrary: they only have to be good. The two ends (Lemma D.2) are
in `EqualRows/StepRMS.lean`.
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dIn] [Fintype dOut]

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: a row at which the later hidden states have no zero row is not zero. -/
private theorem ne_zero_grm {A : Arch T d L} {θ : Params A dIn dOut} {j : Fin (L + 1)} {v : d → ℝ}
    (h : NonzeroFrom A θ j (rowsEq T v)) (t : T) : v ≠ 0 := by
  rcases Fin.eq_castSucc_or_eq_last j with ⟨ℓ, rfl⟩ | rfl
  · exact ((nonzeroFrom_castSucc A θ ℓ _).1 h).1 t
  · exact (nonzeroFrom_last A θ _).1 h t

/-- **Proposition D.3 for `ε > 0`, attention blocks.** The tokens `s₁`, `s₂` that token `t` attends
to bound the directions between queries and keys by the matrices that commute with `R`. Without
rotary embeddings `K = 1` and `R = 1`, and `s₁ = s₂` is allowed; with rotary embeddings `R` is the
rotation by one position, and `s₁`, `s₂` are the two tokens before `t`. For these kernels the
matrices that commute with `R` are symmetries. The kernel is asked not to vanish at any two
different tokens; at a pair that the mask does not allow the block does not depend on it. -/
theorem GoodAt.exists_setBlock_attentionPos_rmsNorm {A : Arch T d L} {ε : ℝ} (hε : 0 < ε)
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    {θ : Params A dIn dOut} {k : Fin L} {v' : d → ℝ} {r : ℕ} (h : GoodAt A false θ k.succ v' r)
    (sees : T → T → Prop) [DecidableRel sees] (hrefl : ∀ t, sees t t) (H dh : Type) [Fintype H]
    [Fintype dh] [DecidableEq dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (hb : IsAttentionPosBlock A k sees H dh K b) (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t)
    (ht1 : sees t s₁) (ht2 : sees t s₂) (R : Matrix dh dh ℝ) (hR : IsUnit R.det)
    (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R) (hK0 : ∀ t' s', t' ≠ s' → K t' s' ≠ 0)
    (hdh : Fintype.card dh ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card H * Fintype.card dh) :
    ∃ (X : Matrix d (A.r k) ℝ) (V : Matrix (A.w k) d ℝ) (v : d → ℝ),
      GoodAt A false (θ.setBlock k X V) k.castSucc v (r + (Fintype.card d * (Fintype.card d - 1) / 2
        + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2))) := by
  have : Nonempty T := ⟨t⟩
  have hv' : v' ≠ 0 := ne_zero_grm h.nonzero t
  exact h.exists_setBlock_rmsNorm hε hχ hf hd fun O hO =>
    nonempty_blockDataRMS_attentionPos hε sees hrefl H dh K b hb t s₁ s₂ h1 h2 ht1 ht2 R hR hK1 hK2
      hK0 hd hdh hH v' hv' O hO

omit [DecidableEq T] in
/-- **Proposition D.3 for `ε > 0`, `tanh` blocks** with at least `d` hidden units. -/
theorem GoodAt.exists_setBlock_tanh_rmsNorm [Nonempty T] {A : Arch T d L} {ε : ℝ} (hε : 0 < ε)
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    {θ : Params A dIn dOut} {k : Fin L} {v' : d → ℝ} {r : ℕ} (h : GoodAt A false θ k.succ v' r)
    (hid : Type) [Fintype hid] (hb : IsMlpBlock A k Real.tanh hid)
    (hW : Fintype.card d ≤ Fintype.card hid) :
    ∃ (X : Matrix d (A.r k) ℝ) (V : Matrix (A.w k) d ℝ) (v : d → ℝ),
      GoodAt A false (θ.setBlock k X V) k.castSucc v
        (r + Fintype.card d * (Fintype.card d - 1) / 2) := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hv' : v' ≠ 0 := ne_zero_grm h.nonzero t₀
  exact h.exists_setBlock_rmsNorm hε hχ hf hd fun O hO =>
    nonempty_blockDataRMS_tanh hε hid hb hd hW v' hv' O hO

omit [DecidableEq T] in
/-- **Proposition D.3 for `ε > 0`, GELU blocks** with at least `d` hidden units. -/
theorem GoodAt.exists_setBlock_gelu_rmsNorm [Nonempty T] {A : Arch T d L} {ε : ℝ} (hε : 0 < ε)
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    {θ : Params A dIn dOut} {k : Fin L} {v' : d → ℝ} {r : ℕ} (h : GoodAt A false θ k.succ v' r)
    (hid : Type) [Fintype hid] (hb : IsMlpBlock A k gelu hid)
    (hW : Fintype.card d ≤ Fintype.card hid) :
    ∃ (X : Matrix d (A.r k) ℝ) (V : Matrix (A.w k) d ℝ) (v : d → ℝ),
      GoodAt A false (θ.setBlock k X V) k.castSucc v
        (r + Fintype.card d * (Fintype.card d - 1) / 2) := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hv' : v' ≠ 0 := ne_zero_grm h.nonzero t₀
  exact h.exists_setBlock_rmsNorm hε hχ hf hd fun O hO =>
    nonempty_blockDataRMS_gelu hε hid hb hd hW v' hv' O hO

omit [DecidableEq T] in
/-- **Proposition D.3 for `ε > 0`, SwiGLU blocks** with at least `d` hidden units. -/
theorem GoodAt.exists_setBlock_swiglu_rmsNorm [Nonempty T] {A : Arch T d L} {ε : ℝ} (hε : 0 < ε)
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    {θ : Params A dIn dOut} {k : Fin L} {v' : d → ℝ} {r : ℕ} (h : GoodAt A false θ k.succ v' r)
    (hid : Type) [Fintype hid] (hb : IsGatedBlock A k silu hid)
    (hW : Fintype.card d ≤ Fintype.card hid) :
    ∃ (X : Matrix d (A.r k) ℝ) (V : Matrix (A.w k) d ℝ) (v : d → ℝ),
      GoodAt A false (θ.setBlock k X V) k.castSucc v
        (r + (Fintype.card d * (Fintype.card d - 1) / 2 + Fintype.card hid)) := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hv' : v' ≠ 0 := ne_zero_grm h.nonzero t₀
  exact h.exists_setBlock_rmsNorm hε hχ hf hd fun O hO =>
    nonempty_blockDataRMS_swiglu hε hid hb hd hW v' hv' O hO

omit [DecidableEq T] in
/-- **Proposition D.3 for `ε > 0`, GeGLU blocks** with at least `d` hidden units. -/
theorem GoodAt.exists_setBlock_geglu_rmsNorm [Nonempty T] {A : Arch T d L} {ε : ℝ} (hε : 0 < ε)
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    {θ : Params A dIn dOut} {k : Fin L} {v' : d → ℝ} {r : ℕ} (h : GoodAt A false θ k.succ v' r)
    (hid : Type) [Fintype hid] (hb : IsGatedBlock A k gelu hid)
    (hW : Fintype.card d ≤ Fintype.card hid) :
    ∃ (X : Matrix d (A.r k) ℝ) (V : Matrix (A.w k) d ℝ) (v : d → ℝ),
      GoodAt A false (θ.setBlock k X V) k.castSucc v
        (r + (Fintype.card d * (Fintype.card d - 1) / 2 + Fintype.card hid)) := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hv' : v' ≠ 0 := ne_zero_grm h.nonzero t₀
  exact h.exists_setBlock_rmsNorm hε hχ hf hd fun O hO =>
    nonempty_blockDataRMS_geglu hε hid hb hd hW v' hv' O hO

end Skips
