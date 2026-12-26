import LinearHybrid.Layers.GatedForm
import LinearHybrid.Layers.GoodWeights
import LinearHybrid.Layers.OutputNorm

/-!
# The step of the proof of Theorem 4 for the new layers

The new layers are `Chained`: whatever comes after such a layer, there are weights of the layer with
which the induction of the proof of Theorem 4 goes on.

* `gated_chained_of_spans`: layers with `f_t = g_t ⊙ p_t` whose gates have at least `d` columns:
  Gated DeltaNet, Kimi Delta Attention as in Kimi K3, Mamba-3, softmax attention with an output
  gate.
* `gated_chained_of_sees`: layers with `f_t = g_t ⊙ p_t` and gates of any rank: Kimi Delta Attention
  as in Kimi Linear.
* `gatedNorm_chained`: layers with `f_t = γ ⊙ N(g_t ⊙ o_t)`: Mamba-2.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

variable {J d : Type} [Fintype J] [Fintype d] {G : Gate J} {a : Act} {s₁ s₂ : ℕ}

/-- A layer with at least `d ≥ 1` output channels has an output channel. -/
private theorem nonempty_of_card_le [Nonempty d] (hJ : Fintype.card d ≤ Fintype.card J) :
    Nonempty J :=
  Fintype.card_pos_iff.1 (Fintype.card_pos.trans_le hJ)

/-- **A layer with output gates whose columns span the space of the rows.** -/
theorem gated_chained_of_spans {T : Type} [Fintype T] [Nonempty T] [Nonempty d] {K : Core T J}
    (hK : K.Symmetric d s₁) (hKr : K.Rigid d s₁) (hvar : K.Varies d)
    (hG : AnalyticOnNhd ℝ G.up Set.univ) (hGr : G.Rigid d s₂) (hGs : G.Spans d)
    (hJ : Fintype.card d ≤ Fintype.card J) : Chained (gated (d := d) K G a) (s₁ + s₂) := by
  have hJ0 := nonempty_of_card_le hJ
  have hval : ∃ θ : K.Wt d, ∀ i : T × J, ∃ v, K.val θ v i.1 i.2 ≠ 0 := by
    obtain ⟨θ, -, h⟩ := hKr
    exact ⟨θ, fun i => h i.1 i.2⟩
  exact (gatedForm_gated (d := d) (a := a) hK.analytic hG).chained (gated_analytic hK.analytic hG)
    hK.analytic hG rowMap_id (exists_goodWeights hK.analytic hG rowMap_id
      (generically_goodCore hK hKr hvar) hGr hJ (exists_push_of_spans hval hK.analytic hGs))

/-- **A layer with output gates of any rank** whose memory sees all motions of the input. -/
theorem gated_chained_of_sees {n : ℕ} [Nonempty (Fin n)] [Nonempty d] {K : Core (Fin n) J}
    (hK : K.Symmetric d s₁) (hKr : K.Rigid d s₁) (hvar : K.Varies d) (hc : K.Causal) (hs : K.Sees d)
    (hG : AnalyticOnNhd ℝ G.up Set.univ) (hGr : G.Rigid d s₂)
    (hJ : Fintype.card d ≤ Fintype.card J) : Chained (gated (d := d) K G a) (s₁ + s₂) := by
  have hJ0 := nonempty_of_card_le hJ
  obtain ⟨φ, -, y, hy, -⟩ := id hGr
  exact (gatedForm_gated (d := d) (a := a) hK.analytic hG).chained (gated_analytic hK.analytic hG)
    hK.analytic hG rowMap_id (exists_goodWeights hK.analytic hG rowMap_id
      (generically_goodCore hK hKr hvar) hGr hJ (exists_push_of_sees hK.analytic hc hs rowMap_id
        fun j => (hy j).ne'))

/-- **A layer with a normalization after the output gates.** The gains add one symmetry for every
output channel. -/
theorem gatedNorm_chained {n : ℕ} [Nonempty (Fin n)] [Nonempty d] {B : Type} [DecidableEq B]
    {grp : J → B} {ε : B → ℝ} {K : Core (Fin n) J} (hK : K.Fixed d s₁) (hKr : K.Rigid d s₁)
    (hvar : K.Varies d) (hc : K.Causal) (hs : K.Sees d) (hG : G.Symmetric d s₂) (hGr : G.Rigid d s₂)
    (hJ : Fintype.card d ≤ Fintype.card J) (hε : ∀ b, 0 < ε b) :
    Chained (gatedNorm (d := d) K G a grp ε) (s₁ + s₂ + Fintype.card J) := by
  have hJ0 := nonempty_of_card_le hJ
  obtain ⟨φ, -, y, hy, -⟩ := id hGr
  have hout := (gatedNorm_hasSymmetries (a := a) (grp := grp) hK hG hε).analytic
  exact (gatedForm_gatedNorm (a := a) hK.analytic hG.analytic hε hout).chained hout hK.analytic
    hG.analytic (rowMap_rmsGroups hε a) (exists_goodWeights hK.analytic hG.analytic
      (rowMap_rmsGroups hε a) (generically_goodCore_fixed hK hKr hvar) hGr hJ
        (exists_push_of_sees hK.analytic hc hs (rowMap_rmsGroups hε a) fun j => (hy j).ne'))

end LinearHybrid
