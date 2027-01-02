import LinearHybrid.General.Analytic
import LinearHybrid.Networks.Skipless

/-!
# Layers that choose a pattern

A mixture-of-experts layer with top-`k` routing chooses, for every token, the experts that it uses.
For a fixed choice it is an analytic layer. So it is described here by its maps for all fixed
choices, the *patterns* `π`, and by the pattern `route R v` that it chooses at the inner weights `R`
and the input `v`. Inputs at which the choice is not locally constant, such as those with a tie
between two logits, are excluded by `calm R v`.

* `Routed T d`: such a layer. `Routed.fixed s π`: the layer with the fixed pattern `π`.
* `Routed.batch s π`: the layer on a batch of inputs, one for every `i ∈ ι`, with the pattern `π i`
  for the input `i`. It is a layer on the tokens `ι × T`.
* `netFam b κ χ`: the network with analytic layers `κ`, with skips for `b = true`, where
  `h_ℓ = h_{ℓ-1} + 𝓛_ℓ(χ(h_{ℓ-1}))`, and without skips for `b = false`, where
  `h_ℓ = 𝓛_ℓ(χ(h_{ℓ-1}))`. It is `residualFam` or `skiplessFam` of the other libraries.
* `routedFam b s χ`: the same network with layers that choose patterns; `patternAt`: the patterns
  that it chooses; `Admissible`: the inputs that are calm in every layer.
* `eventually_fixed`: near an admissible input the network is the one with fixed patterns.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology
open scoped Matrix.Norms.Elementwise

/-- **A layer that chooses a pattern** (see the header). -/
structure Routed (T d : Type) where
  In : Type
  w : Type
  Pat : Type
  [normedIn : NormedAddCommGroup In]
  [spaceIn : NormedSpace ℝ In]
  [finiteIn : FiniteDimensional ℝ In]
  [fintypeW : Fintype w]
  [finitePat : Finite Pat]
  f : Pat → In → Matrix T d ℝ → Matrix T w ℝ
  route : In → Matrix T d ℝ → Pat
  calm : In → Matrix T d ℝ → Prop

attribute [instance] Routed.normedIn Routed.spaceIn Routed.finiteIn Routed.fintypeW
  Routed.finitePat

/-- The input `i` of a batch: the rows `(i, t)`, for all tokens `t`. -/
def block {ι T m : Type} (v : Matrix (ι × T) m ℝ) (i : ι) : Matrix T m ℝ :=
  Matrix.of fun t => v (i, t)

namespace Routed

variable {T d : Type}

/-- The weights of the layer: its inner weights and its write. -/
abbrev Wt (s : Routed T d) : Type := s.In × Matrix s.w d ℝ

/-- **The map of the layer:** `𝓛(v) = f_π(R, v) W` with the chosen pattern `π = route R v`. -/
def out (s : Routed T d) (q : s.Wt) (v : Matrix T d ℝ) : Matrix T d ℝ :=
  s.f (s.route q.1 v) q.1 v * q.2

/-- **The layer with the fixed pattern `π`.** -/
@[reducible] def fixed (s : Routed T d) (π : s.Pat) : LayerSpec T d where
  In := s.In
  w := s.w
  f := s.f π

/-- **The layer on a batch of inputs,** with the pattern `π i` for the input `i`. -/
@[reducible] def batch (s : Routed T d) {ι : Type} (π : ι → s.Pat) : LayerSpec (ι × T) d where
  In := s.In
  w := s.w
  f R v := Matrix.of fun p => s.f (π p.1) R (block v p.1) p.2

end Routed

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {L : ℕ}

/-! ### Networks with and without skips -/

/-- The next hidden state: `h + o` with a skip, and `o` without. -/
def join (b : Bool) (h o : Matrix T d ℝ) : Matrix T d ℝ :=
  match b with
  | true => h + o
  | false => o

/-- **The hidden states** of a network with skips (`b = true`) or without (`b = false`). -/
def netHidden (b : Bool) (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ) (u : Matrix T d ℝ) :
    Fin (L + 1) → Matrix T d ℝ :=
  match b with
  | true => residualHidden Lyr χ u
  | false => skiplessHidden Lyr χ u

omit [Fintype T] [Fintype d] in
theorem netHidden_zero (b : Bool) (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ) (u : Matrix T d ℝ) :
    netHidden b Lyr χ u 0 = u := by
  cases b <;> rfl

omit [Fintype T] [Fintype d] in
theorem netHidden_succ (b : Bool) (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ) (u : Matrix T d ℝ) (ℓ : Fin L) :
    netHidden b Lyr χ u ℓ.succ = join b (netHidden b Lyr χ u ℓ.castSucc)
      (Lyr ℓ (χ ℓ.castSucc (netHidden b Lyr χ u ℓ.castSucc))) := by
  cases b
  · show skiplessHidden Lyr χ u ℓ.succ = Lyr ℓ (χ ℓ.castSucc (skiplessHidden Lyr χ u ℓ.castSucc))
    simp only [skiplessHidden, Fin.induction_succ]
  · exact residualHidden_succ _ _ _ _

/-- **The network** with analytic layers, with or without skips. -/
noncomputable def netFam (b : Bool) (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (θ : NetParams d dIn dOut (LayerWts κ)) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  χ.map (Fin.last L) (netHidden b (lyr κ θ.2.1) χ.map (x * θ.1) (Fin.last L)) * θ.2.2

omit [Fintype T] [Fintype dOut] in
/-- With skips it is the residual network. -/
theorem netFam_true (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) :
    (netFam true κ χ : NetParams d dIn dOut (LayerWts κ) → _) = residualFam κ χ := rfl

omit [Fintype T] [Fintype dOut] in
/-- Without skips it is the skipless network. -/
theorem netFam_false (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) :
    (netFam false κ χ : NetParams d dIn dOut (LayerWts κ) → _) = skiplessFam κ χ := rfl

/-- The weights of all layers. -/
abbrev RoutedWts (s : Fin L → Routed T d) : Type := ∀ ℓ, (s ℓ).Wt

section Defs

variable (b : Bool) (s : Fin L → Routed T d) (χ : HiddenNorm L)

/-- **The hidden states** of the network at the parameters `θ` and the input `x`. -/
noncomputable def routedHidden (θ : NetParams d dIn dOut (RoutedWts s)) (x : Matrix T dIn ℝ) :
    Fin (L + 1) → Matrix T d ℝ :=
  netHidden b (fun ℓ => (s ℓ).out (θ.2.1 ℓ)) χ.map (x * θ.1)

/-- **The network** with these layers, with skips (`b = true`) or without (`b = false`). -/
noncomputable def routedFam (θ : NetParams d dIn dOut (RoutedWts s)) (x : Matrix T dIn ℝ) :
    Matrix T dOut ℝ :=
  χ.map (Fin.last L) (routedHidden b s χ θ x (Fin.last L)) * θ.2.2

/-- The input of the layer `ℓ`. -/
noncomputable def layerInput (θ : NetParams d dIn dOut (RoutedWts s)) (x : Matrix T dIn ℝ)
    (ℓ : Fin L) : Matrix T d ℝ := χ.map ℓ.castSucc (routedHidden b s χ θ x ℓ.castSucc)

/-- **The patterns that the layers choose.** -/
noncomputable def patternAt (θ : NetParams d dIn dOut (RoutedWts s)) (x : Matrix T dIn ℝ)
    (ℓ : Fin L) : (s ℓ).Pat := (s ℓ).route (θ.2.1 ℓ).1 (layerInput b s χ θ x ℓ)

/-- **The admissible inputs** at `θ`: in no layer there is a tie. -/
def Admissible (θ : NetParams d dIn dOut (RoutedWts s)) (x : Matrix T dIn ℝ) : Prop :=
  ∀ ℓ, (s ℓ).calm (θ.2.1 ℓ).1 (layerInput b s χ θ x ℓ)

/-- **The patterns that occur in the layer `ℓ`** at some admissible input. -/
def seen (θ : NetParams d dIn dOut (RoutedWts s)) (ℓ : Fin L) : Set (s ℓ).Pat :=
  {π | ∃ x, Admissible b s χ θ x ∧ patternAt b s χ θ x ℓ = π}

end Defs

/-! ### Networks of analytic layers, in the weights and the input together -/

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- Helper: a product of matrices whose entries are analytic is analytic. -/
private theorem analyticAt_mul' {P l m n : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype l] [Fintype m] [Fintype n] {A : P → Matrix l m ℝ} {B : P → Matrix m n ℝ} {p : P}
    (hA : AnalyticAt ℝ A p) (hB : AnalyticAt ℝ B p) : AnalyticAt ℝ (fun p => A p * B p) p :=
  analyticAt_matrix_mul hA hB

section Joint

variable {b : Bool} {κ : Fin L → LayerSpec T d} {χ : HiddenNorm L}

/-- Helper: the next hidden state is analytic. -/
private theorem analyticOnNhd_join {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {h o : P → Matrix T d ℝ} (hh : AnalyticOnNhd ℝ h Set.univ) (ho : AnalyticOnNhd ℝ o Set.univ) :
    AnalyticOnNhd ℝ (fun p => join b (h p) (o p)) Set.univ := by
  cases b
  · exact ho
  · exact hh.add ho

/-- The hidden states are analytic in the weights and the input together. -/
theorem analyticOnNhd_hidden_joint
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hχ : χ.Pos) (ℓ : Fin (L + 1)) :
    AnalyticOnNhd ℝ (fun p : NetParams d dIn dOut (LayerWts κ) × Matrix T dIn ℝ =>
      netHidden b (lyr κ p.1.2.1) χ.map (p.2 * p.1.1) ℓ) Set.univ := by
  have hw : ∀ ℓ, AnalyticOnNhd ℝ (fun p : NetParams d dIn dOut (LayerWts κ) × Matrix T dIn ℝ =>
      p.1.2.1 ℓ) Set.univ := fun ℓ =>
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (κ ℓ).Wt) ℓ).analyticOnNhd _).comp
      analyticOnNhd_netMid (Set.mapsTo_univ _ _)).comp analyticOnNhd_fst (Set.mapsTo_univ _ _)
  induction ℓ using Fin.induction with
  | zero =>
    simp only [netHidden_zero]
    exact fun p _ => analyticAt_mul' analyticAt_snd
      ((analyticOnNhd_netE _ (Set.mem_univ _)).comp_of_eq analyticAt_fst rfl)
  | succ ℓ ih =>
    simp only [netHidden_succ]
    have hin := (Normalization.analyticOnNhd_map (hχ ℓ.castSucc)).comp ih (Set.mapsTo_univ _ _)
    exact analyticOnNhd_join ih ((hκ ℓ).comp ((hw ℓ).prod hin) (Set.mapsTo_univ _ _))

/-- The network is analytic in the weights and the input together. -/
theorem analyticOnNhd_net_joint
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hχ : χ.Pos) : AnalyticOnNhd ℝ (fun p : NetParams d dIn dOut (LayerWts κ) × Matrix T dIn ℝ =>
      netFam b κ χ p.1 p.2) Set.univ := fun p _ =>
  analyticAt_mul' (((Normalization.analyticOnNhd_map (hχ (Fin.last L))).comp
    (analyticOnNhd_hidden_joint hκ hχ (Fin.last L)) (Set.mapsTo_univ _ _)) p (Set.mem_univ _))
      ((analyticOnNhd_netD _ (Set.mem_univ _)).comp_of_eq analyticAt_fst rfl)

/-- The network is analytic in its weights, for every input. -/
theorem analyticOnNhd_netFam
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hχ : χ.Pos) (x : Matrix T dIn ℝ) : AnalyticOnNhd ℝ
      (fun θ : NetParams d dIn dOut (LayerWts κ) => netFam b κ χ θ x) Set.univ := fun θ _ =>
  (analyticOnNhd_net_joint hκ hχ (θ, x) (Set.mem_univ _)).comp_of_eq
    (f := fun θ : NetParams d dIn dOut (LayerWts κ) => (θ, x))
      (analyticAt_id.prod analyticAt_const) rfl

end Joint

/-! ### The network with fixed patterns -/

section Fixed

variable {b : Bool} {s : Fin L → Routed T d} {χ : HiddenNorm L}

/-- **The network with the fixed patterns `π`.** -/
noncomputable abbrev fixedFam (b : Bool) (s : Fin L → Routed T d) (χ : HiddenNorm L)
    (π : ∀ ℓ, (s ℓ).Pat)
    (θ : NetParams d dIn dOut (RoutedWts s)) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  netFam b (fun ℓ => (s ℓ).fixed (π ℓ)) χ θ x

/-- Its hidden states. -/
noncomputable abbrev fixedHidden (b : Bool) (s : Fin L → Routed T d) (χ : HiddenNorm L)
    (π : ∀ ℓ, (s ℓ).Pat)
    (θ : NetParams d dIn dOut (RoutedWts s)) (x : Matrix T dIn ℝ) : Fin (L + 1) → Matrix T d ℝ :=
  netHidden b (lyr (fun ℓ => (s ℓ).fixed (π ℓ)) θ.2.1) χ.map (x * θ.1)

omit [Fintype T] [Fintype dOut] in
/-- If the layers choose the patterns `π` at the hidden states of the network with the fixed
patterns `π`, both networks have the same hidden states. -/
theorem routedHidden_eq {π : ∀ ℓ, (s ℓ).Pat} {θ : NetParams d dIn dOut (RoutedWts s)}
    {x : Matrix T dIn ℝ} (h : ∀ ℓ : Fin L, (s ℓ).route (θ.2.1 ℓ).1
      (χ.map ℓ.castSucc (fixedHidden b s χ π θ x ℓ.castSucc)) = π ℓ) (ℓ : Fin (L + 1)) :
    routedHidden b s χ θ x ℓ = fixedHidden b s χ π θ x ℓ := by
  induction ℓ using Fin.induction with
  | zero =>
    rw [routedHidden, fixedHidden, netHidden_zero, netHidden_zero]
  | succ ℓ ih =>
    unfold routedHidden at ih ⊢
    rw [fixedHidden, netHidden_succ, netHidden_succ, ih]
    refine congrArg (join b _) ?_
    show (s ℓ).f ((s ℓ).route (θ.2.1 ℓ).1 _) (θ.2.1 ℓ).1 _ * (θ.2.1 ℓ).2
      = (s ℓ).f (π ℓ) (θ.2.1 ℓ).1 _ * (θ.2.1 ℓ).2
    rw [h ℓ]

omit [Fintype T] [Fintype dOut] in
/-- The network has the hidden states of the network that is fixed at its own patterns. -/
theorem routedHidden_eq_self (θ : NetParams d dIn dOut (RoutedWts s)) (x : Matrix T dIn ℝ)
    (ℓ : Fin (L + 1)) :
    routedHidden b s χ θ x ℓ = fixedHidden b s χ (patternAt b s χ θ x) θ x ℓ := by
  induction ℓ using Fin.induction with
  | zero =>
    rw [routedHidden, fixedHidden, netHidden_zero, netHidden_zero]
  | succ ℓ ih =>
    have h1 : routedHidden b s χ θ x ℓ.succ = join b (routedHidden b s χ θ x ℓ.castSucc)
        ((s ℓ).out (θ.2.1 ℓ) (χ.map ℓ.castSucc (routedHidden b s χ θ x ℓ.castSucc))) :=
      netHidden_succ _ _ _ _ _
    have h2 : fixedHidden b s χ (patternAt b s χ θ x) θ x ℓ.succ
        = join b (fixedHidden b s χ (patternAt b s χ θ x) θ x ℓ.castSucc)
          ((s ℓ).f (patternAt b s χ θ x ℓ) (θ.2.1 ℓ).1
            (χ.map ℓ.castSucc (fixedHidden b s χ (patternAt b s χ θ x) θ x ℓ.castSucc))
              * (θ.2.1 ℓ).2) := netHidden_succ _ _ _ _ _
    rw [h1, h2, ← ih]
    rfl

/-- **Near an admissible input the patterns do not change,** and the network is the one with these
fixed patterns. -/
theorem eventually_fixed
    (han : ∀ ℓ π, AnalyticOnNhd ℝ (fun p : ((s ℓ).fixed π).Wt × Matrix T d ℝ =>
      ((s ℓ).fixed π).out p.1 p.2) Set.univ)
    (hcalm : ∀ ℓ R v, (s ℓ).calm R v → ∀ᶠ p : (s ℓ).In × Matrix T d ℝ in 𝓝 (R, v),
      (s ℓ).calm p.1 p.2 ∧ (s ℓ).route p.1 p.2 = (s ℓ).route R v)
    (hχ : χ.Pos) {θ₀ : NetParams d dIn dOut (RoutedWts s)} {x₀ : Matrix T dIn ℝ}
    (h₀ : Admissible b s χ θ₀ x₀) :
    ∀ᶠ p : NetParams d dIn dOut (RoutedWts s) × Matrix T dIn ℝ in 𝓝 (θ₀, x₀),
      Admissible b s χ p.1 p.2 ∧ patternAt b s χ p.1 p.2 = patternAt b s χ θ₀ x₀ ∧
        routedFam b s χ p.1 p.2 = fixedFam b s χ (patternAt b s χ θ₀ x₀) p.1 p.2 := by
  set π := patternAt b s χ θ₀ x₀ with hπ
  -- the choices at the hidden states of the network with fixed patterns
  have h1 : ∀ ℓ : Fin L, ∀ᶠ p : NetParams d dIn dOut (RoutedWts s) × Matrix T dIn ℝ
      in 𝓝 (θ₀, x₀), (s ℓ).calm (p.1.2.1 ℓ).1
          (χ.map ℓ.castSucc (fixedHidden b s χ π p.1 p.2 ℓ.castSucc)) ∧
        (s ℓ).route (p.1.2.1 ℓ).1
          (χ.map ℓ.castSucc (fixedHidden b s χ π p.1 p.2 ℓ.castSucc)) = π ℓ := by
    intro ℓ
    have e1 : layerInput b s χ θ₀ x₀ ℓ
        = χ.map ℓ.castSucc (fixedHidden b s χ π θ₀ x₀ ℓ.castSucc) := by
      rw [layerInput, routedHidden_eq_self]
    have e2 := hcalm ℓ _ _ (h₀ ℓ)
    rw [e1] at e2
    have e3 : ContinuousAt (fun p : NetParams d dIn dOut (RoutedWts s) × Matrix T dIn ℝ =>
        ((p.1.2.1 ℓ).1, χ.map ℓ.castSucc (fixedHidden b s χ π p.1 p.2 ℓ.castSucc))) (θ₀, x₀) := by
      refine ContinuousAt.prodMk ?_ ?_
      · exact (continuous_fst.comp ((continuous_apply ℓ).comp
          (continuous_fst.comp (continuous_snd.comp continuous_fst)))).continuousAt
      · exact (((Normalization.analyticOnNhd_map (hχ ℓ.castSucc)).comp
          (analyticOnNhd_hidden_joint (fun ℓ => han ℓ (π ℓ)) hχ ℓ.castSucc)
            (Set.mapsTo_univ _ _)) (θ₀, x₀) (Set.mem_univ _)).continuousAt
    filter_upwards [e3.eventually e2] with p hp
    refine ⟨hp.1, hp.2.trans ?_⟩
    rw [hπ, patternAt, e1]
  filter_upwards [eventually_all.2 h1] with p hp
  have h2 := routedHidden_eq (χ := χ) (x := p.2) fun ℓ => (hp ℓ).2
  have h3 : ∀ ℓ : Fin L, layerInput b s χ p.1 p.2 ℓ
      = χ.map ℓ.castSucc (fixedHidden b s χ π p.1 p.2 ℓ.castSucc) := fun ℓ => by
    rw [layerInput, h2]
  refine ⟨fun ℓ => ?_, funext fun ℓ => ?_, ?_⟩
  · rw [h3]
    exact (hp ℓ).1
  · rw [patternAt, h3]
    exact (hp ℓ).2
  · have e1 : routedFam b s χ p.1 p.2
        = χ.map (Fin.last L) (routedHidden b s χ p.1 p.2 (Fin.last L)) * p.1.2.2 := rfl
    rw [e1, h2]
    rfl

end Fixed

/-! ### Batches -/

section Batch

variable {b : Bool} {s : Fin L → Routed T d} {χ : HiddenNorm L} {ι : Type}

/-- **The network on a batch of inputs,** with the patterns `pat i` for the input `i`. -/
noncomputable abbrev batchFam [Fintype ι] (b : Bool) (s : Fin L → Routed T d) (χ : HiddenNorm L)
    (pat : ι → ∀ ℓ, (s ℓ).Pat) (θ : NetParams d dIn dOut (RoutedWts s))
    (x : Matrix (ι × T) dIn ℝ) : Matrix (ι × T) dOut ℝ :=
  netFam b (fun ℓ => (s ℓ).batch fun i => pat i ℓ) χ θ x

omit [Fintype T] [Fintype d] in
/-- The normalizations act on every row. -/
private theorem block_map [Fintype d] (χ : HiddenNorm L) (ℓ : Fin (L + 1))
    (v : Matrix (ι × T) d ℝ) (i : ι) : block (χ.map ℓ v) i = χ.map ℓ (block v i) := by
  cases χ <;> rfl

omit [Fintype T] [Fintype d] in
private theorem block_join (b : Bool) (v w : Matrix (ι × T) d ℝ) (i : ι) :
    block (join b v w) i = join b (block v i) (block w i) := by
  cases b <;> rfl

omit [Fintype T] [Fintype dOut] in
/-- The hidden states of the batch are those of the single inputs. -/
theorem block_hidden [Fintype ι] (pat : ι → ∀ ℓ, (s ℓ).Pat)
    (θ : NetParams d dIn dOut (RoutedWts s)) (x : Matrix (ι × T) dIn ℝ) (i : ι)
    (ℓ : Fin (L + 1)) :
    block (netHidden b (lyr (fun ℓ => (s ℓ).batch fun i => pat i ℓ) θ.2.1) χ.map (x * θ.1) ℓ) i
      = fixedHidden b s χ (pat i) θ (block x i) ℓ := by
  induction ℓ using Fin.induction with
  | zero =>
    rw [fixedHidden, netHidden_zero, netHidden_zero]
    rfl
  | succ ℓ ih =>
    rw [fixedHidden, netHidden_succ, netHidden_succ, ← fixedHidden, ← ih, block_join]
    exact congrArg (fun v => join b (block (netHidden b (lyr (fun ℓ => (s ℓ).batch fun i => pat i ℓ)
      θ.2.1) χ.map (x * θ.1) ℓ.castSucc) i) ((s ℓ).f (pat i ℓ) (θ.2.1 ℓ).1 v * (θ.2.1 ℓ).2))
        (block_map χ _ _ i)

omit [Fintype T] [Fintype dOut] in
/-- **The network on a batch computes the outputs of the single inputs.** -/
theorem batchFam_apply [Fintype ι] (pat : ι → ∀ ℓ, (s ℓ).Pat)
    (θ : NetParams d dIn dOut (RoutedWts s)) (x : Matrix (ι × T) dIn ℝ) (i : ι) :
    block (batchFam b s χ pat θ x) i = fixedFam b s χ (pat i) θ (block x i) := by
  have h1 := (block_map χ (Fin.last L) (netHidden b (lyr (fun ℓ => (s ℓ).batch fun i =>
    pat i ℓ) θ.2.1) χ.map (x * θ.1) (Fin.last L)) i).trans
      (congrArg (χ.map (Fin.last L)) (block_hidden pat θ x i (Fin.last L)))
  exact congrArg (fun v : Matrix T d ℝ => v * θ.2.2) h1

end Batch

end MoE
