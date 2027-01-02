import HyperLatent.Main
import MoE.AttentionStep
import MoE.RoutedCount

/-!
# Attention, latent attention and MLP layers on a batch of inputs

An analytic layer is a layer that always chooses the same pattern (`ordinary`). To use the count of
`MoE/RoutedCount.lean`, its version on a batch of inputs has to be in the scope too. For the kinds
of layers of `HyperLatent/Layers/Kinds.lean` the layer on a batch of inputs, one for every `i ∈ ι`,
is a layer of the same kind on the tokens `ι × T`, with the block mask

  "`(i, t)` attends to `(j, s)` if `i = j` and `t` attends to `s`".

* `LayerKind.onBatch`: this layer. `onBatch_scope`, `onBatch_sym`: it is in the scope, and it has
  the same number of symmetries.
* `ordinary_batch`: it computes the outputs of the single inputs.
* `ordinary_good`: the layers in the scope have the properties that the count with skips uses.
* `ordinary_goodSkipless`: attention in which every token attends to itself, and MLP layers, have
  the properties that the count without skips uses.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [Fintype d]

/-- **An analytic layer** as a layer that always chooses the same pattern. -/
def ordinary (κ : LayerSpec T d) : Routed T d where
  In := κ.In
  w := κ.w
  Pat := Unit
  f _ := κ.f
  route _ _ := ()
  calm _ _ := True

/-! ### The block mask -/

/-- The mask of a batch of inputs. -/
def blockSees (ι : Type) (sees : T → T → Prop) (p q : ι × T) : Prop := p.1 = q.1 ∧ sees p.2 q.2

instance {ι : Type} [DecidableEq ι] (sees : T → T → Prop) [DecidableRel sees] :
    DecidableRel (blockSees ι sees) := fun _ _ => instDecidableAnd

/-- The position kernel of a batch of inputs. Between different inputs it is not used. -/
def blockKernel (ι : Type) [DecidableEq ι] {n : Type} [DecidableEq n] (K : T → T → Matrix n n ℝ)
    (p q : ι × T) : Matrix n n ℝ := if p.1 = q.1 then K p.2 q.2 else 1

/-- **The softmax with the block mask** acts on every input of the batch. -/
theorem sum_attnWeights_block {ι : Type} [Fintype ι] [DecidableEq ι] (sees : T → T → Prop)
    [DecidableRel sees] {Z' : Matrix (ι × T) (ι × T) ℝ} {Z : Matrix T T ℝ} {i : ι}
    (hZ : ∀ t s, Z' (i, t) (i, s) = Z t s) (u : ι × T → ℝ) (t : T) :
    ∑ q, Skips.attnWeights (blockSees ι sees) Z' (i, t) q * u q
      = ∑ s, Skips.attnWeights sees Z t s * u (i, s) := by
  -- a sum over the tokens that `(i, t)` sees is a sum over the input `i`
  have h1 : ∀ w : ι × T → ℝ, (∀ q, q.1 ≠ i → w q = 0) → ∑ q, w q = ∑ s, w (i, s) := by
    intro w hw
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun s _ => hw (j, s) hj)
      fun h => absurd (Finset.mem_univ i) h
  have hoff : ∀ q : ι × T, q.1 ≠ i → ¬ blockSees ι sees (i, t) q := fun q hq h => hq h.1.symm
  have hon : ∀ s, blockSees ι sees (i, t) (i, s) ↔ sees t s := fun s =>
    ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  have h2 : ∑ q, (if blockSees ι sees (i, t) q then Real.exp (Z' (i, t) q) else 0)
      = ∑ s, if sees t s then Real.exp (Z t s) else 0 := by
    rw [h1 _ fun q hq => ite_eq_right (hoff q hq)]
    exact Finset.sum_congr rfl fun s _ => by simp only [hon, hZ]
  rw [h1 _ fun q hq => by
    show (if blockSees ι sees (i, t) q then _ else 0) * _ = 0
    rw [ite_eq_right (hoff q hq), zero_mul]]
  refine Finset.sum_congr rfl fun s _ => congrArg (· * u (i, s)) ?_
  show (if blockSees ι sees (i, t) (i, s) then Real.exp (Z' (i, t) (i, s))
      / ∑ q, (if blockSees ι sees (i, t) q then Real.exp (Z' (i, t) q) else 0) else 0)
    = if sees t s then Real.exp (Z t s) / ∑ s, (if sees t s then Real.exp (Z t s) else 0) else 0
  rw [h2]
  simp only [hon, hZ]

/-! ### The kinds of layers on a batch -/

/-- **The layer on a batch of inputs,** as a layer of the same kind. -/
noncomputable def onBatch (ι : Type) [DecidableEq ι] : LayerKind T → LayerKind (ι × T)
  | @LayerKind.attention _ sees _ H dh _ _ _ K b Rot => .attention (blockSees ι sees) H dh
      (blockKernel ι K) (fun h p q => b h p.2 q.2) Rot
  | LayerKind.tanh hid => .tanh hid
  | LayerKind.gelu hid => .gelu hid
  | LayerKind.swiglu hid => .swiglu hid
  | LayerKind.geglu hid => .geglu hid
  | @LayerKind.mla _ sees _ H dh dc dq dR _ _ _ _ _ _ _ _ _ K Rot ν ν' =>
      .mla (blockSees ι sees) H dh dc dq dR (blockKernel ι K) Rot ν ν'
  | @LayerKind.mlaDirect _ sees _ H dh dc dR _ _ _ _ _ _ _ K Rot ν =>
      .mlaDirect (blockSees ι sees) H dh dc dR (blockKernel ι K) Rot ν

omit [Fintype T] in
/-- It has the same number of symmetries. -/
theorem onBatch_sym (ι : Type) [DecidableEq ι] (κ : LayerKind T) : (onBatch ι κ).sym = κ.sym := by
  cases κ <;> rfl

omit [Fintype T] in
private theorem tokenAt_block {ι : Type} [DecidableEq ι] {n : Type} [Fintype n] [DecidableEq n]
    {sees : T → T → Prop} {K : T → T → Matrix n n ℝ} {Rot : Matrix n n ℝ} {t : T}
    (h : TokenAt sees K Rot t) (i : ι) :
    TokenAt (blockSees ι sees) (blockKernel ι K) Rot (i, t) := by
  obtain ⟨h1, s₁, s₂, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨⟨rfl, h1⟩, (i, s₁), (i, s₂), fun h => h2 (congrArg Prod.snd h),
    fun h => h3 (congrArg Prod.snd h), ⟨rfl, h4⟩, ⟨rfl, h5⟩, ?_, ?_⟩
  · exact (ite_eq_left rfl).trans h6
  · exact (ite_eq_left rfl).trans h7

omit [Fintype T] in
private theorem commutesWith_block {ι : Type} [DecidableEq ι] {n : Type} [Fintype n]
    [DecidableEq n] {sees : T → T → Prop} {K : T → T → Matrix n n ℝ} {Rot : Matrix n n ℝ}
    (h : CommutesWith sees K Rot) : CommutesWith (blockSees ι sees) (blockKernel ι K) Rot := by
  intro Γ hΓ p q hpq
  have h1 : blockKernel ι K p q = K p.2 q.2 := ite_eq_left hpq.1
  rw [h1]
  exact h Γ hΓ _ _ hpq.2

omit [Fintype T] in
/-- It is in the scope. -/
theorem onBatch_scope {ι : Type} [DecidableEq ι] {κ : LayerKind T} {t : T} (h : κ.Scope d t)
    (i : ι) : (onBatch ι κ).Scope d (i, t) := by
  cases κ with
  | attention sees H dh K b Rot =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨h1, h2, tokenAt_block h3 i, h4, commutesWith_block h5, fun p q hpq => ?_⟩
    by_cases hi : p.1 = q.1
    · have h7 : blockKernel ι K p q = K p.2 q.2 := ite_eq_left hi
      rw [h7]
      exact h6 _ _ fun h => hpq (Prod.ext hi h)
    · -- the heads have a coordinate, as the kernel does not vanish
      have h7 : blockKernel ι K p q = 1 := ite_eq_right hi
      rw [h7]
      obtain ⟨-, s₁, -, hs, -⟩ := h3
      have h8 := h6 _ _ hs
      have : Nonempty dh := by
        by_contra hdh
        rw [not_nonempty_iff] at hdh
        exact h8 (Matrix.ext fun a => isEmptyElim a)
      exact one_ne_zero
  | tanh hid => exact h
  | gelu hid => exact h
  | swiglu hid => exact h
  | geglu hid => exact h
  | mla sees H dh dc dq dR K Rot ν ν' =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, tokenAt_block h10 i, h11, h12,
      commutesWith_block h13⟩
  | mlaDirect sees H dh dc dR K Rot ν =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨h1, h2, h3, h4, h5, tokenAt_block h6 i, h7, h8, commutesWith_block h9⟩

omit [Fintype T] [Fintype d] in
/-- A layer is determined by its map. -/
private theorem spec_with {T' : Type} {s : LayerSpec T' d}
    {f' : s.In → Matrix T' d ℝ → Matrix T' s.w ℝ} (h : ∀ R v p k, f' R v p k = s.f R v p k) :
    ({ In := s.In, w := s.w, f := f' } : LayerSpec T' d) = s := by
  have h1 : f' = s.f := funext fun R => funext fun v => Matrix.ext fun p k => h R v p k
  rw [h1]

omit [Fintype T] in
private theorem block_norm {ι : Type} {m : Type} [Fintype m] (ν : Normalization)
    (v : Matrix (ι × T) m ℝ) (i : ι) : block (ν.map v) i = ν.map (block v i) := by
  cases ν <;> rfl

/-- **The layer of the same kind computes the outputs of the single inputs.** -/
theorem ordinary_batch {ι : Type} [Fintype ι] [DecidableEq ι] (κ : LayerKind T) (π : ι → Unit) :
    (ordinary (κ.spec d)).batch π = (onBatch ι κ).spec d := by
  cases κ with
  | attention sees H dh K b Rot =>
    refine spec_with (s := attentionLayer d (blockSees ι sees) H dh (blockKernel ι K)
      fun h p q => b h p.2 q.2) fun R v p k => ?_
    refine (sum_attnWeights_block sees (i := p.1) (fun t s => ?_)
      (fun q => (v * R.2.2 k.1) q k.2) p.2).symm
    show _ * (_ ⬝ᵥ (blockKernel ι K (p.1, t) (p.1, s) *ᵥ _)) + _ = _
    have h1 : blockKernel ι K (p.1, t) (p.1, s) = K t s := ite_eq_left rfl
    rw [h1]
    rfl
  | tanh hid => rfl
  | gelu hid => rfl
  | swiglu hid => rfl
  | geglu hid => rfl
  | mla sees H dh dc dq dR K Rot ν ν' =>
    refine spec_with (s := mlaSpec d (blockSees ι sees) H dh dc dq dR (blockKernel ι K) ν ν')
      fun R v p k => ?_
    have e1 : ∀ {m : Type} [Fintype m] (ν : Normalization) (M : Matrix d m ℝ),
        block (ν.map (v * M)) p.1 = ν.map (block v p.1 * M) := fun ν M => block_norm ν _ _
    have h2 := sum_attnWeights_block sees (i := p.1)
      (Z' := mlaScores (blockKernel ι K) ν ν' R v k.1) (Z := mlaScores K ν ν' R (block v p.1) k.1)
        (fun t s => by
          have h1 : blockKernel ι K (p.1, t) (p.1, s) = K t s := ite_eq_left rfl
          show _ * ((block (ν'.map (v * R.DQ)) p.1 * R.UQ k.1) t
              ⬝ᵥ (block (ν.map (v * R.DKV)) p.1 * R.UK k.1) s
            + (block (ν'.map (v * R.DQ)) p.1 * R.QR k.1) t
              ⬝ᵥ (blockKernel ι K (p.1, t) (p.1, s) *ᵥ (block v p.1 * R.KR) s)) = _
          rw [h1, e1, e1]
          rfl) (fun q => (ν.map (v * R.DKV) * R.UV k.1) q k.2) p.2
    refine Eq.trans ?_ h2.symm
    refine Finset.sum_congr rfl fun s _ => ?_
    show _ = _ * (block (ν.map (v * R.DKV)) p.1 * R.UV k.1) s k.2
    rw [e1]
  | mlaDirect sees H dh dc dR K Rot ν =>
    refine spec_with (s := directSpec d (blockSees ι sees) H dh dc dR (blockKernel ι K) ν)
      fun R v p k => ?_
    have e1 : ∀ {m : Type} [Fintype m] (ν : Normalization) (M : Matrix d m ℝ),
        block (ν.map (v * M)) p.1 = ν.map (block v p.1 * M) := fun ν M => block_norm ν _ _
    have h2 := sum_attnWeights_block sees (i := p.1)
      (Z' := directScores (blockKernel ι K) ν R v k.1) (Z := directScores K ν R (block v p.1) k.1)
        (fun t s => by
          have h1 : blockKernel ι K (p.1, t) (p.1, s) = K t s := ite_eq_left rfl
          show _ * ((block v p.1 * R.Q k.1) t ⬝ᵥ (block (ν.map (v * R.DKV)) p.1 * R.UK k.1) s
            + (block v p.1 * R.QR k.1) t
              ⬝ᵥ (blockKernel ι K (p.1, t) (p.1, s) *ᵥ (block v p.1 * R.KR) s)) = _
          rw [h1, e1]
          rfl) (fun q => (ν.map (v * R.DKV) * R.UV k.1) q k.2) p.2
    refine Eq.trans ?_ h2.symm
    refine Finset.sum_congr rfl fun s _ => ?_
    show _ = _ * (block (ν.map (v * R.DKV)) p.1 * R.UV k.1) s k.2
    rw [e1]

private theorem ordinary_symmetric (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) {t : T}
    (h : κ.Scope d t) (n : ℕ) (π : Fin (n + 1) → Unit) :
    ((ordinary (κ.spec d)).batch π).HasSymmetries κ.sym := by
  classical
  rw [ordinary_batch κ π, ← onBatch_sym (Fin (n + 1)) κ]
  exact (onBatch (Fin (n + 1)) κ).hasSymmetries hd (0, t) (onBatch_scope h 0)

private theorem ordinary_calm (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) {t : T}
    (h : κ.Scope d t) : (ordinary (κ.spec d)).Calm where
  analytic _ := by
    classical
    exact (κ.hasSymmetries hd t h).analytic
  analytic_batch n π := (ordinary_symmetric κ hd h n π).analytic
  calm_nhds _ _ _ := Filter.Eventually.of_forall fun _ => ⟨trivial, rfl⟩

/-- **Attention, latent attention and MLP layers in the scope** have the properties that the count
with skips uses, with their layer symmetries. -/
theorem ordinary_good (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) {t : T} (h : κ.Scope d t) :
    (ordinary (κ.spec d)).Good fun _ => κ.sym where
  toCalm := ordinary_calm κ hd h
  symmetric n π := ordinary_symmetric κ hd h n π
  isolated n π := by
    classical
    rw [ordinary_batch κ π, ← onBatch_sym (Fin (n + 1)) κ]
    have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨i₀⟩ := hd0
    obtain ⟨q, ⟨F⟩⟩ := (onBatch (Fin (n + 1)) κ).exists_freeForm hd (0, t) (onBatch_scope h 0)
      (fun _ => 1) fun h => one_ne_zero (congrFun h i₀)
    exact isolated_of_freeForm F

/-! ### Networks without skips -/

/-- **The layers of networks without skips:** attention in which every token attends to itself, and
MLP layers. -/
def SelfSeeing : LayerKind T → Prop
  | @LayerKind.attention _ sees _ _ _ _ _ _ _ _ _ => ∀ t, sees t t
  | LayerKind.mla .. => False
  | LayerKind.mlaDirect .. => False
  | _ => True

omit [Fintype T] in
private theorem onBatch_selfSeeing {ι : Type} [DecidableEq ι] {κ : LayerKind T}
    (h : SelfSeeing κ) : SelfSeeing (onBatch ι κ) := by
  cases κ with
  | attention sees H dh K b Rot => exact fun p => ⟨rfl, h p.2⟩
  | mla => exact h
  | mlaDirect => exact h
  | tanh => trivial
  | gelu => trivial
  | swiglu => trivial
  | geglu => trivial

/-- These layers have the property that the induction for networks without skips uses. -/
theorem kind_chained (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) {t : T} (h : κ.Scope d t)
    (hs : SelfSeeing κ) : Chained (κ.spec d) κ.sym := by
  have hT : Nonempty T := ⟨t⟩
  cases κ with
  | attention sees H dh K b Rot => exact attentionLayer_chained hs hd h
  | tanh hid => exact mlpLayer_tanh_chained hd hid h
  | gelu hid => exact mlpLayer_gelu_chained hd hid h
  | swiglu hid => exact gatedLayer_silu_chained hd hid h
  | geglu hid => exact gatedLayer_gelu_chained hd hid h
  | mla => exact hs.elim
  | mlaDirect => exact hs.elim

/-- **Attention in which every token attends to itself, and MLP layers** have the properties that
the count without skips uses. -/
theorem ordinary_goodSkipless (κ : LayerKind T) (hd : 2 ≤ Fintype.card d) {t : T}
    (h : κ.Scope d t) (hs : SelfSeeing κ) :
    (ordinary (κ.spec d)).GoodSkipless (fun _ => κ.sym) fun _ => True where
  toCalm := ordinary_calm κ hd h
  symmetric n π := ordinary_symmetric κ hd h n π
  chained n π _ := by
    classical
    rw [ordinary_batch κ π, ← onBatch_sym (Fin (n + 1)) κ]
    exact kind_chained (onBatch (Fin (n + 1)) κ) hd (onBatch_scope h 0) (onBatch_selfSeeing hs)

end MoE
