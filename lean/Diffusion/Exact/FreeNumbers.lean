import Diffusion.Exact.FreeNumbersAux

/-!
# Theorem 5: free numbers

Paper, Appendix B.5: "We treat the attention weights of all layers, and the numbers `y_j` for the
hidden units of a SwiGLU layer at an input row `v`, as independent variables. This is the lemma
'Free variables' of […, Appendix C.3]: if the gains `γ_Q` and the gate columns grow by a factor `λ`,
and the rows `a_j` shrink by it, then for arbitrarily large `λ` the kernel is at most as large as
the one for independent variables. Its proof only needs that, for almost all weights, no rational
combination of the scores and of the numbers `v c_j` vanishes at all inputs."

* `FreeAt`: at one timestep no combination of the scores of a layer, or of the arguments of the
  gates of a layer, with integer coefficients is constant. The later layers read the hidden states
  after the first layer, and there the attention weights of the first layer are further variables.
* `FreeFlat`: the limit of the derivative of the output along `η` vanishes for all inputs at the
  timestep `t`, and for all numbers of the layers.
* `exists_scales`: the scales of the layers, first those of the later layers, then that of the first
  one.
* `exists_finrank_flatOn_le`: if the directions with `FreeFlat` at finitely many timesteps form a
  space of dimension at most `k`, there are weights at which the space of flat directions has at
  most this dimension.
-/

namespace Diffusion.Qwen21.Design

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {N : Design} [NeZero N.B]

/-- **No combination of the scores and of the arguments of the gates is constant,** at the timestep
`t`. For the scores the coefficients `κ i r q` are integers that are zero where the token `r` does
not see the token `q`, and that add up to zero over `q`. -/
structure FreeAt (θ : N.Wts) (Λ : Layout) (t : ℝ) : Prop where
  /-- the scores of the first layer -/
  first : ∀ κ : Fin N.H → Fin Λ.n → Fin Λ.n → ℤ, (∀ i r q, ¬ Λ.sees r q → κ i r q = 0) →
    (∀ i r, ∑ q, κ i r q = 0) → κ ≠ 0 → ∃ u u' : Tokens N Λ.n,
      ∑ i, ∑ r, ∑ q, (κ i r q : ℝ) * score θ Λ 0 i (attRead θ Λ t (rows θ Λ u)) r q
        ≠ ∑ i, ∑ r, ∑ q, (κ i r q : ℝ) * score θ Λ 0 i (attRead θ Λ t (rows θ Λ u')) r q
  /-- the scores of the later layers -/
  later : ∀ b : Fin N.B, b ≠ 0 → ∀ κ : Fin N.H → Fin Λ.n → Fin Λ.n → ℤ,
    (∀ i r q, ¬ Λ.sees r q → κ i r q = 0) → (∀ i r, ∑ q, κ i r q = 0) → κ ≠ 0 →
    ∃ (u u' : Tokens N Λ.n) (π π' : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ),
      (∀ r i, IsWeights (Λ.sees r) (π r i)) ∧ (∀ r i, IsWeights (Λ.sees r) (π' r i))
      ∧ ∑ i, ∑ r, ∑ q, (κ i r q : ℝ) * score θ Λ b i (attRead θ Λ t (state₁ θ Λ u t π)) r q
        ≠ ∑ i, ∑ r, ∑ q, (κ i r q : ℝ) * score θ Λ b i (attRead θ Λ t (state₁ θ Λ u' t π')) r q
  /-- the arguments of the gates -/
  gate : ∀ (b : Fin N.B) (κ : Fin Λ.n → Fin N.hid → ℤ), κ ≠ 0 →
    ∃ (u u' : Tokens N Λ.n) (π π' : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ),
      (∀ r i, IsWeights (Λ.sees r) (π r i)) ∧ (∀ r i, IsWeights (Λ.sees r) (π' r i))
      ∧ ∑ r, ∑ j, (κ r j : ℝ) * (mlpRead θ (time Λ t r) (state₁ θ Λ u t π r) ⬝ᵥ (mGate θ b)ᵀ j)
        ≠ ∑ r, ∑ j, (κ r j : ℝ)
          * (mlpRead θ (time Λ t r) (state₁ θ Λ u' t π' r) ⬝ᵥ (mGate θ b)ᵀ j)

/-- **Flat for free numbers:** the limit of the derivative of the output along `η` vanishes at all
target tokens, for all inputs at the timestep `t`, all attention weights and all numbers of the
gates. -/
def FreeFlat (θ η : N.Wts) (Λ : Layout) (t : ℝ) : Prop :=
  ∀ (u : Tokens N Λ.n) (w : Numbers N Λ.n) (r : Fin Λ.n), Λ.kind r = .target →
    (∀ b r i, IsWeights (Λ.sees r) (w.1 b r i)) → limitDir θ η Λ u t 1 1 r w = 0

open HyperLatent (FreeOn)
open FreeNumbersAux

/-! ### Freeness of the numbers -/

section Free

variable {θ : N.Wts} (Λ : Layout) {S : ℕ} {t : Fin S → ℝ}
  {ref : Fin Λ.n → Fin Λ.n}

/-- Coefficients that are not all zero are not all zero at some timestep. -/
private theorem exists_component {A C : Type*} [Zero C] {κ : Fin S × A → C} (h : κ ≠ 0) :
    ∃ j, (fun a => κ (j, a)) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact h (funext fun ⟨j, a⟩ => congrFun (hcon j) a)

/-- The attention weights of the first layer are free. -/
private theorem free_first (hε : 0 < N.ε) (hεq : 0 < N.εq) (hεt : 0 < N.εt)
    (hact : AnalyticOnNhd ℝ N.act Set.univ) (hfree : ∀ j, FreeAt θ Λ (t j))
    (href : ∀ r, (∃ q, Λ.sees r q) → Λ.sees r (ref r)) :
    FreeOn (Y := FreeAtt N Λ S ref) Set.univ fun lam (x : Inputs N Λ S) r k q =>
      firstWeights θ Λ (x.1 k.1) (t k.1) lam r k.2 q := by
  have h := freeOn_attn (X := Inputs N Λ S) (T := Fin Λ.n) (K := Fin S × Fin N.H) Λ.sees ref href
    (fun k r q x => score θ Λ 0 k.2 (attRead θ Λ (t k.1) (rows θ Λ (x.1 k.1))) r q)
    (fun k r q x _ => ana_score θ hεq Λ 0 k.2 (ana_attRead θ hε Λ _ (ana_rows θ hεt hact Λ
      (ana_apply analyticAt_fst k.1))) r q) ?_
  · exact h
  intro κ h1 h2 h3
  -- one timestep, at which the coefficients are not all zero
  obtain ⟨j₀, hj⟩ := exists_component h3
  obtain ⟨u, u', hne⟩ := (hfree j₀).first (fun i => κ (j₀, i)) (fun i => h1 (j₀, i))
    (fun i => h2 (j₀, i)) hj
  obtain ⟨x, x', hx⟩ := exists_ne_of_component (fun j (u : Tokens N Λ.n) => ∑ i, ∑ r, ∑ q,
    (κ (j, i) r q : ℝ) * score θ Λ 0 i (attRead θ Λ (t j) (rows θ Λ u)) r q) j₀ hne
  refine ⟨(x, 0), (x', 0), ?_⟩
  simpa only [Fintype.sum_prod_type] using hx

/-- An input and attention weights of the first layer. -/
private abbrev Hidden (N : Design) (Λ : Layout) : Type :=
  {a : Tokens N Λ.n × (Fin Λ.n → Fin N.H → Fin Λ.n → ℝ) // ∀ r i, IsWeights (Λ.sees r) (a.2 r i)}

/-- The attention weights of a later layer are free, with the numbers of the first layer and other
numbers as further variables. -/
private theorem free_later {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G]
    (hε : 0 < N.ε) (hεq : 0 < N.εq) (hεt : 0 < N.εt)
    (hact : AnalyticOnNhd ℝ N.act Set.univ) (hfree : ∀ j, FreeAt θ Λ (t j))
    (href : ∀ r, (∃ q, Λ.sees r q) → Λ.sees r (ref r)) {b : Fin N.B} (hb : b ≠ 0) :
    FreeOn (Y := FreeAtt N Λ S ref) Set.univ
      fun lam (x : (Inputs N Λ S × FreeAtt N Λ S ref) × G) r k q =>
        softmaxRow (Λ.sees r) (fun q => lam * score θ Λ b k.2 (attRead θ Λ (t k.1)
          (state₁ θ Λ (x.1.1.1 k.1) (t k.1) (attOf Λ x.1.2 k.1))) r q) q := by
  have h := freeOn_attn (X := (Inputs N Λ S × FreeAtt N Λ S ref) × G) (T := Fin Λ.n)
    (K := Fin S × Fin N.H) Λ.sees ref href (fun k r q x => score θ Λ b k.2 (attRead θ Λ (t k.1)
      (state₁ θ Λ (x.1.1.1 k.1) (t k.1) (attOf Λ x.1.2 k.1))) r q) ?_ ?_
  · exact h
  · intro k r q x _
    have h4 : AnalyticAt ℝ (fun x : (Inputs N Λ S × FreeAtt N Λ S ref) × G => x.1.1.1) x :=
      analyticAt_fst.comp_of_eq (analyticAt_fst.comp_of_eq analyticAt_fst rfl) rfl
    have h5 : AnalyticAt ℝ (fun x : (Inputs N Λ S × FreeAtt N Λ S ref) × G => x.1.2) x :=
      analyticAt_snd.comp_of_eq analyticAt_fst rfl
    exact ana_score θ hεq Λ b k.2 (ana_attRead θ hε Λ _ (ana_state₁ θ Λ _ hε hεt hact
      (ana_apply h4 k.1) (ana_attOf Λ h5 k.1))) r q
  · intro κ h1 h2 h3
    obtain ⟨j₀, hj⟩ := exists_component h3
    obtain ⟨u, u', π, π', hπ, hπ', hne⟩ := (hfree j₀).later b hb (fun i => κ (j₀, i))
      (fun i => h1 (j₀, i)) (fun i => h2 (j₀, i)) hj
    obtain ⟨x, x', hx⟩ := exists_ne_of_component (fun j (a : Hidden N Λ) => ∑ i, ∑ r, ∑ q,
      (κ (j, i) r q : ℝ) * score θ Λ b i (attRead θ Λ (t j)
        (state₁ θ Λ a.1.1 (t j) a.1.2)) r q) j₀ (a := ⟨(u, π), hπ⟩) (a' := ⟨(u', π'), hπ'⟩) hne
    refine ⟨(((fun j => (x j).1.1, 0), fun r k q => (x k.1).1.2 r k.2 q), 0),
      (((fun j => (x' j).1.1, 0), fun r k q => (x' k.1).1.2 r k.2 q), 0), ?_⟩
    have h4 := attOf_eq Λ (ref := ref) (π := fun j => (x j).1.2) fun j => (x j).2
    have h5 := attOf_eq Λ (ref := ref) (π := fun j => (x' j).1.2) fun j => (x' j).2
    simpa only [Fintype.sum_prod_type, h4, h5] using hx

/-- The numbers of the gates of a layer are free, with the numbers of the first layer as further
variables. -/
private theorem free_gates (hε : 0 < N.ε) (hεt : 0 < N.εt)
    (hact : AnalyticOnNhd ℝ N.act Set.univ) (hfree : ∀ j, FreeAt θ Λ (t j)) (b : Fin N.B) :
    FreeOn (Y := FreeGates N Λ S) Set.univ
      fun lam (x : Inputs N Λ S × FreeAtt N Λ S ref) k =>
        Real.sigmoid (lam * (mlpRead θ (time Λ (t k.1) k.2.1) (state₁ θ Λ (x.1.1 k.1) (t k.1)
          (attOf Λ x.2 k.1) k.2.1) ⬝ᵥ (mGate θ b)ᵀ k.2.2)) := by
  have h := freeOn_sigmoid (X := Inputs N Λ S × FreeAtt N Λ S ref)
    (K := Fin S × Fin Λ.n × Fin N.hid) (fun k x => mlpRead θ (time Λ (t k.1) k.2.1)
      (state₁ θ Λ (x.1.1 k.1) (t k.1) (attOf Λ x.2 k.1) k.2.1) ⬝ᵥ (mGate θ b)ᵀ k.2.2) ?_ ?_
  · exact h
  · intro k x _
    have h4 : AnalyticAt ℝ (fun x : Inputs N Λ S × FreeAtt N Λ S ref => x.1.1) x :=
      analyticAt_fst.comp_of_eq analyticAt_fst rfl
    exact ana_dot_const (ana_mlpRead θ hε _ (ana_apply (ana_state₁ θ Λ _ hε hεt hact
      (ana_apply h4 k.1) (ana_attOf Λ analyticAt_snd k.1)) k.2.1)) _
  · intro κ h3
    obtain ⟨j₀, hj⟩ : ∃ j, (fun r a => κ (j, r, a)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h3 (funext fun ⟨j, r, a⟩ => congrFun (congrFun (hcon j) r) a)
    obtain ⟨u, u', π, π', hπ, hπ', hne⟩ := (hfree j₀).gate b _ hj
    obtain ⟨x, x', hx⟩ := exists_ne_of_component (fun j (a : Hidden N Λ) => ∑ r, ∑ i,
      (κ (j, r, i) : ℝ) * (mlpRead θ (time Λ (t j) r) (state₁ θ Λ a.1.1 (t j) a.1.2 r)
        ⬝ᵥ (mGate θ b)ᵀ i)) j₀ (a := ⟨(u, π), hπ⟩) (a' := ⟨(u', π'), hπ'⟩) hne
    refine ⟨((fun j => (x j).1.1, 0), fun r k q => (x k.1).1.2 r k.2 q),
      ((fun j => (x' j).1.1, 0), fun r k q => (x' k.1).1.2 r k.2 q), ?_⟩
    have h4 := attOf_eq Λ (ref := ref) (π := fun j => (x j).1.2) fun j => (x j).2
    have h5 := attOf_eq Λ (ref := ref) (π := fun j => (x' j).1.2) fun j => (x' j).2
    simpa only [Fintype.sum_prod_type, h4, h5] using hx

/-! ### The scales of one group of layers after the other -/

variable {Λ}

/-- The scale `1` for the first layer, and the scales `c` for the later layers. -/
private def extend (c : {b : Fin N.B // b ≠ 0} → ℝ) (b : Fin N.B) : ℝ :=
  if h : b = 0 then 1 else c ⟨b, h⟩

/-- **The scales of the later attention layers,** with free numbers of the first layer and of the
gates. -/
private theorem exists_scales_later (hε : 0 < N.ε) (hεq : 0 < N.εq) (hεt : 0 < N.εt)
    (hact : AnalyticOnNhd ℝ N.act Set.univ) (hfree : ∀ j, FreeAt θ Λ (t j))
    (href : ∀ r, (∃ q, Λ.sees r q) → Λ.sees r (ref r)) {k : ℕ}
    (h : ∀ V : Submodule ℝ N.Wts, (∀ η ∈ V, ∀ j, FreeFlat θ η Λ (t j)) → Module.finrank ℝ V ≤ k) :
    ∃ l : Fin N.B → ℝ, l 0 = 1 ∧ (∀ b, 0 < l b) ∧ ∀ V : Submodule ℝ N.Wts,
      (∀ η ∈ V, ∀ (x : Fin S → Tokens N Λ.n) (y : FreeAtt N Λ S ref)
        (g : Fin N.B → FreeGates N Λ S), limitMap θ Λ t l 1 x (fun j =>
          ((laterNumbers θ Λ (x j) (t j) l 1 (attOf Λ y j)).1, fun b r a => g b (j, r, a))) η = 0) →
      Module.finrank ℝ V ≤ k := by
  -- the state: the inputs, the numbers of the first layer and those of the gates
  let X := (Inputs N Λ S × FreeAtt N Λ S ref) × (Fin N.B → FreeGates N Λ S)
  let ι := {b : Fin N.B // b ≠ 0}
  let num : ι → ℝ → X → FreeAtt N Λ S ref := fun b lam x r k q =>
    softmaxRow (Λ.sees r) (fun q => lam * score θ Λ b k.2 (attRead θ Λ (t k.1)
      (state₁ θ Λ (x.1.1.1 k.1) (t k.1) (attOf Λ x.1.2 k.1))) r q) q
  let w : X × (ι → FreeAtt N Λ S ref) → Fin S → Numbers N Λ.n := fun p j =>
    (fun b => if hb : b = 0 then attOf Λ p.1.1.2 j else attOf Λ (p.2 ⟨b, hb⟩) j,
      fun b r a => p.1.2 b (j, r, a))
  have hx : ∀ p : X × (ι → FreeAtt N Λ S ref), AnalyticAt ℝ
      (fun p : X × (ι → FreeAtt N Λ S ref) => p.1.1.1.1) p := fun p =>
    analyticAt_fst.comp_of_eq (analyticAt_fst.comp_of_eq (analyticAt_fst.comp_of_eq
      analyticAt_fst rfl) rfl) rfl
  have hw : ∀ (p : X × (ι → FreeAtt N Λ S ref)) j, AnalyticAt ℝ (fun p => w p j) p := by
    intro p j
    refine AnalyticAt.prod (AnalyticAt.pi fun b => ?_)
      (AnalyticAt.pi fun b => AnalyticAt.pi fun r => AnalyticAt.pi fun a => ?_)
    · by_cases hb : b = 0
      · simp only [hb, dite_true]
        exact ana_attOf Λ (analyticAt_snd.comp_of_eq (analyticAt_fst.comp_of_eq
          analyticAt_fst rfl) rfl) j
      · simp only [hb, dite_false]
        exact ana_attOf Λ (ana_apply (ι := ι) analyticAt_snd ⟨b, hb⟩) j
    · exact ana_apply (ana_apply (f := fun p : X × (ι → FreeAtt N Λ S ref) => p.1.2)
        (analyticAt_snd.comp_of_eq analyticAt_fst rfl) b) (j, r, a)
  have h1 := exists_scales_affine (r := k) num (fun b =>
    free_later Λ hε hεq hεt hact hfree href b.2)
    (fun b lam x _ => AnalyticAt.pi fun r => AnalyticAt.pi fun k => AnalyticAt.pi fun q => by
      have h4 : AnalyticAt ℝ (fun x : X => x.1.1.1) x :=
        analyticAt_fst.comp_of_eq (analyticAt_fst.comp_of_eq analyticAt_fst rfl) rfl
      have h5 : AnalyticAt ℝ (fun x : X => x.1.2) x :=
        analyticAt_snd.comp_of_eq analyticAt_fst rfl
      exact ana_apply (ana_softmaxRow _ fun q => analyticAt_const.fun_mul
        (ana_score θ hεq Λ b k.2 (ana_attRead θ hε Λ _ (ana_state₁ θ Λ _ hε hεt hact
          (ana_apply h4 k.1) (ana_attOf Λ h5 k.1))) r q)) q.1)
    (fun c p => limitMap θ Λ t (extend c) 1 p.1.1.1.1 (w p))
    (fun c p => limitMap_affine θ Λ t (l := extend) (m := fun _ => 1)
      (α := fun b => if b = 0 then 1 else 0) (α' := 1)
      (β := fun k b => if k.1 = b then 1 else 0) (β' := 0)
      (fun c b => by
        by_cases hb : b = 0
        · subst hb
          have : ∀ k : ι, ¬ k.1 = 0 := fun k => k.2
          simp [extend, this]
        · have : ∀ k : ι, (k.1 = b) = (k = ⟨b, hb⟩) := fun k => by rw [Subtype.ext_iff]
          simp [extend, hb, this])
      (fun c b => by simp) _ _ c)
    (fun c η p _ => ana_limitMap θ Λ t hε hεq hεt hact (hx p) (hw p) _ _ η)
    (fun W hW => h W fun η hη j u w' r hr hw' => by
      -- all inputs and all numbers occur
      let yy : Fin N.B → FreeAtt N Λ S ref := fun b r k q => w'.1 b r k.2 q
      have h2 := hW η hη ((((fun _ => u, 0), yy 0), fun b k => w'.2 b k.2.1 k.2.2),
        fun b => yy b)
      have h3 := congrFun (congrFun h2 j) ⟨r, hr⟩
      rw [limitMap_apply] at h3
      have h4 : ∀ b, attOf Λ (yy b) j = w'.1 b := fun b =>
        attOf_eq Λ (π := fun _ => w'.1 b) (fun _ => hw' b) j
      have h5 : extend (N := N) 1 = 1 := funext fun b => by simp [extend]
      have h6 : w ((((fun _ => u, 0), yy 0), fun b k => w'.2 b k.2.1 k.2.2),
          fun b => yy b) j = w' := by
        refine Prod.ext (funext fun b => ?_) rfl
        by_cases hb : b = 0
        · simp only [w, hb, dite_true, h4]
        · simp only [w, hb, dite_false, h4]
      rw [h5, h6] at h3
      exact h3)
  obtain ⟨c, hc, h2⟩ := h1
  have hc' : ∀ b (hb : b ≠ 0), extend c b = c ⟨b, hb⟩ := fun b hb => by simp [extend, hb]
  refine ⟨extend c, by simp [extend], fun b => ?_, fun V hV => h2 V fun η hη x => ?_⟩
  · by_cases hb : b = 0
    · simp [extend, hb]
    · rw [hc' b hb]
      exact hc _
  · -- the numbers of the later attention layers
    rw [← hV η hη x.1.1.1 x.1.2 x.2]
    refine congrArg (fun w => limitMap θ Λ t (extend c) 1 x.1.1.1 w η) (funext fun j => ?_)
    refine Prod.ext (funext fun b => ?_) rfl
    by_cases hb : b = 0
    · simp only [w, laterNumbers, hb, dite_true, ite_true]
    · simp only [w, laterNumbers, hb, dite_false, ite_false, hc' b hb]
      exact funext fun r => funext fun i => rowOf_eq (isWeights_softmaxRow _)

/-- **The scales of the gates,** with free numbers of the first layer. -/
private theorem exists_scales_gates (hε : 0 < N.ε) (hεq : 0 < N.εq) (hεt : 0 < N.εt)
    (hact : AnalyticOnNhd ℝ N.act Set.univ) (hfree : ∀ j, FreeAt θ Λ (t j)) {k : ℕ}
    {l : Fin N.B → ℝ} (h : ∀ V : Submodule ℝ N.Wts,
      (∀ η ∈ V, ∀ (x : Fin S → Tokens N Λ.n) (y : FreeAtt N Λ S ref)
        (g : Fin N.B → FreeGates N Λ S), limitMap θ Λ t l 1 x (fun j =>
          ((laterNumbers θ Λ (x j) (t j) l 1 (attOf Λ y j)).1, fun b r a => g b (j, r, a))) η = 0) →
      Module.finrank ℝ V ≤ k) :
    ∃ m : Fin N.B → ℝ, (∀ b, 0 < m b) ∧ ∀ V : Submodule ℝ N.Wts,
      (∀ η ∈ V, ∀ (x : Fin S → Tokens N Λ.n) (y : FreeAtt N Λ S ref),
        limitMap θ Λ t l m x (fun j => laterNumbers θ Λ (x j) (t j) l m (attOf Λ y j)) η = 0) →
      Module.finrank ℝ V ≤ k := by
  -- the state: the inputs and the numbers of the first layer
  let X := Inputs N Λ S × FreeAtt N Λ S ref
  let num : Fin N.B → ℝ → X → FreeGates N Λ S := fun b lam x k =>
    Real.sigmoid (lam * (mlpRead θ (time Λ (t k.1) k.2.1) (state₁ θ Λ (x.1.1 k.1) (t k.1)
      (attOf Λ x.2 k.1) k.2.1) ⬝ᵥ (mGate θ b)ᵀ k.2.2))
  let w : X × (Fin N.B → FreeGates N Λ S) → Fin S → Numbers N Λ.n := fun p j =>
    ((laterNumbers θ Λ (p.1.1.1 j) (t j) l 1 (attOf Λ p.1.2 j)).1, fun b r a => p.2 b (j, r, a))
  have hx : ∀ p : X × (Fin N.B → FreeGates N Λ S), AnalyticAt ℝ
      (fun p : X × (Fin N.B → FreeGates N Λ S) => p.1.1.1) p := fun p =>
    analyticAt_fst.comp_of_eq (analyticAt_fst.comp_of_eq analyticAt_fst rfl) rfl
  have hw : ∀ (p : X × (Fin N.B → FreeGates N Λ S)) j, AnalyticAt ℝ (fun p => w p j) p := by
    intro p j
    refine AnalyticAt.prod ?_
      (AnalyticAt.pi fun b => AnalyticAt.pi fun r => AnalyticAt.pi fun a => ?_)
    · exact analyticAt_fst.comp_of_eq (ana_laterNumbers θ Λ hε hεq hεt hact (ana_apply (hx p) j)
        (t j) l 1 (ana_attOf Λ (analyticAt_snd.comp_of_eq analyticAt_fst rfl) j)) rfl
    · exact ana_apply (ana_apply (f := fun p : X × (Fin N.B → FreeGates N Λ S) => p.2)
        analyticAt_snd b) (j, r, a)
  have h1 := exists_scales_affine (r := k) num (fun b => free_gates Λ hε hεt hact hfree b)
    (fun b lam x _ => AnalyticAt.pi fun k => by
      have h4 : AnalyticAt ℝ (fun x : X => x.1.1) x :=
        analyticAt_fst.comp_of_eq analyticAt_fst rfl
      exact ana_sigmoid (analyticAt_const.fun_mul (ana_dot_const (ana_mlpRead θ hε _
        (ana_apply (ana_state₁ θ Λ _ hε hεt hact (ana_apply h4 k.1)
          (ana_attOf Λ analyticAt_snd k.1)) k.2.1)) _)))
    (fun m p => limitMap θ Λ t l m p.1.1.1 (w p))
    (fun m p => limitMap_affine θ Λ t (l := fun _ => l) (m := fun m => m)
      (α := l) (α' := 0) (β := 0) (β' := fun k b => if k = b then 1 else 0)
      (fun c b => by simp) (fun c b => by simp) _ _ m)
    (fun m η p _ => ana_limitMap θ Λ t hε hεq hεt hact (hx p) (hw p) _ _ η)
    (fun W hW => h W fun η hη x y g => hW η hη (((x, 0), y), g))
  obtain ⟨m, hm, h2⟩ := h1
  exact ⟨m, hm, fun V hV => h2 V fun η hη x => hV η hη x.1.1 x.2⟩

/-- **The scale of the first layer.** -/
private theorem exists_scales_first (hε : 0 < N.ε) (hεq : 0 < N.εq) (hεt : 0 < N.εt)
    (hact : AnalyticOnNhd ℝ N.act Set.univ) (hfree : ∀ j, FreeAt θ Λ (t j))
    (href : ∀ r, (∃ q, Λ.sees r q) → Λ.sees r (ref r)) {k : ℕ} {l m : Fin N.B → ℝ} (hl : l 0 = 1)
    (h : ∀ V : Submodule ℝ N.Wts,
      (∀ η ∈ V, ∀ (x : Fin S → Tokens N Λ.n) (y : FreeAtt N Λ S ref),
        limitMap θ Λ t l m x (fun j => laterNumbers θ Λ (x j) (t j) l m (attOf Λ y j)) η = 0) →
      Module.finrank ℝ V ≤ k) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ V : Submodule ℝ N.Wts,
      (∀ η ∈ V, ∀ x : Fin S → Tokens N Λ.n,
        limitMap θ Λ t (Function.update l 0 lam) m x (fun j =>
          realNumbers θ Λ (x j) (t j) (Function.update l 0 lam) m) η = 0) →
      Module.finrank ℝ V ≤ k := by
  let num : Unit → ℝ → Inputs N Λ S → FreeAtt N Λ S ref := fun _ lam x r k q =>
    firstWeights θ Λ (x.1 k.1) (t k.1) lam r k.2 q
  let w : Inputs N Λ S × (Unit → FreeAtt N Λ S ref) → Fin S → Numbers N Λ.n := fun p j =>
    laterNumbers θ Λ (p.1.1 j) (t j) l m (attOf Λ (p.2 ()) j)
  have hx : ∀ p : Inputs N Λ S × (Unit → FreeAtt N Λ S ref), AnalyticAt ℝ
      (fun p : Inputs N Λ S × (Unit → FreeAtt N Λ S ref) => p.1.1) p := fun p =>
    analyticAt_fst.comp_of_eq analyticAt_fst rfl
  have hw : ∀ (p : Inputs N Λ S × (Unit → FreeAtt N Λ S ref)) j,
      AnalyticAt ℝ (fun p => w p j) p := fun p j =>
    ana_laterNumbers θ Λ hε hεq hεt hact (ana_apply (hx p) j) (t j) l m
      (ana_attOf Λ (ana_apply (ι := Unit) analyticAt_snd ()) j)
  have h1 := exists_scales_affine (r := k) num (fun _ => free_first Λ hε hεq hεt hact hfree href)
    (fun _ lam x _ => AnalyticAt.pi fun r => AnalyticAt.pi fun k => AnalyticAt.pi fun q =>
      ana_apply (ana_softmaxRow _ fun q => analyticAt_const.fun_mul
        (ana_score θ hεq Λ 0 k.2 (ana_attRead θ hε Λ _ (ana_rows θ hεt hact Λ
          (ana_apply analyticAt_fst k.1))) r q)) q.1)
    (fun c p => limitMap θ Λ t (Function.update l 0 (c ())) m p.1.1 (w p))
    (fun c p => limitMap_affine θ Λ t (l := fun c => Function.update l 0 (c ())) (m := fun _ => m)
      (α := Function.update l 0 0) (α' := m) (β := fun _ b => if b = 0 then 1 else 0) (β' := 0)
      (fun c b => by
        by_cases hb : b = 0
        · subst hb
          simp
        · simp [hb])
      (fun c b => by simp) _ _ c)
    (fun c η p _ => ana_limitMap θ Λ t hε hεq hεt hact (hx p) (hw p) _ _ η)
    (fun W hW => h W fun η hη x y => by
      have h2 := hW η hη ((x, 0), fun _ => y)
      have h3 : Function.update l 0 ((1 : Unit → ℝ) ()) = l := by
        rw [Pi.one_apply, ← hl, Function.update_eq_self]
      rw [h3] at h2
      exact h2)
  obtain ⟨c, hc, h2⟩ := h1
  refine ⟨c (), hc (), fun V hV => h2 V fun η hη x => ?_⟩
  -- the numbers of the first layer at the scale `c ()`
  rw [← hV η hη x.1]
  refine congrArg (fun w => limitMap θ Λ t (Function.update l 0 (c ())) m x.1 w η)
    (funext fun j => ?_)
  rw [← laterNumbers_firstWeights θ Λ (x.1 j) (t j) (l' := l) m fun b hb =>
    (Function.update_of_ne hb _ _).symm, Function.update_self]
  refine congrArg (laterNumbers θ Λ (x.1 j) (t j) l m) ?_
  exact attOf_eq Λ (π := fun j => firstWeights θ Λ (x.1 j) (t j) (c ()))
    (fun j r i => isWeights_softmaxRow _) j

end Free

/-! ### The two theorems -/

/-- **The scales of the layers:** if the directions with `FreeFlat` at the timesteps `t j` form a
space of dimension at most `k`, there are positive scales of the layers at which the directions
along which the limit of the derivative vanishes, at the numbers of the layers, form a space of
dimension at most `k`. -/
theorem exists_scales (hε : 0 < N.ε) (hεq : 0 < N.εq) (hεt : 0 < N.εt)
    (hact : AnalyticOnNhd ℝ N.act Set.univ) {θ : N.Wts} {Λ : Layout} {S : ℕ} {t : Fin S → ℝ}
    (hfree : ∀ j, FreeAt θ Λ (t j)) {k : ℕ}
    (h : ∀ V : Submodule ℝ N.Wts, (∀ η ∈ V, ∀ j, FreeFlat θ η Λ (t j)) → Module.finrank ℝ V ≤ k) :
    ∃ l m : Fin N.B → ℝ, (∀ b, 0 < l b) ∧ (∀ b, 0 < m b) ∧ ∀ V : Submodule ℝ N.Wts,
      (∀ η ∈ V, ∀ j (u : Tokens N Λ.n) (r : Fin Λ.n), Λ.kind r = .target →
        limitDir θ η Λ u (t j) l m r (realNumbers θ Λ u (t j) l m) = 0) →
      Module.finrank ℝ V ≤ k := by
  classical
  -- every token that sees a token gets one of them as its reference
  let ref : Fin Λ.n → Fin Λ.n := fun r => if hr : ∃ q, Λ.sees r q then hr.choose else r
  have href : ∀ r, (∃ q, Λ.sees r q) → Λ.sees r (ref r) := fun r hr => by
    simp only [ref, hr, dite_true]
    exact hr.choose_spec
  -- one group of layers after the other
  obtain ⟨l, hl, hlpos, h1⟩ := exists_scales_later (ref := ref) hε hεq hεt hact hfree href h
  obtain ⟨m, hm, h2⟩ := exists_scales_gates hε hεq hεt hact hfree h1
  obtain ⟨lam, hlam, h3⟩ := exists_scales_first hε hεq hεt hact hfree href hl h2
  refine ⟨Function.update l 0 lam, m, fun b => ?_, hm, fun V hV => h3 V fun η hη x => ?_⟩
  · by_cases hb : b = 0
    · subst hb
      rwa [Function.update_self]
    · rw [Function.update_of_ne hb]
      exact hlpos b
  · exact funext fun j => funext fun r => hV η hη j (x j) r r.2

/-- **From free numbers to the network:** if the directions with `FreeFlat` at the timesteps `t j`
form a space of dimension at most `k`, there are weights at which the flat directions of the
network, for the inputs with the layout `Λ`, these timesteps and all target tokens, form a space of
dimension at most `k`. -/
theorem exists_finrank_flatOn_le (hε : 0 < N.ε) (hεq : 0 < N.εq) (hεt : 0 < N.εt)
    (hact : AnalyticOnNhd ℝ N.act Set.univ) {θ : N.Wts} {Λ : Layout} {S : ℕ} {t : Fin S → ℝ}
    (hfree : ∀ j, FreeAt θ Λ (t j)) {k : ℕ}
    (h : ∀ V : Submodule ℝ N.Wts, (∀ η ∈ V, ∀ j, FreeFlat θ η Λ (t j)) → Module.finrank ℝ V ≤ k) :
    ∃ θ' : N.Wts, Module.finrank ℝ (flatOn (fun (θ : N.Wts)
      (z : Fin S × Tokens N Λ.n × {r : Fin Λ.n // Λ.kind r = .target}) =>
        eval θ (input Λ z.2.1 (t z.1) z.2.2)) θ') ≤ k := by
  obtain ⟨l, m, hl, hm, hlm⟩ := exists_scales hε hεq hεt hact hfree h
  -- `scaleWts l m` multiplies every entry by a number that is not zero
  let c : N.Entry → ℝ := scaleWts l m fun _ => 1
  have hc : ∀ e, c e ≠ 0 := by
    intro e
    cases e
    case gQ b x => exact mul_ne_zero (hl b).ne' one_ne_zero
    case gate b a j => exact mul_ne_zero (hm b).ne' one_ne_zero
    case output b j a => exact mul_ne_zero (inv_ne_zero (hm b).ne') one_ne_zero
    all_goals exact one_ne_zero
  have hscale : ∀ η : N.Wts, diagEquiv c hc η = scaleWts l m η := by
    intro η
    funext e
    cases e
    case gQ b x => show l b * 1 * _ = l b * _; rw [mul_one]
    case gate b a j => show m b * 1 * _ = m b * _; rw [mul_one]
    case output b j a => show (m b)⁻¹ * 1 * _ = (m b)⁻¹ * _; rw [mul_one]
    all_goals exact one_mul _
  -- `smallDir δ` as well, for `δ ≠ 0`
  have hs : ∀ (δ : ℝ) (e : N.Entry), (if δ = 0 then 1 else if role e = .read then δ⁻¹ else 1) ≠ 0 :=
    fun δ e => by
      by_cases hδ : δ = 0
      · simp only [hδ, ite_true, ne_eq, one_ne_zero, not_false_eq_true]
      · simp only [hδ, ite_false]
        split_ifs
        · exact inv_ne_zero hδ
        · exact one_ne_zero
  -- the limit of the derivative at the rescaled weights
  let J : Fin S × Tokens N Λ.n × {r : Fin Λ.n // Λ.kind r = .target} →
      N.Wts →ₗ[ℝ] (Fin N.dOut → ℝ) := fun z =>
    LinearMap.proj (R := ℝ) (φ := fun _ => Fin N.dOut → ℝ) z.2.2 ∘ₗ
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin S => _ → Fin N.dOut → ℝ) z.1 ∘ₗ
        limitMap (scaleWts l m θ) Λ t 1 1 (fun _ => z.2.1) fun j =>
          realNumbers (scaleWts l m θ) Λ z.2.1 (t j) 1 1
  obtain ⟨δ, hδ⟩ := exists_finrank_flatOn_le_of_tendsto (k := k) (fun (θ : N.Wts)
      (z : Fin S × Tokens N Λ.n × {r : Fin Λ.n // Λ.kind r = .target}) =>
        eval θ (input Λ z.2.1 (t z.1) z.2.2)) (fun δ => small δ (scaleWts l m θ)) smallDir
    (fun δ => diagEquiv _ (hs δ)) (fun δ hδ η => by
      funext e
      simp only [smallDir, diagEquiv_apply, hδ, ite_false]
      split_ifs
      · rfl
      · rw [one_mul]) J
    (fun z η => tendsto_fderiv_eval _ η Λ z.2.1 (t z.1) hε hεq hact z.2.2) fun V hV => by
      -- the directions with limit zero are the images of those in `exists_scales`
      have h1 : Module.finrank ℝ (V.comap (diagEquiv c hc).toLinearMap) ≤ k := by
        refine hlm _ fun η hη j u r hr => ?_
        have h2 := hV _ (Submodule.mem_comap.1 hη) (j, u, ⟨r, hr⟩)
        have h3 : limitDir (scaleWts l m θ) (diagEquiv c hc η) Λ u (t j) 1 1 r
            (realNumbers (scaleWts l m θ) Λ u (t j) 1 1) = 0 := h2
        rwa [hscale, limitDir_scaleWts hεq (fun b => (hm b).ne'), realNumbers_scaleWts] at h3
      rwa [Submodule.comap_equiv_eq_map_symm,
        LinearEquiv.finrank_map_eq (diagEquiv c hc).symm V] at h1
  exact ⟨_, hδ⟩

end Diffusion.Qwen21.Design
