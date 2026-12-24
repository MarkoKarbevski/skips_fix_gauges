import SkipsLean.Depth.SuffixZeroClaim
import SkipsLean.DepthMixed.BlockStep

/-!
# Weights that are good at a hidden state, near inputs with equal tokens

Paper (dimension paper), Appendix D.2: "Good weights", with the conditions (G1) to (G3), and Lemma
D.2 (i), the readout. "The note" in the comments of this folder is "Skipless transformers at depth,
without normalization and under RMSNorm with `ε = 0`" (22 December 2026), whose proof is Appendix D
of the paper now: its proposition "The end" is Lemma D.2 (ii), "The step" is Proposition D.3, and
its lemmas "The families are free" and "Dimension" are parts (i) and (ii) of Lemma D.4. It removes
one block at a time from networks of attention blocks and MLP blocks without skip connections, in
two cases: without normalization, case (n), and under pre-RMSNorm with `ε = 0`, case (0). The
argument stays near hidden states whose rows are all equal: attention maps such a hidden state to
another one with equal rows, so for `ε = 0` no row vanishes nearby.

A `Bool` tells the cases apart: `false` is the case (n), `true` the case (0).

* `chi0 z`: the map before every read, the identity or RMSNorm with `ε = 0`; `rowsEq T v`: the
  matrix with all rows equal to `v`; `tangent0 z Z n`: the derivative of `chi0 z` along `h Z`,
  written with `n = chi0 z h`.
* `Rad0 z h u`: `u = 0` in the case (n), and every row of `u` is a multiple of the same row of `h`
  in the case (0).
* `NonzeroFrom A θ k h`: no row of the hidden states `h_k = h, h_{k+1}, …, h_L` vanishes.
* `FlatAt A θ k h₀`: the note's `Flat_k(θ, h₀)`.
* `GoodAt A z θ k v r`: `θ` is good at `k` with the number `r`, at the row `v`.
* `symDim z d`: the dimension `g` of the changes of basis at one hidden state.
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

/-- The matrix with all rows equal to `v`. -/
def rowsEq (T : Type*) {m : Type*} (v : m → ℝ) : Matrix T m ℝ := Matrix.of fun _ => v

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

/-- The map before every read: the identity in the case (n) (`z = false`), RMSNorm with `ε = 0` in
the case (0) (`z = true`). -/
noncomputable def chi0 (z : Bool) : Matrix T d ℝ → Matrix T d ℝ := if z then rmsNorm 0 else id

/-- The derivative of `chi0 z` at `h` along `h Z`, written with `n = chi0 z h`: `n Z` in the case
(n), and `n Z - (⟨n Z, n⟩ / d) n` row by row in the case (0). -/
noncomputable def tangent0 (z : Bool) (Z : Matrix d d ℝ) (n : Matrix T d ℝ) : Matrix T d ℝ :=
  if z then tangentRMS Z n else n * Z

/-- `u` lies in `Rad(h)`: `u = 0` in the case (n), and every row of `u` is a multiple of the same
row of `h` in the case (0). -/
def Rad0 (z : Bool) (h u : Matrix T d ℝ) : Prop :=
  ∀ t, ∃ a : ℝ, u t = a • h t ∧ (z = false → a = 0)

/-- The dimension of the changes of basis at one hidden state: `d²` in the case (n), and
`d (d - 1) / 2 + 1` in the case (0). -/
def symDim (z : Bool) (d : Type*) [Fintype d] : ℕ :=
  if z then Fintype.card d * (Fintype.card d - 1) / 2 + 1 else Fintype.card d ^ 2

/-- No row of the hidden states `h_k = h, h_{k+1}, …, h_L` vanishes, when the hidden state `h_k` is
set to `h` in the network without skips. -/
def NonzeroFrom (A : Arch T d L) (θ : Params A dIn dOut) : Fin (L + 1) → Matrix T d ℝ → Prop :=
  Fin.reverseInduction (motive := fun _ => Matrix T d ℝ → Prop) (fun h => ∀ t, h t ≠ 0)
    (fun ℓ P h => (∀ t, h t ≠ 0) ∧ P (A.f ℓ (A.χ h * θ.read ℓ) * θ.write ℓ))

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
theorem nonzeroFrom_last (A : Arch T d L) (θ : Params A dIn dOut) (h : Matrix T d ℝ) :
    NonzeroFrom A θ (Fin.last L) h ↔ ∀ t, h t ≠ 0 := by
  simp [NonzeroFrom]

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
theorem nonzeroFrom_castSucc (A : Arch T d L) (θ : Params A dIn dOut) (ℓ : Fin L)
    (h : Matrix T d ℝ) : NonzeroFrom A θ ℓ.castSucc h ↔
      (∀ t, h t ≠ 0) ∧ NonzeroFrom A θ ℓ.succ (A.f ℓ (A.χ h * θ.read ℓ) * θ.write ℓ) := by
  simp [NonzeroFrom]

/-- The left side of the note's identity (1) for the hidden state `h_k = h`:
`𝐃𝓑_{>k}(h) (h Z) + 𝐃_θ 𝓑_{>k}(h) η`. -/
noncomputable def flatLHS (A : Arch T d L) (θ : Params A dIn dOut) (k : Fin (L + 1))
    (h : Matrix T d ℝ) (p : Matrix d d ℝ × Params A dIn dOut) : Matrix T dOut ℝ :=
  fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k h') h (h * p.1)
    + fderiv ℝ (fun θ' : Params A dIn dOut => suffix A 0 θ' k h) θ p.2

/-- The note's `Flat_k(θ, h₀)`: the `(Z, η)`, with `η` a direction of the weights of the blocks
after `h_k` and of `D`, that satisfy the note's identity (1) at all hidden states `h` near `h₀`. -/
def FlatAt (A : Arch T d L) (θ : Params A dIn dOut) (k : Fin (L + 1)) (h₀ : Matrix T d ℝ) :
    Submodule ℝ (Matrix d d ℝ × Params A dIn dOut) where
  carrier := {p | p.2.E = 0 ∧
    (∀ ℓ : Fin L, ℓ.castSucc < k → p.2.read ℓ = 0 ∧ p.2.write ℓ = 0) ∧
    ∀ᶠ h in 𝓝 h₀, flatLHS A θ k h p = 0}
  zero_mem' := by
    refine ⟨rfl, fun ℓ _ => ⟨rfl, rfl⟩, Eventually.of_forall fun h => ?_⟩
    simp [flatLHS]
  add_mem' := by
    rintro p q ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨?_, fun ℓ hℓ => ⟨?_, ?_⟩, ?_⟩
    · show p.2.E + q.2.E = 0
      rw [h1, h1', add_zero]
    · show p.2.read ℓ + q.2.read ℓ = 0
      rw [(h2 ℓ hℓ).1, (h2' ℓ hℓ).1, add_zero]
    · show p.2.write ℓ + q.2.write ℓ = 0
      rw [(h2 ℓ hℓ).2, (h2' ℓ hℓ).2, add_zero]
    · filter_upwards [h3, h3'] with h a b
      have : flatLHS A θ k h (p + q) = flatLHS A θ k h p + flatLHS A θ k h q := by
        simp only [flatLHS, Prod.fst_add, Prod.snd_add, Matrix.mul_add, map_add]
        abel
      rw [this, a, b, add_zero]
  smul_mem' := by
    rintro c p ⟨h1, h2, h3⟩
    refine ⟨?_, fun ℓ hℓ => ⟨?_, ?_⟩, ?_⟩
    · show c • p.2.E = 0
      rw [h1, smul_zero]
    · show c • p.2.read ℓ = 0
      rw [(h2 ℓ hℓ).1, smul_zero]
    · show c • p.2.write ℓ = 0
      rw [(h2 ℓ hℓ).2, smul_zero]
    · filter_upwards [h3] with h a
      have : flatLHS A θ k h (c • p) = c • flatLHS A θ k h p := by
        simp only [flatLHS, Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, map_smul, smul_add]
      rw [this, a, smul_zero]

/-- **"`θ` is good at `k` with the number `r`",** at the row `v`: (a) no row of the hidden states
`h_k = 1 v, h_{k+1}, …, h_L` vanishes; (b) arbitrarily close to `1 v` there are `h` at which the
kernel of `𝐃𝓑_{>k}(h)` is contained in `Rad(h)`; (c) `dim Flat_k(θ, 1 v) ≤ r`. -/
structure GoodAt (A : Arch T d L) (z : Bool) (θ : Params A dIn dOut) (k : Fin (L + 1)) (v : d → ℝ)
    (r : ℕ) : Prop where
  nonzero : NonzeroFrom A θ k (rowsEq T v)
  deriv : ∃ᶠ h in 𝓝 (rowsEq T v), ∀ u : Matrix T d ℝ,
    fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k h') h u = 0 → Rad0 z h u
  finrank_le : Module.finrank ℝ (FlatAt A θ k (rowsEq T v)) ≤ r

/-- The parameters `θ` with the weights of block `k` replaced by the read `R` and the write `V`. -/
def Params.setBlock {A : Arch T d L} (θ : Params A dIn dOut) (k : Fin L) (R : Matrix d (A.r k) ℝ)
    (V : Matrix (A.w k) d ℝ) : Params A dIn dOut :=
  { θ with read := Function.update θ.read k R, write := Function.update θ.write k V }

/-! ### The last hidden state: helpers -/

omit [Fintype T] [Fintype dIn] in
/-- Helper: a matrix of rank its number of rows has a right inverse. -/
private theorem exists_right_inverse_gl [DecidableEq d] {D : Matrix d dOut ℝ}
    (hD : D.rank = Fintype.card d) : ∃ R : Matrix dOut d ℝ, D * R = 1 :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.1
    (Matrix.mulVec_surjective_iff_rank_eq_card.2 hD)

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper: `‖v‖² / d > 0` for a row `v ≠ 0`. -/
private theorem dotProduct_self_div_pos_gl {v : d → ℝ} (hv : v ≠ 0) :
    0 < (v ⬝ᵥ v) / (Fintype.card d : ℝ) := by
  have h1 : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (v j))
      (fun h => hv (dotProduct_self_eq_zero.1 h.symm))
  obtain ⟨j, -⟩ := Function.ne_iff.1 hv
  exact div_pos h1 (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j⟩))

omit [Fintype dIn] [Fintype dOut] in
/-- Helper: `chi0 z` is analytic at every matrix without a zero row. -/
private theorem analyticAt_chi0_gl (z : Bool) (h : Matrix T d ℝ) (hh : ∀ t, h t ≠ 0) :
    AnalyticAt ℝ (chi0 z : Matrix T d ℝ → Matrix T d ℝ) h := by
  cases z
  · exact analyticAt_id
  · exact analyticAt_rmsNorm_zero h hh

omit [Fintype dIn] [Fintype dOut] in
/-- Helper: the kernel of `𝐃χ(h)` is contained in `Rad(h)`. -/
private theorem rad0_of_fderiv_chi0_gl (z : Bool) (h u : Matrix T d ℝ) (hh : ∀ t, h t ≠ 0)
    (hu : fderiv ℝ (chi0 z : Matrix T d ℝ → Matrix T d ℝ) h u = 0) : Rad0 z h u := by
  cases z
  · -- `χ` is the identity
    have e : fderiv ℝ (chi0 false : Matrix T d ℝ → Matrix T d ℝ) h = ContinuousLinearMap.id ℝ _ :=
      fderiv_id
    rw [e] at hu
    intro t
    exact ⟨0, by rw [zero_smul]; exact congrFun hu t, fun _ => rfl⟩
  · -- row `t` is `ρ⁻¹ u_t - c h_t`
    intro t
    have e := congrFun ((fderiv_rmsNorm_zero_apply h u hh).symm.trans hu) t
    have hs := Real.sqrt_pos.2 (dotProduct_self_div_pos_gl (hh t))
    have e' : (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ • u t
        - ((h t ⬝ᵥ u t) / (Fintype.card d : ℝ)
          * (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ ^ 3) • h t = 0 := e
    refine ⟨Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)) * ((h t ⬝ᵥ u t) / (Fintype.card d : ℝ)
          * (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ ^ 3), ?_, fun h0 => by
            cases h0⟩
    rw [mul_smul, ← sub_eq_zero.1 e', smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- Helper: `y ↦ y M`, as a continuous linear map. -/
private noncomputable def mulRightCLM_gl {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (M : Matrix n p ℝ) : Matrix m n ℝ →L[ℝ] Matrix m p ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => y * M
      map_add' := fun a b => Matrix.add_mul a b M
      map_smul' := fun c a => Matrix.smul_mul c a M }

/-- Helper: at `h` without a zero row, the derivative of `𝓑_{>L}(h) = χ(h) D` along `u` is
`(𝐃χ(h) u) D`. -/
private theorem fderiv_suffix_last_gl [DecidableEq d] (A : Arch T d L) (z : Bool)
    (hχ : A.χ = chi0 z) (θ : Params A dIn dOut) (h u : Matrix T d ℝ) (hh : ∀ t, h t ≠ 0) :
    fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ (Fin.last L) h') h u
      = fderiv ℝ (chi0 z : Matrix T d ℝ → Matrix T d ℝ) h u * θ.D := by
  simp only [suffix_last, hχ]
  have hc := (mulRightCLM_gl (m := T) θ.D).hasFDerivAt.comp h
    (analyticAt_chi0_gl z h hh).differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun hc.fderiv u

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `x ↦ 𝐃f(x) (g x)` is analytic where `f` and `g` are. -/
private theorem analyticAt_fderiv_apply_gl {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace F] {f : E → F} {a : G → E} {b : G → E} {x : G}
    (hf : AnalyticAt ℝ f (a x)) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (fun y => fderiv ℝ f (a y) (b y)) x := by
  have h1 := hf.fderiv.comp ha
  exact ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear _).comp₂ h1 hb

omit [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the matrices without a zero row form an open set. -/
private theorem isOpen_nzRows_gl : IsOpen {h : Matrix T d ℝ | ∀ t, h t ≠ 0} := by
  have e : {h : Matrix T d ℝ | ∀ t, h t ≠ 0}
      = Set.pi Set.univ fun _ : T => ({0}ᶜ : Set (d → ℝ)) :=
    Set.ext fun h => ⟨fun hh t _ => hh t, fun hh t => hh t (Set.mem_univ t)⟩
  rw [e]
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_compl_singleton

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper: for `d ≥ 2` the matrices without a zero row form a connected set. -/
private theorem isPreconnected_nzRows_gl (hd : 2 ≤ Fintype.card d) :
    IsPreconnected {h : Matrix T d ℝ | ∀ t, h t ≠ 0} := by
  have e : {h : Matrix T d ℝ | ∀ t, h t ≠ 0}
      = Set.pi Set.univ fun _ : T => ({0}ᶜ : Set (d → ℝ)) :=
    Set.ext fun h => ⟨fun hh t _ => hh t, fun hh t => hh t (Set.mem_univ t)⟩
  rw [e]
  refine isPreconnected_univ_pi fun _ =>
    (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
  rw [rank_fun']
  exact_mod_cast hd

/-- Helper: the left side of the note's (1) at `L`. -/
private theorem flatLHS_last_gl [DecidableEq d] (A : Arch T d L) (z : Bool) (hχ : A.χ = chi0 z)
    (θ : Params A dIn dOut) (h : Matrix T d ℝ) (hh : ∀ t, h t ≠ 0)
    (p : Matrix d d ℝ × Params A dIn dOut) :
    flatLHS A θ (Fin.last L) h p
      = fderiv ℝ (chi0 z : Matrix T d ℝ → Matrix T d ℝ) h (h * p.1) * θ.D
        + chi0 z h * p.2.D := by
  unfold flatLHS
  rw [fderiv_suffix_last_gl A z hχ θ h _ hh, fderiv_params_suffix_last_eq_mul A θ, hχ]

/-- Helper: the left side of the note's (1) at `L` is analytic in `h` where no row vanishes. -/
private theorem analyticOnNhd_flatLHS_last_gl [DecidableEq d] (A : Arch T d L) (z : Bool)
    (hχ : A.χ = chi0 z) (θ : Params A dIn dOut) (p : Matrix d d ℝ × Params A dIn dOut) :
    AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => flatLHS A θ (Fin.last L) h p)
      {h : Matrix T d ℝ | ∀ t, h t ≠ 0} := by
  have hχa : AnalyticOnNhd ℝ (chi0 z : Matrix T d ℝ → Matrix T d ℝ)
      {h : Matrix T d ℝ | ∀ t, h t ≠ 0} := fun h hh => analyticAt_chi0_gl z h hh
  have h1 : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ =>
      fderiv ℝ (chi0 z : Matrix T d ℝ → Matrix T d ℝ) h (h * p.1))
      {h : Matrix T d ℝ | ∀ t, h t ≠ 0} := fun h hh =>
    analyticAt_fderiv_apply_gl (hχa h hh) analyticAt_id
      ((mulRightCLM_gl (m := T) p.1).analyticAt h)
  have h2 : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ =>
      fderiv ℝ (chi0 z : Matrix T d ℝ → Matrix T d ℝ) h (h * p.1) * θ.D)
      {h : Matrix T d ℝ | ∀ t, h t ≠ 0} := fun h hh =>
    ((mulRightCLM_gl (m := T) θ.D).analyticAt _).comp (h1 h hh)
  have h3 : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => chi0 z h * p.2.D)
      {h : Matrix T d ℝ | ∀ t, h t ≠ 0} := fun h hh =>
    ((mulRightCLM_gl (m := T) p.2.D).analyticAt _).comp (hχa h hh)
  exact (h2.add h3).congr isOpen_nzRows_gl fun h hh => (flatLHS_last_gl A z hχ θ h hh p).symm

/-- Helper: `(Z, η) ∈ Flat_L(θ, 1 v)` satisfies the identity at every `h` without a zero row. -/
private theorem flatLHS_last_eq_zero_gl [DecidableEq d] (A : Arch T d L) (z : Bool)
    (hχ : A.χ = chi0 z) (θ : Params A dIn dOut) (hd : 2 ≤ Fintype.card d) (v : d → ℝ) (hv : v ≠ 0)
    {p : Matrix d d ℝ × Params A dIn dOut} (hp : p ∈ FlatAt A θ (Fin.last L) (rowsEq T v))
    (h : Matrix T d ℝ) (hh : ∀ t, h t ≠ 0) : flatLHS A θ (Fin.last L) h p = 0 :=
  (analyticOnNhd_flatLHS_last_gl A z hχ θ p).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_nzRows_gl hd) (z₀ := rowsEq T v) (fun _ => hv) hp.2.2 hh

/-- Helper: `Z` lies in a space of dimension at most `g`: all matrices in the case (n), and the
matrices `Y + β I` with `Y` antisymmetric in the case (0). -/
private theorem fst_mem_of_flatAt_last_gl [DecidableEq d] [Nonempty T] (A : Arch T d L) (z : Bool)
    (hχ : A.χ = chi0 z) (θ : Params A dIn dOut) (hD : θ.D.rank = Fintype.card d)
    (hd : 2 ≤ Fintype.card d) (v : d → ℝ) (hv : v ≠ 0) :
    ∃ N : Submodule ℝ (Matrix d d ℝ), Module.finrank ℝ N ≤ symDim z d ∧
      ∀ p ∈ FlatAt A θ (Fin.last L) (rowsEq T v), p.1 ∈ N := by
  cases z
  · refine ⟨⊤, ?_, fun _ _ => Submodule.mem_top⟩
    rw [finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one]
    exact (sq (Fintype.card d)).ge
  · refine ⟨antisymmetric d ⊔ Submodule.span ℝ {1}, ?_, fun p hp => ?_⟩
    · refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
      rw [finrank_antisymmetric]
      have h1 := finrank_span_le_card (R := ℝ) ({1} : Set (Matrix d d ℝ))
      rw [Set.toFinset_singleton, Finset.card_singleton] at h1
      exact Nat.add_le_add_left h1 _
    · -- Lemma D.5 of the dimension paper
      obtain ⟨Y, β, hY, hZ, -, -⟩ := claimZero_last A θ hχ hD hd p.1 p.2 fun h hh =>
        flatLHS_last_eq_zero_gl A true hχ θ hd v hv hp h hh
      rw [hZ]
      exact Submodule.add_mem_sup (hY _ le_rfl)
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- Helper: `Z = 0` gives `η = 0`. -/
private theorem snd_eq_zero_of_flatAt_last_gl [DecidableEq d] [Nonempty T] (A : Arch T d L)
    (z : Bool) (hχ : A.χ = chi0 z) (θ : Params A dIn dOut)
    (hd : 2 ≤ Fintype.card d) (v : d → ℝ) (hv : v ≠ 0)
    {p : Matrix d d ℝ × Params A dIn dOut} (hp : p ∈ FlatAt A θ (Fin.last L) (rowsEq T v))
    (hZ : p.1 = 0) : p.2 = 0 := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  refine Params.ext' hp.1 (fun ℓ => (hp.2.1 ℓ (Fin.castSucc_lt_last ℓ)).1)
    (fun ℓ => (hp.2.1 ℓ (Fin.castSucc_lt_last ℓ)).2) ?_
  -- the identity at the hidden state with all rows `e_i`: row `i` of `η_D` is `0`
  show p.2.D = 0
  ext i o
  have hne : ∀ t, (rowsEq T (Pi.single i (1 : ℝ)) : Matrix T d ℝ) t ≠ 0 := fun _ h0 => by
    have := congrFun h0 i
    simp [rowsEq] at this
  have e := flatLHS_last_eq_zero_gl A z hχ θ hd v hv hp _ hne
  rw [flatLHS_last_gl A z hχ θ _ hne, hZ, Matrix.mul_zero, map_zero, Matrix.zero_mul,
    zero_add] at e
  have e1 := congrFun (congrFun e t₀) o
  cases z
  · have e2 : (Pi.single i (1 : ℝ) ᵥ* p.2.D) o = 0 := e1
    rw [Matrix.single_one_vecMul] at e2
    exact e2
  · have e2 : (((Real.sqrt ((Pi.single i (1 : ℝ) ⬝ᵥ Pi.single i (1 : ℝ)) / (Fintype.card d : ℝ)
        + 0))⁻¹ • Pi.single i (1 : ℝ)) ᵥ* p.2.D) o = 0 := e1
    have hs := Real.sqrt_pos.2 (dotProduct_self_div_pos_gl (hne t₀))
    rw [add_zero, Matrix.smul_vecMul, Matrix.single_one_vecMul] at e2
    exact (mul_eq_zero.1 e2).resolve_left (inv_ne_zero hs.ne')

/-- **The last hidden state** (the note's proposition; Lemma D.2 (i) of the dimension paper, near
one hidden state): if `D` has rank `d ≥ 2`, then `θ` is good at `L` with the number `g`, at every
row `v ≠ 0`. -/
theorem goodAt_last [DecidableEq d] [Nonempty T] (A : Arch T d L) (z : Bool) (hχ : A.χ = chi0 z)
    (θ : Params A dIn dOut) (hD : θ.D.rank = Fintype.card d) (hd : 2 ≤ Fintype.card d) (v : d → ℝ)
    (hv : v ≠ 0) : GoodAt A z θ (Fin.last L) v (symDim z d) := by
  refine ⟨(nonzeroFrom_last A θ _).2 fun _ => hv, fun hnot => ?_, ?_⟩
  · -- (b) holds at `1 v` itself: `(𝐃χ(h) u) D = 0` gives `𝐃χ(h) u = 0`
    refine hnot.self_of_nhds fun u hu => ?_
    have hh : ∀ t, rowsEq T v t ≠ 0 := fun _ => hv
    obtain ⟨R, hR⟩ := exists_right_inverse_gl hD
    rw [fderiv_suffix_last_gl A z hχ θ _ u hh] at hu
    refine rad0_of_fderiv_chi0_gl z _ u hh ?_
    have e := congrArg (· * R) hu
    simp only [Matrix.mul_assoc, hR, Matrix.mul_one, Matrix.zero_mul] at e
    exact e
  · -- (c): `(Z, η) ↦ Z` is injective on `Flat_L`
    obtain ⟨N, hN, hmem⟩ := fst_mem_of_flatAt_last_gl A z hχ θ hD hd v hv
    let l : FlatAt A θ (Fin.last L) (rowsEq T v) →ₗ[ℝ] N :=
      (LinearMap.fst ℝ _ _ ∘ₗ Submodule.subtype _).codRestrict N fun p => hmem p.1 p.2
    refine (LinearMap.finrank_le_finrank_of_injective (f := l) ?_).trans hN
    refine (injective_iff_map_eq_zero l).2 fun p hp => ?_
    have h1 : p.1.1 = 0 := congrArg Subtype.val hp
    exact Subtype.ext (Prod.ext h1 (snd_eq_zero_of_flatAt_last_gl A z hχ θ hd v hv p.2 h1))

end Skips
