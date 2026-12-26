import NanoRecord.Model.Velocity
import NanoRecord.Model.SymmetriesLocal
import NanoRecord.Model.SymmetriesTables
import NanoRecord.Model.SymmetriesLayer10
import NanoRecord.Model.SymmetriesStream

/-!
# The tangent directions of the lines 7, 8 and 10 to 17 of (S5) are velocities

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, the proof of
Step 5. Families that multiply parameters by a number.

Each theorem says, for one formula of Step 5: there is a curve `σ` of parameters with `σ 0 = θ`
whose velocity at `0` is the vector of the formula (`Tan.*`, the summand of `tangentFun`), and
for all `s` near `0` the parameter `σ s` gives the same function as `θ`.
-/

namespace NanoRecord

open Matrix

section Tools

/-- A constant function has the derivative `0`. -/
private lemma const_vel {f : ℝ → ℝ} {w : ℝ} (h : ∀ s, f s = f 0) (hw : w = 0) :
    HasDerivAt f w 0 := by
  rw [hw, show f = fun _ => f 0 from funext h]
  exact hasDerivAt_const _ _

private lemma sum2 : (0 : ℝ) + 0 = 0 := add_zero 0

private lemma sum3 : (0 : ℝ) + 0 + 0 = 0 := by rw [add_zero, add_zero]

private lemma sum4 : (0 : ℝ) + 0 + 0 + 0 = 0 := by rw [add_zero, add_zero, add_zero]

/-- The factor of a direction `x`: `1 + s x`. -/
private noncomputable def fac (x s : ℝ) : ℝ := 1 + s * x

private lemma fac_zero (x : ℝ) : fac x 0 = 1 := by rw [fac, zero_mul, add_zero]

private lemma fac_deriv (x : ℝ) : HasDerivAt (fac x) x 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const x).const_add 1
  rwa [one_mul] at h

private lemma fac_inv_deriv (x : ℝ) : HasDerivAt (fun s => (fac x s)⁻¹) (-x) 0 := by
  have h := (fac_deriv x).fun_inv (by rw [fac_zero]; exact one_ne_zero)
  rwa [fac_zero, one_pow, div_one] at h

private lemma fac_ne (x : ℝ) : ∀ᶠ s in nhds (0 : ℝ), fac x s ≠ 0 :=
  (fac_deriv x).continuousAt.eventually_ne (by rw [fac_zero]; exact one_ne_zero)

/-- A factor that is `f s` under a condition and `1` otherwise. -/
private lemma ite_deriv (p : Prop) [Decidable p] {f : ℝ → ℝ} {f' : ℝ} (h : HasDerivAt f f' 0) :
    HasDerivAt (fun s => if p then f s else 1) (if p then f' else 0) 0 := by
  by_cases hp : p
  · simpa only [ite_eq_left hp] using h
  · simpa only [ite_eq_right hp] using hasDerivAt_const (0 : ℝ) (1 : ℝ)

/-- An entry multiplied from the right by a factor. -/
private lemma mulr_deriv (a : ℝ) {f : ℝ → ℝ} {f' : ℝ} (h : HasDerivAt f f' 0) :
    HasDerivAt (fun s => a * f s) (f' * a) 0 := by
  rw [mul_comm f' a]; exact h.const_mul a

/-- One entry of a row multiplied by a factor. -/
private lemma update_deriv {ι : Type*} [DecidableEq ι] (r : ι → ℝ) (i j : ι) {f : ℝ → ℝ} {f' : ℝ}
    (h : HasDerivAt f f' 0) :
    HasDerivAt (fun s => Function.update r i (f s * r i) j)
      ((Pi.single i (f' * r i) : ι → ℝ) j) 0 := by
  by_cases hj : j = i
  · subst hj
    simpa only [Function.update_self, Pi.single_eq_same] using h.mul_const (r j)
  · simpa only [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const _ _

/-- `update_deriv` with the inverse factor and the sign outside. -/
private lemma update_inv_deriv {ι : Type*} [DecidableEq ι] (r : ι → ℝ) (i j : ι) (x : ℝ) :
    HasDerivAt (fun s => Function.update r i ((fac x s)⁻¹ * r i) j)
      ((Pi.single i (-(x * r i)) : ι → ℝ) j) 0 := by
  rw [← neg_mul]; exact update_deriv r i j (fac_inv_deriv x)

/-- An entry of a column that is multiplied by a factor under a condition. -/
private lemma col_deriv (a : ℝ) (p : Prop) [Decidable p] {f : ℝ → ℝ} {f' : ℝ}
    (h : HasDerivAt f f' 0) :
    HasDerivAt (fun s => a * if p then f s else 1) ((if p then f' else 0) * a) 0 :=
  mulr_deriv a (ite_deriv p h)

/-- `col_deriv` for one column, with the direction written as `Pi.single`. -/
private lemma single_deriv {ι : Type*} [DecidableEq ι] (a : ℝ) (i j : ι) {f : ℝ → ℝ} {f' : ℝ}
    (h : HasDerivAt f f' 0) :
    HasDerivAt (fun s => a * if j = i then f s else 1) ((Pi.single i f' : ι → ℝ) j * a) 0 := by
  rw [Pi.single_apply]; exact col_deriv a _ h

/-- A row that is multiplied by the inverse factor. -/
private lemma inv_smul_deriv (x a : ℝ) : HasDerivAt (fun s => (fac x s)⁻¹ * a) (-x * a) 0 :=
  (fac_inv_deriv x).mul_const a

/-- An entry of `B_μ` after `Params.scaleMu5`: the entry `a` of the column `k` is multiplied by
`f s` first; for `k = 5` this factor is `1`. -/
private lemma mu5_deriv_B (x a : ℝ) (k : Fin 14) {f : ℝ → ℝ} {f' : ℝ}
    (h : k ≠ 5 → HasDerivAt f f' 0) (h5 : k = 5 → (∀ s, f s = 1) ∧ f' = -x) :
    HasDerivAt (fun s => if k = 5 then (fac x s)⁻¹ * (a * f s) else a * f s) (f' * a) 0 := by
  by_cases hk : k = 5
  · obtain ⟨h1, h2⟩ := h5 hk
    simpa only [ite_eq_left hk, h1, h2, mul_one] using inv_smul_deriv x a
  · simpa only [ite_eq_right hk] using mulr_deriv a (h hk)

/-- An entry of `b_μ` after `Params.scaleMu5`, as in `mu5_deriv_B`. -/
private lemma mu5_deriv_b (x a : ℝ) (k : Fin 14) {f : ℝ → ℝ} {f' : ℝ}
    (h : k ≠ 5 → HasDerivAt f f' 0) (h5 : k = 5 → (∀ s, f s = 1) ∧ f' = -x) :
    HasDerivAt (fun s => if k = 5 then (fac x s)⁻¹ * (a * f s) + 10 * ((fac x s)⁻¹ - 1)
      else a * f s) (f' * a + (Pi.single 5 (-(10 * x)) : Fin 14 → ℝ) k) 0 := by
  by_cases hk : k = 5
  · obtain ⟨h1, h2⟩ := h5 hk
    subst hk
    simp only [ite_true, h1, h2, mul_one, Pi.single_eq_same]
    refine ((inv_smul_deriv x a).add
      (((fac_inv_deriv x).sub_const 1).const_mul 10)).congr_deriv ?_
    ring
  · simpa only [ite_eq_right hk, Pi.single_eq_of_ne hk, add_zero] using mulr_deriv a (h hk)

private lemma elim_one {α β : Type*} :
    (Sum.elim (fun _ => 1) fun _ => 1 : α ⊕ β → ℝ) = fun _ => 1 := by
  funext o; cases o <;> rfl

end Tools

/-- The fields of `Params.HasVelocity` that do not change along the curve; `z` says that the entry
of the velocity, a sum of zeros, is `0`. -/
local macro "const_fields " z:term : tactic => `(tactic| all_goals first
  | (intros; exact const_vel (fun _ => rfl) $z)
  | (constructor <;> intros <;> exact const_vel (fun _ => rfl) $z))

variable {P pl hid V NB F cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs] [Fintype cg]

omit [DecidableEq P] in
/-- **Step 5, (S5), line 7, layer 3.** The summand is the velocity of a curve of parameters
through `θ` that keep the function. -/
theorem velocity_L7a (θ : Params P pl hid V NB F cs cg)
    (g7a : Head P → ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L7a θ g7a) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  have hf : ∀ o : OutPre P, HasDerivAt
      (fun s => (Sum.elim (fun p => if p.1 = 2 then fac (g7a p.2) s else 1) fun _ => 1 :
        OutPre P → ℝ) o)
      ((Sum.elim (fun p => if p.1 = 2 then g7a p.2 else 0) fun _ => 0 : OutPre P → ℝ) o) 0 := by
    rintro (p | k)
    · exact ite_deriv (p.1 = 2) (fac_deriv (g7a p.2))
    · exact hasDerivAt_const _ _
  refine ⟨fun s => Params.scalePre
      { θ with a3 := AttnParams.scaleWO (fun i => fac (g7a i) s) θ.a3 }
      (Sum.elim (fun p => if p.1 = 2 then fac (g7a p.2) s else 1) fun _ => 1), ?_, ?_, ?_⟩
  · simp only [Params.scalePre, AttnParams.scaleWO, fac_zero, inv_one, one_smul, mul_one,
      ite_self, elim_one]
  · constructor
    case Bpre_vel => exact fun f o => (mulr_deriv (θ.Bpre f o) (hf o)).congr_deriv (add_zero _).symm
    case bpre_vel => exact fun o => (mulr_deriv (θ.bpre o) (hf o)).congr_deriv (add_zero _).symm
    case a3_vel =>
      constructor
      case WO =>
        exact fun i a b => (inv_smul_deriv (g7a i) (θ.a3.WO i a b)).congr_deriv (zero_add _).symm
      const_fields sum2
    const_fields sum2
  · exact (Filter.eventually_all.2 fun i => fac_ne (g7a i)).mono fun s hs n c z =>
      forward_S5_line7_layer3 c θ z hs

omit [DecidableEq P] in
/-- **Step 5, (S5), line 7, layer 10.** The summand is the velocity of a curve of parameters
through `θ` that keep the function. -/
theorem velocity_L7b (θ : Params P pl hid V NB F cs cg)
    (g7b : Head P → ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L7b θ g7b) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  have hf : ∀ o : OutPost P, HasDerivAt
      (fun s => (Sum.elim (fun i => fac (g7b i) s) fun _ => 1 : OutPost P → ℝ) o)
      ((Sum.elim g7b fun _ => 0 : OutPost P → ℝ) o) 0 := by
    rintro (i | k)
    · exact fac_deriv (g7b i)
    · exact hasDerivAt_const _ _
  refine ⟨fun s => Params.scalePost
      { θ with a10 := AttnParams.scaleWO (fun i => fac (g7b i) s) θ.a10 }
      (Sum.elim (fun i => fac (g7b i) s) fun _ => 1), ?_, ?_, ?_⟩
  · simp only [Params.scalePost, AttnParams.scaleWO, fac_zero, inv_one, one_smul, mul_one, elim_one]
  · constructor
    case Bpost_vel =>
      exact fun f o => (mulr_deriv (θ.Bpost f o) (hf o)).congr_deriv (add_zero _).symm
    case bpost_vel => exact fun o => (mulr_deriv (θ.bpost o) (hf o)).congr_deriv (add_zero _).symm
    case a10_vel =>
      constructor
      case WO =>
        exact fun i a b => (inv_smul_deriv (g7b i) (θ.a10.WO i a b)).congr_deriv (zero_add _).symm
      const_fields sum2
    const_fields sum2
  · exact (Filter.eventually_all.2 fun i => fac_ne (g7b i)).mono fun s hs n c z =>
      forward_S5_line7_layer10 c θ z hs

omit [DecidableEq P] in
/-- **Step 5, (S5), line 8.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L8 (θ : Params P pl hid V NB F cs cg)
    (g8 : ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L8 θ g8) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => { θ with
      γ := fac g8 s * θ.γ
      Bpre := (fac g8 s)⁻¹ • θ.Bpre
      bpre := (fac g8 s)⁻¹ • θ.bpre
      Bpost := (fac g8 s)⁻¹ • θ.Bpost
      bpost := (fac g8 s)⁻¹ • θ.bpost }, ?_, ?_, ?_⟩
  · simp only [fac_zero, inv_one, one_mul, one_smul]
  · constructor
    case γ_vel => exact (fac_deriv g8).mul_const θ.γ
    case Bpre_vel => exact fun f o => inv_smul_deriv g8 (θ.Bpre f o)
    case bpre_vel => exact fun o => inv_smul_deriv g8 (θ.bpre o)
    case Bpost_vel => exact fun f o => inv_smul_deriv g8 (θ.Bpost f o)
    case bpost_vel => exact fun o => inv_smul_deriv g8 (θ.bpost o)
    const_fields rfl
  · exact (fac_ne g8).mono fun s hs n c z => forward_S5_line8 c θ z hs

/-- **Step 5, (S5), line 10.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L10 (θ : Params P pl hid V NB F cs cg)
    (g10 : ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L10 θ g10) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => Params.scalePost
      { θ with
        rm := Function.update θ.rm 7 (fac g10 s * θ.rm 7)
        ra := Function.update θ.ra 7 ((fac g10 s)⁻¹ * θ.ra 7) }
      fun o => if o = OutPost.ξ7 then (fac g10 s)⁻¹ else 1, ?_, ?_, ?_⟩
  · simp only [Params.scalePost, fac_zero, inv_one, one_mul, mul_one, ite_self,
      Function.update_eq_self]
  · constructor
    case rm_vel =>
      exact fun j => (update_deriv θ.rm 7 j (fac_deriv g10)).congr_deriv (add_zero _).symm
    case ra_vel => exact fun j => (update_inv_deriv θ.ra 7 j g10).congr_deriv (add_zero _).symm
    case Bpost_vel => exact fun f o =>
      (single_deriv (θ.Bpost f o) OutPost.ξ7 o (fac_inv_deriv g10)).congr_deriv (zero_add _).symm
    case bpost_vel => exact fun o =>
      (single_deriv (θ.bpost o) OutPost.ξ7 o (fac_inv_deriv g10)).congr_deriv (zero_add _).symm
    const_fields sum2
  · exact (fac_ne g10).mono fun s hs n c z => forward_S5_line10 c θ z hs

omit [DecidableEq P] in
/-- **Step 5, (S5), line 11.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L11 (θ : Params P pl hid V NB F cs cg)
    (g11 : ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L11 θ g11) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  have hs' : ∀ k : Fin 14, k ≠ 5 →
      HasDerivAt (fun s => if k = 8 then fac g11 s else if k = 3 ∨ k = 4 then (fac g11 s)⁻¹ else 1)
        (if k = 8 then g11 else if k = 3 ∨ k = 4 ∨ k = 5 then -g11 else 0) 0 := by
    intro k hk
    by_cases h8 : k = 8
    · simpa only [ite_eq_left h8] using fac_deriv g11
    · simpa only [ite_eq_right h8, hk, or_false] using
        ite_deriv (k = 3 ∨ k = 4) (fac_inv_deriv g11)
  have h5 : ∀ k : Fin 14, k = 5 →
      (∀ s, (if k = 8 then fac g11 s else if k = 3 ∨ k = 4 then (fac g11 s)⁻¹ else 1) = 1) ∧
        (if k = 8 then g11 else if k = 3 ∨ k = 4 ∨ k = 5 then -g11 else 0) = -g11 := by
    rintro k rfl
    exact ⟨fun s => rfl, rfl⟩
  refine ⟨fun s => Params.scaleMu5
      (Params.scaleMu θ
        fun k => if k = 8 then fac g11 s else if k = 3 ∨ k = 4 then (fac g11 s)⁻¹ else 1)
      (fac g11 s)⁻¹, ?_, ?_, ?_⟩
  · simp only [Params.scaleMu5, Params.scaleMu, fac_zero, inv_one, one_mul, mul_one, sub_self,
      mul_zero, add_zero, ite_self]
  · constructor
    case Bmu_vel =>
      exact fun f k => (mu5_deriv_B g11 (θ.Bmu f k) k (hs' k) (h5 k)).congr_deriv (add_zero _).symm
    case bmu_vel => exact fun k => mu5_deriv_b g11 (θ.bmu k) k (hs' k) (h5 k)
    const_fields sum2
  · exact (fac_ne g11).mono fun s hs n c z => forward_S5_line11 c θ z hs

/-- **Step 5, (S5), line 12.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L12 (θ : Params P pl hid V NB F cs cg)
    (g12 : ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L12 θ g12) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => Params.scaleMu
      (Params.scalePost
        (Params.scalePre { θ with B := fun r => (fac g12 s)⁻¹ • θ.B r }
          fun o => if o = OutPre.η0 ∨ o = OutPre.η1 then fac g12 s else 1)
        fun o => if o = OutPost.η4 ∨ o = OutPost.η5 ∨ o = OutPost.η9 then fac g12 s else 1)
      fun k => if k = 11 then fac g12 s else 1, ?_, ?_, ?_⟩
  · simp only [Params.scaleMu, Params.scalePost, Params.scalePre, fac_zero, inv_one, one_smul,
      mul_one, ite_self]
  · have e1 : ∀ a : ℝ, a = a + 0 + 0 + 0 := fun a => by ring
    have e2 : ∀ a : ℝ, a = 0 + a + 0 + 0 := fun a => by ring
    have e3 : ∀ a : ℝ, a = 0 + 0 + a + 0 := fun a => by ring
    have e4 : ∀ a : ℝ, a = 0 + 0 + 0 + a := fun a => by ring
    constructor
    case B_vel => exact fun r ch => (inv_smul_deriv g12 (θ.B r ch)).congr_deriv (e1 _)
    case Bpre_vel => exact fun f o =>
      (col_deriv (θ.Bpre f o) (o = OutPre.η0 ∨ o = OutPre.η1) (fac_deriv g12)).congr_deriv (e2 _)
    case bpre_vel => exact fun o =>
      (col_deriv (θ.bpre o) (o = OutPre.η0 ∨ o = OutPre.η1) (fac_deriv g12)).congr_deriv (e2 _)
    case Bpost_vel => exact fun f o =>
      (col_deriv (θ.Bpost f o) (o = OutPost.η4 ∨ o = OutPost.η5 ∨ o = OutPost.η9)
        (fac_deriv g12)).congr_deriv (e3 _)
    case bpost_vel => exact fun o =>
      (col_deriv (θ.bpost o) (o = OutPost.η4 ∨ o = OutPost.η5 ∨ o = OutPost.η9)
        (fac_deriv g12)).congr_deriv (e3 _)
    case Bmu_vel =>
      exact fun f k => (single_deriv (θ.Bmu f k) 11 k (fac_deriv g12)).congr_deriv (e4 _)
    case bmu_vel => exact fun k => (single_deriv (θ.bmu k) 11 k (fac_deriv g12)).congr_deriv (e4 _)
    const_fields sum4
  · exact (fac_ne g12).mono fun s hs n c z => forward_S5_line12 c θ z hs

omit [DecidableEq P] in
/-- **Step 5, (S5), line 13.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L13 (θ : Params P pl hid V NB F cs cg)
    (g13 : ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L13 θ g13) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => Params.scaleNu
      (Params.scaleMu { θ with Ev10 := fun v => (fac g13 s)⁻¹ • θ.Ev10 v }
        fun k => if k = 6 ∨ k = 7 then fac g13 s else 1)
      fun k => if k = 6 then fac g13 s else 1, ?_, ?_, ?_⟩
  · simp only [Params.scaleNu, Params.scaleMu, fac_zero, inv_one, one_smul, mul_one, ite_self]
  · have e1 : ∀ a : ℝ, a = a + 0 + 0 := fun a => by ring
    have e2 : ∀ a : ℝ, a = 0 + a + 0 := fun a => by ring
    have e3 : ∀ a : ℝ, a = 0 + 0 + a := fun a => by ring
    constructor
    case Ev10_vel => exact fun v ch => (inv_smul_deriv g13 (θ.Ev10 v ch)).congr_deriv (e1 _)
    case Bmu_vel =>
      exact fun f k => (col_deriv (θ.Bmu f k) (k = 6 ∨ k = 7) (fac_deriv g13)).congr_deriv (e2 _)
    case bmu_vel =>
      exact fun k => (col_deriv (θ.bmu k) (k = 6 ∨ k = 7) (fac_deriv g13)).congr_deriv (e2 _)
    case Bnu_vel =>
      exact fun f k => (single_deriv (θ.Bnu f k) 6 k (fac_deriv g13)).congr_deriv (e3 _)
    case bnu_vel => exact fun k => (single_deriv (θ.bnu k) 6 k (fac_deriv g13)).congr_deriv (e3 _)
    case Δ_vel =>
      exact fun f k g => (single_deriv (θ.Δ f k g) 6 k (fac_deriv g13)).congr_deriv (e3 _)
    const_fields sum3
  · exact (fac_ne g13).mono fun s hs n c z => forward_S5_line13 c θ z hs

/-- **Step 5, (S5), line 14.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L14 (θ : Params P pl hid V NB F cs cg)
    (g14 : ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L14 θ g14) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => Params.scaleNu
      (Params.scalePost
        { θ with
          rm := Function.update θ.rm 3 (fac g14 s * θ.rm 3)
          pm := Function.update θ.pm 3 (fac g14 s * θ.pm 3)
          Apost := (fac g14 s)⁻¹ • θ.Apost
          ra := Function.update θ.ra 4 ((fac g14 s)⁻¹ * θ.ra 4) }
        fun o => if o = OutPost.κ then (fac g14 s)⁻¹ else 1)
      fun k => if k = 4 then (fac g14 s)⁻¹ else 1, ?_, ?_, ?_⟩
  · simp only [Params.scaleNu, Params.scalePost, fac_zero, inv_one, one_mul, one_smul, mul_one,
      ite_self, Function.update_eq_self]
  · have e1 : ∀ a : ℝ, a = a + 0 + 0 := fun a => by ring
    have e2 : ∀ a : ℝ, a = 0 + a + 0 := fun a => by ring
    have e3 : ∀ a : ℝ, a = 0 + 0 + a := fun a => by ring
    constructor
    case rm_vel => exact fun j => (update_deriv θ.rm 3 j (fac_deriv g14)).congr_deriv (e1 _)
    case pm_vel => exact fun j => (update_deriv θ.pm 3 j (fac_deriv g14)).congr_deriv (e1 _)
    case Apost_vel => exact fun ch f => (inv_smul_deriv g14 (θ.Apost ch f)).congr_deriv (e1 _)
    case ra_vel => exact fun j => (update_inv_deriv θ.ra 4 j g14).congr_deriv (e1 _)
    case Bpost_vel => exact fun f o =>
      (single_deriv (θ.Bpost f o) OutPost.κ o (fac_inv_deriv g14)).congr_deriv (e2 _)
    case bpost_vel =>
      exact fun o => (single_deriv (θ.bpost o) OutPost.κ o (fac_inv_deriv g14)).congr_deriv (e2 _)
    case Bnu_vel =>
      exact fun f k => (single_deriv (θ.Bnu f k) 4 k (fac_inv_deriv g14)).congr_deriv (e3 _)
    case bnu_vel =>
      exact fun k => (single_deriv (θ.bnu k) 4 k (fac_inv_deriv g14)).congr_deriv (e3 _)
    case Δ_vel =>
      exact fun f k g => (single_deriv (θ.Δ f k g) 4 k (fac_inv_deriv g14)).congr_deriv (e3 _)
    const_fields sum3
  · exact (fac_ne g14).mono fun s hs n c z => forward_S5_line14 c θ z hs

omit [DecidableEq P] in
/-- **Step 5, (S5), line 15.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L15 (θ : Params P pl hid V NB F cs cg)
    (g15 : ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L15 θ g15) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => { θ with
      rm := Function.update θ.rm 6 (fac g15 s * θ.rm 6)
      pm := Function.update θ.pm 6 (fac g15 s * θ.pm 6)
      ra := Function.update θ.ra 7 ((fac g15 s)⁻¹ * θ.ra 7) }, ?_, ?_, ?_⟩
  · simp only [fac_zero, inv_one, one_mul, Function.update_eq_self]
  · constructor
    case rm_vel => exact fun j => update_deriv θ.rm 6 j (fac_deriv _)
    case pm_vel => exact fun j => update_deriv θ.pm 6 j (fac_deriv _)
    case ra_vel => exact fun j => update_inv_deriv θ.ra 7 j _
    const_fields rfl
  · exact (fac_ne g15).mono fun s hs n c z => forward_S5_line15 c θ z hs

omit [DecidableEq P] in
/-- **Step 5, (S5), line 16.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L16 (θ : Params P pl hid V NB F cs cg)
    (g16 : ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L16 θ g16) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => { θ with
      rm := Function.update θ.rm 8 (fac g16 s * θ.rm 8)
      pm := Function.update θ.pm 8 (fac g16 s * θ.pm 8)
      ra := Function.update θ.ra 9 ((fac g16 s)⁻¹ * θ.ra 9) }, ?_, ?_, ?_⟩
  · simp only [fac_zero, inv_one, one_mul, Function.update_eq_self]
  · constructor
    case rm_vel => exact fun j => update_deriv θ.rm 8 j (fac_deriv _)
    case pm_vel => exact fun j => update_deriv θ.pm 8 j (fac_deriv _)
    case ra_vel => exact fun j => update_inv_deriv θ.ra 9 j _
    const_fields rfl
  · exact (fac_ne g16).mono fun s hs n c z => forward_S5_line16 c θ z hs

omit [DecidableEq P] in
/-- **Step 5, (S5), line 17.** The summand is the velocity of a curve of parameters through `θ`
that keep the function. -/
theorem velocity_L17 (θ : Params P pl hid V NB F cs cg)
    (g17 : ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.L17 θ g17) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  have hs' : ∀ k : Fin 14, k ≠ 5 →
      HasDerivAt (fun s => if k = 2 then (fac g17 s)⁻¹ else 1)
        (if k = 2 ∨ k = 5 then -g17 else 0) 0 := by
    intro k hk
    simpa only [hk, or_false] using ite_deriv (k = 2) (fac_inv_deriv g17)
  have h5 : ∀ k : Fin 14, k = 5 → (∀ s, (if k = 2 then (fac g17 s)⁻¹ else 1) = 1) ∧
        (if k = 2 ∨ k = 5 then -g17 else 0) = -g17 := by
    rintro k rfl
    exact ⟨fun s => rfl, rfl⟩
  refine ⟨fun s => Params.scaleNu
      (Params.scaleMu5
        (Params.scaleMu
          { θ with
            rm := Function.update θ.rm 9 (fac g17 s * θ.rm 9)
            pm := Function.update θ.pm 9 (fac g17 s * θ.pm 9)
            Amu := (fac g17 s)⁻¹ • θ.Amu }
          fun k => if k = 2 then (fac g17 s)⁻¹ else 1)
        (fac g17 s)⁻¹)
      fun k => if k = 2 then (fac g17 s)⁻¹ else 1, ?_, ?_, ?_⟩
  · simp only [Params.scaleNu, Params.scaleMu5, Params.scaleMu, fac_zero, inv_one, one_mul,
      one_smul, mul_one, sub_self, mul_zero, add_zero, ite_self, Function.update_eq_self]
  · have e1 : ∀ a : ℝ, a = a + 0 + 0 := fun a => by ring
    have e2 : ∀ a : ℝ, a = 0 + a + 0 := fun a => by ring
    have e3 : ∀ a : ℝ, a = 0 + 0 + a := fun a => by ring
    have e4 : ∀ a b : ℝ, a + b = b + a + 0 := fun a b => by ring
    constructor
    case rm_vel => exact fun j => (update_deriv θ.rm 9 j (fac_deriv g17)).congr_deriv (e1 _)
    case pm_vel => exact fun j => (update_deriv θ.pm 9 j (fac_deriv g17)).congr_deriv (e1 _)
    case Amu_vel => exact fun ch f => (inv_smul_deriv g17 (θ.Amu ch f)).congr_deriv (e1 _)
    case Bmu_vel =>
      exact fun f k => (mu5_deriv_B g17 (θ.Bmu f k) k (hs' k) (h5 k)).congr_deriv (e2 _)
    case bmu_vel => exact fun k => (mu5_deriv_b g17 (θ.bmu k) k (hs' k) (h5 k)).congr_deriv (e4 _ _)
    case Bnu_vel =>
      exact fun f k => (single_deriv (θ.Bnu f k) 2 k (fac_inv_deriv g17)).congr_deriv (e3 _)
    case bnu_vel =>
      exact fun k => (single_deriv (θ.bnu k) 2 k (fac_inv_deriv g17)).congr_deriv (e3 _)
    case Δ_vel =>
      exact fun f k g => (single_deriv (θ.Δ f k g) 2 k (fac_inv_deriv g17)).congr_deriv (e3 _)
    const_fields sum3
  · exact (fac_ne g17).mono fun s hs n c z => forward_S5_line17 c θ z hs

end NanoRecord
