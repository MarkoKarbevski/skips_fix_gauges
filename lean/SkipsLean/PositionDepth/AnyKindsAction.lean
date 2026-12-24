import SkipsLean.PositionDepth.AnyKinds
import SkipsLean.PositionDepth.MixedOrbit
import SkipsLean.Dimension.RescalingMlp
import SkipsLean.Symmetry.ChangeOfBasis

/-!
# The symmetries of a network that mixes every kind of block preserve its function

Paper (dimension paper), Proposition 3.2 (the changes of basis preserve the function) and Section
4: "the symmetries inside the blocks, which change the read and the write of one block and leave
the map of that block unchanged"; Appendix B lists them. For the networks of
`PositionDepth/AnyKinds.lean`, with blocks of any kinds in any order:
`AnyBlockSpec.Inside.f_mul_write` for one block, `eval_act` for the network.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d]

/-! ### Helpers: one block -/

omit [Fintype T] in
/-- Helper: a column of the read that is multiplied by `c` gives the same multiple of the column of
`n R`. -/
private theorem mul_col_aka {m : Type*} (n : Matrix T d ℝ) {R R' : Matrix d m ℝ} {j : m} {c : ℝ}
    (h : ∀ a, R' a j = c * R a j) (t : T) : (n * R') t j = c * (n * R) t j := by
  simp only [Matrix.mul_apply, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

omit [Fintype T] in
/-- Helper: a block of hidden units with an activation homogeneous of degree `k` does not change
when the read columns are multiplied by `c_i > 0` and the write rows are divided by `c_i^k`. -/
private theorem mlp_aka {hid : Type} [Fintype hid] {σ : ℝ → ℝ} {k : ℕ}
    (hσ : ∀ lam z : ℝ, 0 < lam → σ (lam * z) = lam ^ k * σ z) (n : Matrix T d ℝ)
    {R R' : Matrix d hid ℝ} {W W' : Matrix hid d ℝ} {c : hid → ℝ} (hc : ∀ i, 0 < c i)
    (h1 : ∀ a i, R' a i = c i * R a i) (h2 : ∀ i a, W' i a = W i a / c i ^ k) :
    (Matrix.of fun t (i : hid) => σ ((n * R') t i)) * W'
      = (Matrix.of fun t (i : hid) => σ ((n * R) t i)) * W := by
  ext t a
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- `σ(c z) (a / c^k) = c^k σ(z) (a / c^k)`
  simp only [Matrix.of_apply]
  rw [mul_col_aka n (fun a => h1 a i) t, hσ _ _ (hc i), h2]
  have := (hc i).ne'
  field_simp

omit [Fintype T] in
/-- Helper: a gated block does not change when the gate columns are multiplied by numbers `p_i`
with `σ(p_i z) = p_i σ(z)`, the value columns are divided by `c_i ≠ 0`, and the write rows are
multiplied by `c_i / p_i`. -/
private theorem gated_aka {hid : Type} [Fintype hid] {σ : ℝ → ℝ} (n : Matrix T d ℝ)
    {R R' : Matrix d (hid ⊕ hid) ℝ} {W W' : Matrix hid d ℝ} {c p : hid → ℝ}
    (hσ : ∀ i z, σ (p i * z) = p i * σ z) (hc : ∀ i, c i ≠ 0) (hp : ∀ i, p i ≠ 0)
    (h1 : ∀ a i, R' a (Sum.inl i) = p i * R a (Sum.inl i))
    (h2 : ∀ a i, R' a (Sum.inr i) = R a (Sum.inr i) / c i)
    (h3 : ∀ i a, W' i a = c i * W i a / p i) :
    (Matrix.of fun t (i : hid) => σ ((n * R') t (Sum.inl i)) * (n * R') t (Sum.inr i)) * W'
      = (Matrix.of fun t (i : hid) => σ ((n * R) t (Sum.inl i)) * (n * R) t (Sum.inr i)) * W := by
  ext t a
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e2 : ∀ a, R' a (Sum.inr i) = (c i)⁻¹ * R a (Sum.inr i) := fun a => by
    rw [h2, div_eq_inv_mul]
  simp only [Matrix.of_apply]
  rw [mul_col_aka n (fun a => h1 a i) t, mul_col_aka n e2 t, hσ, h3]
  have := hc i
  have := hp i
  field_simp

/-- Helper: the case of an analytic block. -/
private theorem analytic_aka {s : PosBlockSpec T} (hc : s.Commutes) (g : s.Inside)
    (hg : AnyBlockSpec.Inside.Allowed (s := AnyBlockSpec.analytic s) g)
    (n : Matrix T d ℝ) (R : Matrix d s.r ℝ) (W : Matrix s.w d ℝ) :
    s.f (n * g.read R) * g.write W = s.f (n * R) * W := by
  cases s with
  | attention sees H dh K b Rm =>
    obtain ⟨Γ, Γ'⟩ := g
    -- all these maps are closer to the identity than a large number `ρ`
    have h1 : 0 ≤ ∑ i, ‖(Γ i : Matrix dh dh ℝ) - 1‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h2 : 0 ≤ ∑ i, ‖(Γ' i : Matrix dh dh ℝ) - 1‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have b1 : ∀ i, ‖(Γ i : Matrix dh dh ℝ) - 1‖ ≤ ∑ i, ‖(Γ i : Matrix dh dh ℝ) - 1‖ := fun i =>
      Finset.single_le_sum (f := fun i => ‖(Γ i : Matrix dh dh ℝ) - 1‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have b2 : ∀ i, ‖(Γ' i : Matrix dh dh ℝ) - 1‖ ≤ ∑ i, ‖(Γ' i : Matrix dh dh ℝ) - 1‖ := fun i =>
      Finset.single_le_sum (f := fun i => ‖(Γ' i : Matrix dh dh ℝ) - 1‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    refine PosBlockSpec.InsideNear.f_mul_write
      (s := PosBlockSpec.attention sees H dh K b Rm) hc
      (ρ := ∑ i, ‖(Γ i : Matrix dh dh ℝ) - 1‖ + ∑ i, ‖(Γ' i : Matrix dh dh ℝ) - 1‖ + 1) ?_ n
    exact ⟨Γ, Γ', hg, fun i => by linarith [b1 i], fun i => by linarith [b2 i],
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | tanh hid => rfl
  | gelu hid => rfl
  | swiglu hid =>
    let c : hid → ℝˣ := g
    exact gated_aka (σ := silu) n (c := fun i => (c i : ℝ)) (p := fun _ => 1)
      (fun _ z => by rw [one_mul, one_mul]) (fun i => (c i).ne_zero) (fun _ => one_ne_zero)
      (fun _ _ => (one_mul _).symm) (fun _ _ => rfl) (fun _ _ => (div_one _).symm)
  | geglu hid =>
    let c : hid → ℝˣ := g
    exact gated_aka (σ := Skips.gelu) n (c := fun i => (c i : ℝ)) (p := fun _ => 1)
      (fun _ z => by rw [one_mul, one_mul]) (fun i => (c i).ne_zero) (fun _ => one_ne_zero)
      (fun _ _ => (one_mul _).symm) (fun _ _ => rfl) (fun _ _ => (div_one _).symm)

/-- **A symmetry inside a block does not change the block:** `f(n (g · R)) (g · W) = f(n R) W`; for
an attention block with a position kernel, a `g` with `Allowed`. -/
theorem AnyBlockSpec.Inside.f_mul_write {s : AnyBlockSpec T} (hc : s.Commutes) (g : s.Inside)
    (hg : g.Allowed) (n : Matrix T d ℝ) (R : Matrix d s.r ℝ) (W : Matrix s.w d ℝ) :
    s.f (n * g.read R) * g.write W = s.f (n * R) * W := by
  cases s with
  | analytic s => exact analytic_aka hc g hg n R W
  | relu hid =>
    let c : hid → {c : ℝ // 0 < c} := g
    exact mlp_aka relu_homogeneous n (c := fun i => (c i : ℝ)) (fun i => (c i).2)
      (fun _ _ => rfl) (fun i a => by rw [pow_one]; rfl)
  | reluSq hid =>
    let c : hid → {c : ℝ // 0 < c} := g
    exact mlp_aka reluSq_homogeneous n (c := fun i => (c i : ℝ)) (fun i => (c i).2)
      (fun _ _ => rfl) (fun _ _ => rfl)
  | reglu hid =>
    let c : (hid → ℝˣ) × (hid → {c : ℝ // 0 < c}) := g
    exact gated_aka (σ := Skips.relu) n (c := fun i => (c.1 i : ℝ)) (p := fun i => (c.2 i : ℝ))
      (fun i z => by rw [relu_homogeneous _ _ (c.2 i).2, pow_one]) (fun i => (c.1 i).ne_zero)
      (fun i => (c.2 i).2.ne') (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

variable [DecidableEq d] {χ : Matrix T d ℝ → Matrix T d ℝ} {κ : Fin L → AnyBlockSpec T}

omit [Fintype T] [DecidableEq d] in
/-- Helper (the private `eval_eq_of_blocks_ibl` of `Symmetry/InsideBlocks.lean`): two parameters
with the same `E`, the same `D` and the same output of every block on every hidden state compute the
same function (induction along the hidden states). -/
private theorem eval_eq_of_blocks_aka [Fintype dIn] {A : Arch T d L} (θ₁ θ₂ : Params A dIn dOut)
    (hE : θ₂.E = θ₁.E) (hD : θ₂.D = θ₁.D)
    (hb : ∀ ℓ (h : Matrix T d ℝ),
      A.f ℓ (h * θ₂.read ℓ) * θ₂.write ℓ = A.f ℓ (h * θ₁.read ℓ) * θ₁.write ℓ)
    (S : Fin L → Matrix d d ℝ) (x : Matrix T dIn ℝ) :
    eval A S θ₂ x = eval A S θ₁ x := by
  -- the hidden states agree, by induction along the network
  have hh : ∀ ℓ : Fin (L + 1), hidden A S θ₂ x ℓ = hidden A S θ₁ x ℓ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rw [hidden_zero, hidden_zero, hE]
    | succ ℓ ih => rw [hidden_succ, hidden_succ, ih, hb]
  -- hence the outputs agree
  rw [eval, eval, hh, hD]

/-- **Changes of basis and symmetries inside the blocks do not change the function,** when the map
`χ` before the reads carries the change of basis `G_ℓ` to `K_ℓ`: `K = G` for `χ = id`; `K = G`
orthogonal for RMSNorm (`rmsNorm_mul_orthogonal`); `G_ℓ = c_ℓ K_ℓ` with `c_ℓ > 0` and `K_ℓ`
orthogonal for `ε = 0` (`rmsNorm_zero_mul_smul_orthogonal`). For the network without skips. -/
theorem eval_act [Fintype dIn] (hc : ∀ ℓ, (κ ℓ).Commutes)
    (θ : Params (Arch.ofAnyBlocks χ κ) dIn dOut) (G K : Fin (L + 1) → GL d ℝ)
    (hχ : ∀ ℓ (h : Matrix T d ℝ), χ (h * (G ℓ : Matrix d d ℝ)) = χ h * (K ℓ : Matrix d d ℝ))
    (g : ∀ ℓ, (κ ℓ).Inside) (hg : ∀ ℓ, (g ℓ).Allowed) (x : Matrix T dIn ℝ) :
    eval (Arch.ofAnyBlocks χ κ) 0 (θ.act G K g) x = eval (Arch.ofAnyBlocks χ κ) 0 θ x := by
  -- first the symmetries inside the blocks, then the changes of basis
  let θ' : Params (Arch.ofAnyBlocks χ κ) dIn dOut :=
    ⟨θ.E, fun ℓ => (g ℓ).read (θ.read ℓ), fun ℓ => (g ℓ).write (θ.write ℓ), θ.D⟩
  have hskip : cobSkip (0 : Fin L → Matrix d d ℝ) G = 0 := by
    funext ℓ
    simp only [cobSkip, Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul]
  have h1 := eval_cob (A := Arch.ofAnyBlocks χ κ) 0 θ' G K x hχ
  rw [hskip] at h1
  -- every block of `θ'` is the same map as the one of `θ`
  exact h1.trans (eval_eq_of_blocks_aka θ θ' rfl rfl
    (fun ℓ h => (g ℓ).f_mul_write (hc ℓ) (hg ℓ) h (θ.read ℓ) (θ.write ℓ)) 0 x)

end Skips
