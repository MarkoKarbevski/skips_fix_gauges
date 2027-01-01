import GraphNets.General.Affine
import GraphNets.General.Heads
import GraphNets.General.Scale
import GraphNets.General.Skew
import GraphNets.General.Volume

/-!
# Theorem 2 for GDES

Paper, Appendix C: "The features `x_i ∈ ℝ^F` of a firm become `(x_i ∘ γ + β) W + w` with `d`
numbers. Two layers `s ↦ φ(S s W_l + b_l)` with a weighted sum `S` over the customers give a state
`f_i`, and the same layers with the sum over the suppliers give `g_i`. The features of the place
become `y_i V + v`. The score is the cosine between `f_i` and `g_j` divided by the cosine between
the two places. The output subtracts it from the sum of a given number and one of `4,096` trained
numbers, one for each place in a batch."

* `gdes`: this network.
* `ae_funDim_gdes`: for almost all weights at least `2 F + d² + d + 2 + d (d - 1) / 2` parameters
  are redundant.
* `gdes_numbers`: `400,642` of `4,207,616` for the sizes of the public code.
-/

-- the spaces of the parameters are products of many parts
set_option synthInstance.maxSize 2000

namespace GraphNets

open Matrix MeasureTheory

variable {φ ψ d τ : Type} [Fintype φ] [Fintype ψ] [Fintype d] [Fintype τ]

/-- **An input of GDES:** `n` firms with their features `x` and those of their places `y`, the
weighted sums over customers and over suppliers, a pair of firms, its place in the batch, and the
given number. -/
structure FirmGraph (φ ψ τ : Type) where
  n : ℕ
  x : Fin n → φ → ℝ
  y : Fin n → ψ → ℝ
  customers : Matrix (Fin n) (Fin n) ℝ
  suppliers : Matrix (Fin n) (Fin n) ℝ
  i : Fin n
  j : Fin n
  place : τ
  known : ℝ

/-- The parameters: the trained numbers `l` of the places in a batch, `(γ, β)`, `(W, w)`, the two
layers `(W₁, b₁)` and `(W₂, b₂)`, and `(V, v)`. -/
abbrev GdesParams (φ ψ d τ : Type) : Type :=
  (τ → ℝ) × ((φ → ℝ) × (φ → ℝ)) × ((φ → d → ℝ) × (d → ℝ)) ×
    (((d → d → ℝ) × (d → ℝ)) × ((d → d → ℝ) × (d → ℝ))) × ((ψ → d → ℝ) × (d → ℝ))

/-- The cosine of the angle between two rows. -/
noncomputable def cosine (a b : d → ℝ) : ℝ :=
  (a ⬝ᵥ b) / (Real.sqrt (a ⬝ᵥ a) * Real.sqrt (b ⬝ᵥ b))

/-- A layer `s ↦ φ(S s W + b)` on the states of all firms. -/
noncomputable def gdesLayer {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (p : (d → d → ℝ) × (d → ℝ))
    (s : Fin n → d → ℝ) : Fin n → d → ℝ :=
  fun i k => leakyRelu (1 / 100) (((S * of s) i ᵥ* of p.1 + p.2) k)

/-- **GDES,** the output for a pair of firms. -/
noncomputable def gdes : GdesParams φ ψ d τ → FirmGraph φ ψ τ → ℝ
  | (l, (γ, β), (W, w), (p₁, p₂), (V, v)), G =>
    let s : Fin G.n → d → ℝ := fun i => (fun a => G.x i a * γ a + β a) ᵥ* of W + w
    let f := gdesLayer G.customers p₂ (gdesLayer G.customers p₁ s)
    let g := gdesLayer G.suppliers p₂ (gdesLayer G.suppliers p₁ s)
    let y : Fin G.n → d → ℝ := fun i => G.y i ᵥ* of V + v
    G.known + l G.place - cosine (f G.i) (g G.j) / cosine (y G.i) (y G.j)

/-! ### The moves -/

section Moves

variable [DecidableEq φ] [DecidableEq d]

/-- The product of two curves of changes of basis. -/
private theorem BasisCurve.mul {G G' H H' : ℝ → Matrix d d ℝ} {K L : Matrix d d ℝ}
    (hG : BasisCurve G G' K) (hH : BasisCurve H H' L) :
    BasisCurve (fun t => G t * H t) (fun t => H' t * G' t) (K + L) where
  zero := by rw [hG.zero, hH.zero, Matrix.one_mul]
  zero' := by rw [hG.zero', hH.zero', Matrix.one_mul]
  mul_eq_one t := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (H t), hH.mul_eq_one, Matrix.one_mul, hG.mul_eq_one]
  hasDerivAt i j := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (hG.hasDerivAt i k).fun_mul (hH.hasDerivAt k j)
    refine h.congr_deriv ?_
    simp [hG.zero, hH.zero, Finset.sum_add_distrib, Matrix.one_apply]
  hasDerivAt' i j := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (hH.hasDerivAt' i k).fun_mul (hG.hasDerivAt' k j)
    refine h.congr_deriv ?_
    simp [hG.zero', hH.zero', Finset.sum_add_distrib, Matrix.one_apply]

/-- The cosine does not change if both rows get the same positive factor. -/
private theorem cosine_factor {r : ℝ} (hr : 0 < r) (a b : d → ℝ) :
    cosine (a ᵥ* diagonal fun _ => r) (b ᵥ* diagonal fun _ => r) = cosine a b := by
  have h : ∀ a b : d → ℝ, (a ᵥ* diagonal fun _ => r) ⬝ᵥ (b ᵥ* diagonal fun _ => r)
      = r ^ 2 * (a ⬝ᵥ b) := fun a b => by
    simp only [dotProduct, vecMul_diagonal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : r ^ 2 ≠ 0 := by positivity
  simp only [cosine, h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [← mul_div_mul_left (a ⬝ᵥ b) _ h1]
  congr 1
  ring

omit [DecidableEq d] in
/-- The cosine does not change if both rows are rotated. -/
private theorem cosine_rotation {G : Matrix d d ℝ}
    (hG : ∀ s : d → ℝ, ∑ i, (s ᵥ* G) i ^ 2 = ∑ i, s i ^ 2) (a b : d → ℝ) :
    cosine (a ᵥ* G) (b ᵥ* G) = cosine a b := by
  have h1 : ∀ s : d → ℝ, s ⬝ᵥ s = ∑ i, s i ^ 2 := fun s => by simp [dotProduct, pow_two]
  have h2 : ∀ a b : d → ℝ, a ⬝ᵥ b = ((a + b) ⬝ᵥ (a + b) - a ⬝ᵥ a - b ⬝ᵥ b) / 2 := fun a b => by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm b a]
    ring
  have h : ∀ a b : d → ℝ, (a ᵥ* G) ⬝ᵥ (b ᵥ* G) = a ⬝ᵥ b := fun a b => by
    rw [h2, h2 a b, ← add_vecMul]
    simp only [h1, hG]
  simp only [cosine, h]

omit [Fintype τ] [DecidableEq φ] [DecidableEq d] in
/-- The output, with the parameters of every affine map as a pair. -/
private theorem gdes_apply (l : τ → ℝ) (γ β : φ → ℝ) (p₀ : (φ → d → ℝ) × (d → ℝ))
    (p₁ p₂ : (d → d → ℝ) × (d → ℝ)) (p₃ : (ψ → d → ℝ) × (d → ℝ)) (G : FirmGraph φ ψ τ) :
    gdes (l, (γ, β), p₀, (p₁, p₂), p₃) G = G.known + l G.place
      - cosine (gdesLayer G.customers p₂ (gdesLayer G.customers p₁
          fun i => (fun a => G.x i a * γ a + β a) ᵥ* of p₀.1 + p₀.2) G.i)
        (gdesLayer G.suppliers p₂ (gdesLayer G.suppliers p₁
          fun i => (fun a => G.x i a * γ a + β a) ᵥ* of p₀.1 + p₀.2) G.j)
      / cosine (G.y G.i ᵥ* of p₃.1 + p₃.2) (G.y G.j ᵥ* of p₃.1 + p₃.2) := rfl

/-- A change of basis `X` of the states in front of a layer, and positive factors `c` of its units:
the weights take them up. -/
private theorem gdesLayer_move {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (p : (d → d → ℝ) × (d → ℝ))
    {X X' : Matrix d d ℝ} (hX : X * X' = 1) {c : d → ℝ} (hc : ∀ i, 0 < c i) (s : Fin n → d → ℝ) :
    gdesLayer S (affineMove p X' 0 (diagonal c) 0) (fun i => s i ᵥ* X)
      = fun i => gdesLayer S p s i ᵥ* diagonal c := by
  funext i k
  have h : (S * of fun i => s i ᵥ* X) i = (S * of s) i ᵥ* X :=
    congrFun (Matrix.mul_assoc S (of s) X).symm i
  simp only [gdesLayer, h, affineMove_apply_zero p hX, add_zero, vecMul_diagonal]
  rw [mul_comm, leakyRelu_mul (hc k), mul_comm]

/-- **The moves:** the rates of factors of the features and numbers that are added to them, the
rates of factors of the units behind `b₁`, those of `(W₂, b₂)` and of `(V, v)`, a change of basis in
front of `W₁`, and a rotation of the places. -/
private abbrev FirmMoves (φ d : Type) [Fintype d] : Type :=
  ((φ → ℝ) × (φ → ℝ)) × (d → ℝ) × (ℝ × ℝ) × Matrix d d ℝ × Skips.antisymmetric d

/-- The sum of the velocities of the moves. -/
private def firmVelocity (θ : GdesParams φ ψ d τ) : FirmMoves φ d →ₗ[ℝ] GdesParams φ ψ d τ where
  toFun m := (0, (m.1.1 * θ.2.1.1, m.1.1 * θ.2.1.2 + m.1.2),
    affineVel θ.2.2.1 (diagonal m.1.1, m.1.2, m.2.2.2.1, 0),
    (affineVel θ.2.2.2.1.1 (m.2.2.2.1, 0, diagonal m.2.1, 0),
      affineVel θ.2.2.2.1.2 (diagonal m.2.1, 0, diagonal fun _ => m.2.2.1.1, 0)),
    affineVel θ.2.2.2.2 (0, 0, (diagonal fun _ => m.2.2.1.2) + m.2.2.2.2.1, 0))
  map_add' m m' := by
    refine Prod.ext (add_zero _).symm (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_
      (Prod.ext (Prod.ext ?_ ?_) ?_)))
    · exact add_mul _ _ _
    · simp only [Prod.fst_add, Prod.snd_add, add_mul, add_add_add_comm]
    all_goals
      simp only [Prod.fst_add, Prod.snd_add]
      rw [← map_add]
      congr 1
      simp only [Prod.mk_add_mk, add_zero, Submodule.coe_add, add_add_add_comm _ _ (diagonal _),
        diagonal_add, Pi.add_def]
  map_smul' c m := by
    refine Prod.ext (smul_zero c).symm (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_
      (Prod.ext (Prod.ext ?_ ?_) ?_)))
    · exact smul_mul_assoc _ _ _
    · simp
    all_goals
      simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
      rw [← map_smul]
      congr 1
      simp [← diagonal_smul, smul_add, Pi.smul_def]

/-- **The moves keep all outputs,** and so the sums of their velocities are invisible. -/
private theorem firmVelocity_mem (θ : GdesParams φ ψ d τ) (m : FirmMoves φ d) :
    firmVelocity θ m ∈ invisible gdes θ := by
  classical
  obtain ⟨l, ⟨γ, β⟩, p₀, ⟨p₁, p₂⟩, p₃⟩ := θ
  obtain ⟨⟨u, s⟩, p, ⟨c, c'⟩, K, K', hK'⟩ := m
  obtain ⟨G, G', hG⟩ := exists_basisCurve K
  obtain ⟨H, H', h0, h0', h1, h2, h3, hH⟩ := exists_rotation_curve hK'
  have hU := BasisCurve.diagonal u
  have hp := BasisCurve.diagonal p
  have hc := BasisCurve.diagonal fun _ : d => c
  have hV := (BasisCurve.diagonal fun _ : d => c').mul ⟨h0, h0', h1, h2, h3⟩
  have hz := hasDerivAt_const (0 : ℝ) (0 : d → ℝ)
  refine mem_invisible_of_curve (fun t : ℝ => (l,
    (fun a => Real.exp (t * u a) * γ a, fun a => Real.exp (t * u a) * (β a + t * s a)),
    affineMove p₀ (diagonal fun a => Real.exp (t * -u a)) (t • s) (G t) 0,
    (affineMove p₁ (G' t) 0 (diagonal fun i => Real.exp (t * p i)) 0,
      affineMove p₂ (diagonal fun i => Real.exp (t * -p i)) 0
        (diagonal fun _ => Real.exp (t * c)) 0),
    affineMove p₃ 1 0 ((diagonal fun _ => Real.exp (t * c')) * H t) 0)) ?_ ?_
    (Filter.Eventually.of_forall fun t F => ?_)
  · simp [hG.zero, hG.zero', h0, affineMove_one]
  · refine .prodMk (hasDerivAt_const _ _) (.prodMk (.prodMk ?_ ?_) (.prodMk ?_
      (.prodMk (.prodMk ?_ ?_) ?_)))
    · exact hasDerivAt_pi.2 fun a => (hasDerivAt_exp_mul (u a)).mul_const (γ a)
    · refine hasDerivAt_pi.2 fun a => ?_
      have h4 := (hasDerivAt_exp_mul (u a)).fun_mul
        (((hasDerivAt_id (0 : ℝ)).mul_const (s a)).const_add (β a))
      simpa using h4
    · exact hasDerivAt_affineMove p₀ hU hG s hz
    · simpa using hasDerivAt_affineMove p₁ hG hp 0 hz
    · simpa using hasDerivAt_affineMove p₂ hp hc 0 hz
    · simpa using hasDerivAt_affineMove p₃ .one hV 0 hz
  · -- the states after `W`, and the numbers of the places
    have e1 : ∀ i, (fun a => F.x i a * (Real.exp (t * u a) * γ a)
        + Real.exp (t * u a) * (β a + t * s a))
        = ((fun a => F.x i a * γ a + β a) + t • s) ᵥ* diagonal fun a => Real.exp (t * u a) :=
      fun i => funext fun a => by
        simp only [vecMul_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    have e2 : ∀ (Y : Matrix d d ℝ) i, F.y i ᵥ* of (affineMove p₃ 1 0 Y 0).1
        + (affineMove p₃ 1 0 Y 0).2 = (F.y i ᵥ* of p₃.1 + p₃.2) ᵥ* Y := fun Y i => by
      simpa using affineMove_apply_zero p₃ (Matrix.mul_one 1) Y 0 (F.y i)
    simp only [gdes_apply, e1, e2, affineMove_apply p₀ (hU.mul_eq_one t), add_zero,
      gdesLayer_move _ p₁ (hG.mul_eq_one t) (fun i => Real.exp_pos (t * p i)),
      gdesLayer_move _ p₂ (hp.mul_eq_one t) (fun _ => Real.exp_pos (t * c)),
      cosine_factor (Real.exp_pos _), ← vecMul_vecMul, cosine_rotation (hH t)]

omit [Fintype τ] in
/-- The velocities of different moves are different, if some entries of `γ`, `b₂` and `W₂` are not
zero, `W₁` is invertible, and `V` has an invertible block. -/
private theorem firmVelocity_injective [Nonempty d] (θ : GdesParams φ ψ d τ) (k : d) (e : d → ψ)
    (hγ : ∀ a, θ.2.1.1 a ≠ 0) (hb : θ.2.2.2.1.2.2 k ≠ 0) (hW : ∀ i, θ.2.2.2.1.2.1 i k ≠ 0)
    (hW' : (of θ.2.2.2.1.1.1).det ≠ 0) (hV : ((of θ.2.2.2.2.1).submatrix e id).det ≠ 0) :
    Function.Injective (firmVelocity θ) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨⟨u, s⟩, p, ⟨c, c'⟩, K, K', hK'⟩ h
  -- the features
  obtain rfl : u = 0 := funext fun a =>
    (mul_eq_zero.1 (congrFun (congrArg (fun P => P.2.1.1) h) a)).resolve_right (hγ a)
  have h1 : 0 * θ.2.1.2 + s = 0 := congrArg (fun P => P.2.1.2) h
  obtain rfl : s = 0 := by simpa using h1
  -- the layer with `W₂` and `b₂`
  have h2 : affineVel θ.2.2.2.1.2 (diagonal p, 0, diagonal fun _ => c, 0) = 0 :=
    congrArg (fun P => P.2.2.2.1.2) h
  have hc : c = 0 := by
    simpa [affineVel, hb] using congrFun (congrArg Prod.snd h2) k
  have hp : p = 0 := funext fun i => by
    simpa [affineVel, hc, hW i] using congrFun (congrFun (congrArg Prod.fst h2) i) k
  subst hc hp
  -- the layer with `W₁`, and the places
  have h3 : affineVel θ.2.2.2.1.1 (K, 0, diagonal 0, 0) = 0 := congrArg (fun P => P.2.2.2.1.1) h
  obtain rfl : K = 0 := eq_zero_of_mul_eq_zero hW' <| Matrix.ext fun i j => by
    simpa [affineVel] using congrFun (congrFun (congrArg Prod.fst h3) i) j
  have h4 : affineVel θ.2.2.2.2 (0, 0, (diagonal fun _ => c') + K', 0) = 0 :=
    congrArg (fun P => P.2.2.2.2) h
  obtain ⟨rfl, rfl⟩ := skew_eq_zero_of_mul_add_smul hK' (c := c') e hV <| Matrix.ext fun i j => by
    have h5 := congrFun (congrFun (congrArg Prod.fst h4) i) j
    simpa [affineVel, Matrix.mul_add, mul_comm, add_comm] using h5
  rfl

end Moves

/-- **Theorem 2 for GDES:** a lower bound for the number of redundant parameters, for almost all
weights. -/
theorem ae_funDim_gdes [Nonempty d] (hψ : Fintype.card d ≤ Fintype.card ψ) :
    ∀ᵐ θ : GdesParams φ ψ d τ, funDim gdes θ + (2 * Fintype.card φ + Fintype.card d ^ 2
      + Fintype.card d + 2 + Fintype.card d * (Fintype.card d - 1) / 2)
        ≤ Module.finrank ℝ (GdesParams φ ψ d τ) := by
  classical
  have k : d := Classical.arbitrary d
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hψ
  let P := GdesParams φ ψ d τ
  have hγ := ae_all_iff.2 fun a : φ => ae_volume_apply_ne_zero (P := P) (p₀ := 1)
    ⟨⟨fun θ => θ.2.1.1 a, fun _ _ => rfl⟩, fun _ _ => rfl⟩ one_ne_zero
  have hb := ae_volume_apply_ne_zero (P := P) (p₀ := 1)
    ⟨⟨fun θ => θ.2.2.2.1.2.2 k, fun _ _ => rfl⟩, fun _ _ => rfl⟩ one_ne_zero
  have hW := ae_all_iff.2 fun i : d => ae_volume_apply_ne_zero (P := P) (p₀ := 1)
    ⟨⟨fun θ => θ.2.2.2.1.2.1 i k, fun _ _ => rfl⟩, fun _ _ => rfl⟩ one_ne_zero
  have hW' := ae_volume_det_ne_zero (P := P) (p₀ := (0, 0, 0, (((1 : Matrix d d ℝ), 0), 0), 0))
    ⟨⟨fun θ => of θ.2.2.2.1.1.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    ((det_one (R := ℝ) (n := d)).trans_ne one_ne_zero)
  have hV := ae_volume_det_ne_zero (P := P)
    (p₀ := (0, 0, 0, 0, (fun i j => if i = e j then 1 else 0), 0))
    ⟨⟨fun θ => (of θ.2.2.2.2.1).submatrix e id, fun _ _ => rfl⟩, fun _ _ => rfl⟩ <| by
      have h : (of fun i j => if i = e j then (1 : ℝ) else 0).submatrix e id = 1 := by
        ext i j
        simp [Matrix.one_apply]
      exact (congrArg det h).trans_ne (by simp)
  filter_upwards [hγ, hb, hW, hW', hV] with θ hγ hb hW hW' hV
  have h1 := funDim_add_le_of_injective (F := gdes) (firmVelocity θ)
    (firmVelocity_injective θ k e hγ hb hW hW' hV) (firmVelocity_mem θ)
  refine le_trans (Nat.add_le_add_left (le_of_eq ?_) _) h1
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Module.finrank_matrix, Skips.finrank_antisymmetric, Finset.card_univ, smul_eq_mul, mul_one]
  ring

/-- With the sizes of the public code, `4,207,616` parameters, of which at least `400,642` are
redundant. -/
theorem gdes_numbers :
    Module.finrank ℝ (GdesParams (Fin 3584) (Fin 3584) (Fin 512) (Fin 4096)) = 4207616 ∧
      ∀ᵐ θ : GdesParams (Fin 3584) (Fin 3584) (Fin 512) (Fin 4096),
        400642 ≤ redundant gdes θ := by
  have h1 : Module.finrank ℝ (GdesParams (Fin 3584) (Fin 3584) (Fin 512) (Fin 4096)) = 4207616 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
  refine ⟨h1, ?_⟩
  filter_upwards [ae_funDim_gdes (φ := Fin 3584) (ψ := Fin 3584) (d := Fin 512) (τ := Fin 4096)
    (by simp)] with θ h
  rw [h1] at h
  simp only [Fintype.card_fin] at h
  rw [redundant, h1]
  omega

end GraphNets
