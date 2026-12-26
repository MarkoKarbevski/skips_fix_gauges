import HyperLatent.Deployed.MixMap
import HyperLatent.Manifold.Limit

/-!
# mHC as deployed

Paper, Appendix D.2. The deployed models change the network of Theorem 5 in two places. They compute
the mixing matrices with the first `K` steps of the Sinkhorn iteration, and DeepSeek-V4 reads the
streams at the end not through their sum but through one more token-dependent combination
`a_{L+1} h_L`, with the gates `a_{L+1} = σ(α ĥ_L φ + β)` of equation (21).

* `mhcConnWith S`: the connections (7) with a map `S` in the place of `𝒮`; `mhcFamWith S`: the
  network with these connections and the sum of the streams at the end. For `S = 𝒮` they are
  `mhcConn` and `mhcFam`.
* `EndIn n d`: the parameters `(φ, β, α)` of the gates at the end; `endGate`: these gates;
  `mhcEndFam S`: the network with these gates.
* `connRedundant r n d L`: the number of redundant connection parameters if `r` logits of a mixing
  matrix are redundant. With gates at the end one more parameter is redundant, their scale `α`.
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {n L : ℕ}

/-- **The connections of a layer of mHC, equation (7), with a map `S` from the logits to the mixing
matrix** in the place of `𝒮`. -/
noncomputable def mhcConnWith (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (g : GateIn n d) (h : Fin n → Matrix T d ℝ) : Connections T n where
  a t i := Real.sigmoid (g.1.2.2 * (gateState ε h * g.1.1) t i + g.1.2.1 i)
  A t := S (Matrix.of fun r m =>
    g.2.2.2.2 * (gateState ε h * g.2.2.1) t (r, m) + g.2.2.2.1 r m)
  b t i := 2 * Real.sigmoid (g.2.1.2.2 * (gateState ε h * g.2.1.1) t i + g.2.1.2.1 i)

omit [Fintype T] in
/-- With the map `𝒮` these are the connections of Theorem 5. -/
theorem mhcConnWith_sinkhorn (ε : ℝ) (g : GateIn n d) (h : Fin n → Matrix T d ℝ) :
    mhcConnWith sinkhorn ε g h = mhcConn ε g h := rfl

/-- **The hidden states of mHC with the mixing map `S`:** all streams start with `u`. -/
noncomputable def mhcHidden (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ)
    (m : LayerWts κ × (Fin L → GateIn n d)) (u : Matrix T d ℝ) :
    Fin (L + 1) → Fin n → Matrix T d ℝ :=
  streamHidden (lyr κ m.1) χ.map (fun ℓ h => mhcConnWith S (εg ℓ) (m.2 ℓ) h) u

/-- **mHC with the mixing map `S` and the sum of the streams at the end** as a family of functions
of its parameters. -/
noncomputable def mhcFamWith (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ)
    (θ : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) (x : Matrix T dIn ℝ) :
    Matrix T dOut ℝ :=
  χ.map (Fin.last L) (∑ i, mhcHidden S κ χ εg θ.2.1 (x * θ.1) (Fin.last L) i) * θ.2.2

omit [Fintype T] [Fintype dOut] in
/-- With the map `𝒮` this is the network of Theorem 5. -/
theorem mhcFamWith_sinkhorn (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ)
    (θ : NetParams d dIn dOut (LayerWts κ × (Fin L → GateIn n d))) (x : Matrix T dIn ℝ) :
    mhcFamWith sinkhorn κ χ εg θ x = mhcFam κ χ εg n θ x := rfl

/-- **The parameters of the gates at the end:** a matrix `φ`, a bias `β` and a scale `α`. -/
abbrev EndIn (n : ℕ) (d : Type) : Type := Matrix (Fin n × d) (Fin n) ℝ × (Fin n → ℝ) × ℝ

/-- **The gates `a_{L+1} = σ(α ĥ_L φ + β)` at the end,** at every token. -/
noncomputable def endGate (ε : ℝ) (g : EndIn n d) (h : Fin n → Matrix T d ℝ) : T → Fin n → ℝ :=
  fun t i => Real.sigmoid (g.2.2 * (gateState ε h * g.1) t i + g.2.1 i)

/-- The combination `c h` of the streams with the weights `c` at every token. -/
def combine (c : T → Fin n → ℝ) (h : Fin n → Matrix T d ℝ) : Matrix T d ℝ :=
  Matrix.of fun t j => ∑ i, c t i * h i t j

/-- **mHC with the mixing map `S` and gates at the end** as a family of functions of its parameters:
`y = χ(a_{L+1} h_L) D`. The input of the gates at the end is normalized by RMSNorm with the constant
`εe`. -/
noncomputable def mhcEndFam (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ) (εe : ℝ)
    (θ : NetParams d dIn dOut ((LayerWts κ × (Fin L → GateIn n d)) × EndIn n d))
    (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  χ.map (Fin.last L) (combine (endGate εe θ.2.1.2 (mhcHidden S κ χ εg θ.2.1.1 (x * θ.1)
    (Fin.last L))) (mhcHidden S κ χ εg θ.2.1.1 (x * θ.1) (Fin.last L))) * θ.2.2

/-- **The number of redundant connection parameters of mHC as deployed,** if `r` of the logits of a
mixing matrix are redundant: `n² (nd + 1) + 2n (n - 1) d + 3` for the first layer, as in Theorem 5,
and `r (nd + 1) + 3` for each of the others. It is `r = n` for a finite number of Sinkhorn steps,
and `r = 2n - 1` for `𝒮` with gates at the end. -/
def connRedundant (r n d L : ℕ) : ℕ :=
  n ^ 2 * (n * d + 1) + 2 * n * (n - 1) * d + 3 + (L - 1) * (r * (n * d + 1) + 3)

/-! ### The directions that are left -/

/-- **The directions of the connection parameters of the layer `ℓ` that are left** after the
redundant ones: no scale `α` moves; in the first layer the block differences of `φ^pre` and
`φ^post`, and all of `φ^res` and `β^res`, do not move; in the other layers the rows of `φ̇^res` and
`β̇^res` are fixed by the projection `center` along the redundant logits. -/
def leftGateDirs (M : MixMap n) (d : Type) [Fintype d] {L : ℕ} (ℓ : Fin L) :
    Submodule ℝ (GateIn n d) where
  carrier := {ζ | (ζ.1.2.2 = 0 ∧ ζ.2.1.2.2 = 0 ∧ ζ.2.2.2.2 = 0)
    ∧ ((ℓ : ℕ) = 0 → blockDiff ζ.1.1 = 0 ∧ blockDiff ζ.2.1.1 = 0 ∧ ζ.2.2.1 = 0 ∧ ζ.2.2.2.1 = 0)
    ∧ (∀ p, M.center (logitRow ζ.2.2.1 p) = logitRow ζ.2.2.1 p)
    ∧ M.center ζ.2.2.2.1 = ζ.2.2.2.1}
  zero_mem' := ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨blockDiff_zero, blockDiff_zero, rfl, rfl⟩,
    fun _ => map_zero M.center, map_zero M.center⟩
  add_mem' := by
    rintro ζ ζ' ⟨⟨h1, h2, h3⟩, h4, h6, h7⟩ ⟨⟨h1', h2', h3'⟩, h4', h6', h7'⟩
    refine ⟨⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_, ?_⟩, fun p => ?_, ?_⟩
    · exact (congrArg₂ (· + ·) h1 h1').trans (add_zero 0)
    · exact (congrArg₂ (· + ·) h2 h2').trans (add_zero 0)
    · exact (congrArg₂ (· + ·) h3 h3').trans (add_zero 0)
    · exact (blockDiff_add _ _).trans
        ((congrArg₂ (· + ·) (h4 h).1 (h4' h).1).trans (add_zero 0))
    · exact (blockDiff_add _ _).trans
        ((congrArg₂ (· + ·) (h4 h).2.1 (h4' h).2.1).trans (add_zero 0))
    · exact (congrArg₂ (· + ·) (h4 h).2.2.1 (h4' h).2.2.1).trans (add_zero 0)
    · exact (congrArg₂ (· + ·) (h4 h).2.2.2 (h4' h).2.2.2).trans (add_zero 0)
    · exact (M.center.map_add _ _).trans (congrArg₂ (· + ·) (h6 p) (h6' p))
    · exact (M.center.map_add _ _).trans (congrArg₂ (· + ·) h7 h7')
  smul_mem' := by
    rintro r ζ ⟨⟨h1, h2, h3⟩, h4, h6, h7⟩
    refine ⟨⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_, ?_⟩, fun p => ?_, ?_⟩
    · exact (congrArg (r • ·) h1).trans (smul_zero r)
    · exact (congrArg (r • ·) h2).trans (smul_zero r)
    · exact (congrArg (r • ·) h3).trans (smul_zero r)
    · exact (blockDiff_smul _ _).trans ((congrArg (r • ·) (h4 h).1).trans (smul_zero r))
    · exact (blockDiff_smul _ _).trans ((congrArg (r • ·) (h4 h).2.1).trans (smul_zero r))
    · exact (congrArg (r • ·) (h4 h).2.2.1).trans (smul_zero r)
    · exact (congrArg (r • ·) (h4 h).2.2.2).trans (smul_zero r)
    · exact (M.center.map_smul _ _).trans (congrArg (r • ·) (h6 p))
    · exact (M.center.map_smul _ _).trans (congrArg (r • ·) h7)

/-- The inclusion of the directions that are left into all directions of the layers and their
connections. -/
def leftIncl (M : MixMap n) (κ : Fin L → LayerSpec T d) :
    (LayerWts κ × ∀ ℓ : Fin L, leftGateDirs M d ℓ) →ₗ[ℝ] (LayerWts κ × (Fin L → GateIn n d)) where
  toFun η := (η.1, fun ℓ => (η.2 ℓ : GateIn n d))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The matrices `ψ` with a block of `d` rows for every stream whose blocks add up to zero: the
block differences of the matrix `φ` of a gate. -/
def blockDiffs (n : ℕ) (d c : Type) : Submodule ℝ (Matrix (Fin n × d) c ℝ) where
  carrier := {ψ | blockSum ψ = 0}
  zero_mem' := by
    ext j e
    show ∑ _i : Fin n, (0 : ℝ) = 0
    exact Finset.sum_const_zero
  add_mem' := fun {ψ ψ'} h h' => by
    show blockSum (ψ + ψ') = 0
    rw [blockSum_add, h, h', add_zero]
  smul_mem' := fun r ψ h => by
    show blockSum (r • ψ) = 0
    rw [blockSum_smul, h, smul_zero]

end HyperLatent
