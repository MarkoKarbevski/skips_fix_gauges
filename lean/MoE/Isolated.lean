import LinearHybrid.Layers.OutputGates

/-!
# Gated layers in which some numbers vanish

`LinearHybrid/Layers/OutputGates.lean` shows that a layer `f_tj = a(v_t c_j) p_tj` with output gates
can be isolated, if no number `p_tj` vanishes for all inputs. In a mixture of experts the number
`p_tj` is zero for every input if the token `t` does not select the expert of the unit `j`. The same
proof works if every unit `j` has *one* token `t` at which `p_tj` does not vanish for all inputs:

* with free numbers in the gates, `(v_t ċ_j) p_tj = 0` and `ṗ_tj = -ω̇_ji p_tj` for all `t, j, i`;
* the first equation at one such token gives `ċ_j = 0`, and the second one gives a pair
  `(η, ϑ)` with `ṗ_tj = ϑ_j p_tj`, where `ϑ_j = -ω̇_ji` does not depend on the token.

* `gated_isolated_of_const`: the layer can be isolated up to the dimension of the space of these
  pairs (`Core.constPairs`).
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d]

/-- **The core has no other symmetries,** in the form for numbers that may vanish at some tokens: at
some weights the pairs `(η, ϑ)` with `ṗ_tj = ϑ_j p_tj` form a space of dimension at most `sym`, and
every unit has a token at which its number does not vanish for all inputs. -/
def CoreRigid (K : Core T J) (d : Type) [Fintype d] (sym : ℕ) : Prop :=
  ∃ θ : K.Wt d, Module.finrank ℝ (K.constPairs θ) ≤ sym ∧ ∀ j, ∃ t v, K.val θ v t j ≠ 0

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {K : Core T J} {G : Gate J} {a : Act}
  {χ : Normalization} {θ : K.Wt d} {φ : G.Wt d} {R : Matrix T d ℝ → U →ₗ[ℝ] Matrix T d ℝ}

/-- **With free numbers the gates and the core separate:** the other terms vanish, the columns of
the gates do not move, and the numbers `p_j` move by multiples of themselves. Here `τ j` is a token
at which the number of the unit `j` does not vanish. -/
private theorem gatedMap_free_one (hχ : χ.Pos) (hK : K.Analytic)
    (hR : ∀ u, AnalyticOnNhd ℝ (fun h => R h u) Set.univ) {𝒳 : Set (Matrix T d ℝ)}
    (h𝒳 : IsOpen 𝒳) (hne : 𝒳.Nonempty) (hz : ∀ h ∈ 𝒳, ∀ t j, 0 < (χ.map h * G.col φ) t j)
    (τ : J → T) (hp : ∀ h ∈ 𝒳, ∀ j, K.val θ (χ.map h) (τ j) j ≠ 0)
    {x : ((K.Wt d × G.Wt d) × Matrix J d ℝ) × U}
    (hx : ∀ h ∈ 𝒳, ∀ ς, gatedMap K G a χ θ φ R (1, h, ς) x = 0) :
    (∀ h, R h x.2 = 0) ∧ G.dotCol φ x.1.1.2 = 0 ∧
      ∀ v t j i, K.dot θ v x.1.1.1 t j = -(x.1.2 j i) * K.val θ v t j := by
  classical
  -- all numbers zero
  have h1 : ∀ h ∈ 𝒳, R h x.2 = 0 := by
    intro h hh
    funext t i
    have h2 := congrFun (congrFun (hx h hh fun _ => 0) t) i
    rw [gatedMap_apply, Finset.sum_eq_zero fun j _ => by
      simp only [Act.slope_zero, Act.level_zero, zero_mul, add_zero]] at h2
    rw [zero_add, Act.unit_one, one_mul] at h2
    exact h2
  -- all numbers but one zero
  have h2 : ∀ h ∈ 𝒳, ∀ t j i, (χ.map h * G.dotCol φ x.1.1.2) t j * K.val θ (χ.map h) t j = 0 ∧
      K.dot θ (χ.map h) x.1.1.1 t j + K.val θ (χ.map h) t j * x.1.2 j i = 0 := by
    intro h hh t j i
    refine a.eq_zero_of_forall (hz h hh t j).ne' fun s => ?_
    have h3 := congrFun (congrFun (hx h hh (Pi.single (t, j) s)) t) i
    rw [gatedMap_apply, Finset.sum_eq_single j] at h3
    · rw [Pi.single_eq_same, h1 h hh] at h3
      simpa using h3
    · intro l _ hl
      have h4 : (Pi.single (t, j) s : T × J → ℝ) (t, l) = 0 :=
        Pi.single_eq_of_ne (fun h => hl (congrArg Prod.snd h)) _
      rw [h4, Act.slope_zero, Act.level_zero, zero_mul, zero_mul, add_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  refine ⟨fun h => ?_, ?_, fun v t j i => ?_⟩
  · obtain ⟨h₀, hh₀⟩ := hne
    exact (hR x.2).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ h₀) (Filter.eventually_of_mem (h𝒳.mem_nhds hh₀) h1) (Set.mem_univ h)
  · -- the argument of the gate `j` does not move, for all inputs, seen at the token `τ j`
    funext l j
    have h3 : AnalyticOnNhd ℝ (fun v : Matrix T d ℝ => (v * G.dotCol φ x.1.1.2) (τ j) j)
        Set.univ := fun v _ => analyticAt_mul_apply
          (fun l => analyticAt_entry analyticAt_id (τ j) l) fun _ => analyticAt_const
    have h4 := eq_zero_of_nhd hχ h3 h𝒳 hne (fun h hh =>
      (mul_eq_zero.1 (h2 h hh (τ j) j l).1).resolve_right (hp h hh j))
        (Matrix.of fun s => if s = τ j then Pi.single l 1 else 0)
    have h5 : ((Matrix.of fun s => if s = τ j then Pi.single l (1 : ℝ) else 0)
        * G.dotCol φ x.1.1.2) (τ j) j = G.dotCol φ x.1.1.2 l j := by
      simp only [Matrix.mul_apply, Matrix.of_apply, ite_true, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    exact h5.symm.trans h4
  · have h3 : AnalyticOnNhd ℝ (fun v : Matrix T d ℝ =>
        K.dot θ v x.1.1.1 t j + K.val θ v t j * x.1.2 j i) Set.univ := fun v hv =>
      (analyticAt_entry (hK.dot θ x.1.1.1 v hv) t j).fun_add
        ((analyticAt_entry (hK.val_right θ v hv) t j).fun_mul analyticAt_const)
    have h4 := eq_zero_of_nhd hχ h3 h𝒳 hne (fun h hh => (h2 h hh t j i).2) v
    linear_combination h4

/-- **A gated layer can be isolated** up to the symmetries of its core and of its gates, if every
unit has a token at which its number does not vanish for all inputs. -/
theorem gated_isolated_of_const [Nonempty d] {s₁ s₂ : ℕ} (hKa : K.Analytic)
    (hGa : AnalyticOnNhd ℝ G.up Set.univ) (hK : CoreRigid K d s₁) (hG : G.Rigid d s₂) :
    Isolated (gated (d := d) K G a) (s₁ + s₂) := by
  classical
  intro χ hχ U _ _ _ R hR
  obtain ⟨θ, hθ, hval⟩ := hK
  choose τ hval using hval
  obtain ⟨φ, hφ, y, hy, hyi⟩ := hG
  obtain ⟨i₀⟩ := ‹Nonempty d›
  obtain ⟨𝒳, h𝒳, h𝒳c, hne, hz, hp⟩ := exists_nhd_of_gates (T := T) hχ hy
    (f := fun (j : J) v => K.val θ v (τ j) j)
    (fun j v hv => analyticAt_entry (hKa.val_right θ v hv) (τ j) j) hval
  -- large weights of the gates
  obtain ⟨lam, hle, hlam⟩ := ((eventually_finrank_le_of_gates hχ hyi h𝒳 h𝒳c hne hz
    isPreconnected_univ (Set.mem_univ _) (𝒯 := gatedMap K G a χ θ φ R) fun x =>
      (analyticOnNhd_gatedMap hχ hKa hR x).mono (Set.subset_univ _)).and
        (eventually_gt_atTop 0)).exists
  refine ⟨((θ, G.grow lam φ), Matrix.of fun _ _ => 1), ?_⟩
  -- the solutions with free numbers
  have hfree : Module.finrank ℝ (⨅ p : (𝒳 ×ˢ Set.univ : Set (Matrix T d ℝ × (T × J → ℝ))),
      LinearMap.ker (gatedMap K G a χ θ φ R (1, p)) :
        Submodule ℝ (((K.Wt d × G.Wt d) × Matrix J d ℝ) × U))
          ≤ s₁ + s₂ + Module.finrank ℝ (commonKer R) := by
    set S : Submodule ℝ (((K.Wt d × G.Wt d) × Matrix J d ℝ) × U) :=
      ⨅ p : (𝒳 ×ˢ Set.univ : Set (Matrix T d ℝ × (T × J → ℝ))),
        LinearMap.ker (gatedMap K G a χ θ φ R (1, p)) with hS
    have hmem : ∀ x ∈ S, (∀ h, R h x.2 = 0) ∧ G.dotCol φ x.1.1.2 = 0 ∧
        ∀ v t j i, K.dot θ v x.1.1.1 t j = -(x.1.2 j i) * K.val θ v t j := fun x hx =>
      gatedMap_free_one (a := a) hχ hKa hR h𝒳 hne hz τ hp fun h hh ς =>
        LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx ⟨(h, ς), hh, trivial⟩)
    let g : S →ₗ[ℝ] (K.constPairs θ × G.still φ) × commonKer R :=
      { toFun := fun x => ((⟨(x.1.1.1.1, fun j => -(x.1.1.2 j i₀)),
            fun v t j => (hmem x.1 x.2).2.2 v t j i₀⟩,
          ⟨x.1.1.1.2, G.mem_still.2 (hmem x.1 x.2).2.1⟩),
          ⟨x.1.2, mem_commonKer.2 (hmem x.1 x.2).1⟩)
        map_add' := fun x y => Prod.ext (Prod.ext (Subtype.ext (Prod.ext rfl
          (funext fun j => neg_add _ _))) rfl) rfl
        map_smul' := fun c x => Prod.ext (Prod.ext (Subtype.ext (Prod.ext rfl
          (funext fun j => (mul_neg _ _).symm))) rfl) rfl }
    have hg : Function.Injective g := by
      refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx => ?_)
      have e1 : x.1.1.1.1 = 0 := congrArg (fun z => z.1.1.1.1) hx
      have e2 : x.1.1.1.2 = 0 := congrArg (fun z => z.1.2.1) hx
      have e3 : x.1.2 = 0 := congrArg (fun z => z.2.1) hx
      have e4 : x.1.1.2 = 0 := by
        funext j i
        obtain ⟨v, hv⟩ := hval j
        have h1 := (hmem x.1 x.2).2.2 v (τ j) j i
        rw [e1, map_zero] at h1
        exact neg_eq_zero.1 ((mul_eq_zero.1 (Eq.symm h1)).resolve_right hv)
      exact Subtype.ext (Prod.ext (Prod.ext (Prod.ext e1 e2) e4) e3)
    refine (LinearMap.finrank_le_finrank_of_injective hg).trans ?_
    rw [Module.finrank_prod, Module.finrank_prod]
    exact Nat.add_le_add_right (add_le_add hθ hφ) _
  -- the solutions at the weights of the layer are images of solutions of `gatedMap`
  refine le_trans ?_ (hle.trans hfree)
  let σ : (((K.Wt d × G.Wt d) × Matrix J d ℝ) × U) →ₗ[ℝ] (((K.Wt d × G.Wt d) × Matrix J d ℝ) × U) :=
    ((LinearMap.id.prodMap (G.growDir lam)).prodMap LinearMap.id).prodMap LinearMap.id
  have key : ∀ S S' : Submodule ℝ (((K.Wt d × G.Wt d) × Matrix J d ℝ) × U), S ≤ S'.map σ →
      Module.finrank ℝ S ≤ Module.finrank ℝ S' := fun S S' h =>
    (Submodule.finrank_mono h).trans (Submodule.finrank_map_le σ _)
  refine key _ _ ?_
  rintro ⟨⟨⟨θ', φ'⟩, ω'⟩, u⟩ hx
  obtain ⟨φ₁, rfl⟩ := G.growDir_surjective hlam.ne' φ'
  refine ⟨(((θ', φ₁), ω'), u), (Submodule.mem_iInf _).2 fun h => LinearMap.mem_ker.2 ?_, rfl⟩
  rw [gatedMap_eq hKa hGa hlam]
  have h1 := (mem_commonKer (U := (gated (d := d) K G a).Wt × U)).1 hx (h : Matrix T d ℝ)
  exact (congrArg (fun y => a.unit lam⁻¹ • y) h1).trans (smul_zero _)

end MoE
