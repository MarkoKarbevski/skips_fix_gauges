import HyperLatent.Networks.DenseKernel

/-!
# Dense connections (Lemma 12)

Paper, Appendix C.4. "So the rescalings add `ϱ = 2L + 1` in the case (id), `ϱ = L + 1` in the case
(N) to the dimension of the symmetries, if no `C_kj` vanishes."

**Lemma 12** (Dense connections). "There are weights of the layers, of `E` and of `D` such that the
flat directions of the dense network at `C = (1, …, 1)` form a space of dimension at most
`dim 𝔤 + layer symmetries + ϱ`."

* `connRho χ`: the number `ϱ`.
* `exists_finrank_flatOf_connDirs_le`: the statement that the paper's proof shows, for the flat
  directions with `Ċ ∈ connDirs χ`; for `Ċ = 0` it is the lower bound of Theorem 2.
* `exists_finrank_flatOf_denseFam_le`: Lemma 12. `connDirs χ` is the common kernel of `ϱ` linear
  functionals, so passing to it loses at most `ϱ` dimensions.
* `generically_rank_eq_card`: generic matrices with enough rows have independent columns.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [DecidableEq T] [Fintype d] [Fintype dIn]
  [Fintype dOut] {L : ℕ}

/-- **The dimension of the rescalings of the dense network,** less the one that is a change of
basis: `2L + 1` without normalization, `L + 1` under pre-RMSNorm. -/
def connRho (χ : HiddenNorm L) : ℕ :=
  match χ with
  | .none => 2 * L + 1
  | .rms _ => L + 1

/-- The component of a direction at the connections. -/
def connProj (κ : Fin L → LayerSpec T d) :
    NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) →ₗ[ℝ] (ConnIdx L → ℝ) where
  toFun η := η.2.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### Matrices of full rank -/

omit [Fintype T] [DecidableEq T] [Fintype dIn] [Fintype dOut] in
/-- **Generic matrices with at least as many rows as columns have independent columns.** -/
theorem generically_rank_eq_card {m : Type} [Fintype m]
    (hm : Fintype.card d ≤ Fintype.card m) :
    Generically fun M : Matrix m d ℝ => M.rank = Fintype.card d := by
  classical
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hm
  -- the function `det (Mᵀ M)`
  refine ⟨fun M => (Mᵀ * M).det, ?_, ⟨Matrix.of fun i j => if i = φ j then 1 else 0, ?_⟩,
    fun M hM => ?_⟩
  · -- it is a polynomial in the entries
    simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.transpose_apply]
    have hent : ∀ (i : m) (j : d), AnalyticOnNhd ℝ (fun M : Matrix m d ℝ => M i j) Set.univ :=
      fun i j => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m => d → ℝ) i)).analyticOnNhd _
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun l _ =>
        (hent l _).mul (hent l _))
  · -- it is `1` at the first `d` columns of the identity
    have h1 : (Matrix.of fun (i : m) (j : d) => if i = φ j then (1 : ℝ) else 0)ᵀ
        * (Matrix.of fun (i : m) (j : d) => if i = φ j then (1 : ℝ) else 0) = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, φ.injective.eq_iff,
        Matrix.one_apply]
    dsimp only
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · -- where it does not vanish, `Mᵀ M` has the rank `d`, so `M` has it
    refine le_antisymm (Matrix.rank_le_card_width M) ?_
    have h1 : (Mᵀ * M).rank = Fintype.card d :=
      Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hM))
    rw [← h1]
    exact Matrix.rank_mul_le_right _ _

/-! ### The count of dimensions -/

/-- Passing to the directions on which a linear map with values in a space `R` vanishes loses at
most `dim R` dimensions. -/
private theorem finrank_le_inf_ker_dns {P R : Type*} [AddCommGroup P] [Module ℝ P]
    [FiniteDimensional ℝ P] [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R]
    (S : Submodule ℝ P) (f : P →ₗ[ℝ] R) :
    Module.finrank ℝ S
      ≤ Module.finrank ℝ (S ⊓ LinearMap.ker f : Submodule ℝ P) + Module.finrank ℝ R := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.ker f)
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  have h3 := Submodule.finrank_le (S ⊔ LinearMap.ker f)
  have h4 := Submodule.finrank_le (LinearMap.range f)
  omega

/-- `connDirs χ` is given by `ϱ` linear conditions: the `L + 1` entries of the last row, and in
the case (id) the `L` entries `(k, 0)` with `k < L`. -/
private theorem exists_ker_eq_connDirs_dns (χ : HiddenNorm L) :
    ∃ f : (ConnIdx L → ℝ) →ₗ[ℝ] (Fin (connRho χ) → ℝ), LinearMap.ker f = connDirs χ := by
  -- the conditions, numbered by a type with `ϱ` elements
  suffices h : ∃ (ι : Type) (_ : Fintype ι) (q : ι → ConnIdx L), Fintype.card ι = connRho χ
      ∧ ∀ C : ConnIdx L → ℝ, (∀ i, C (q i) = 0) ↔ C ∈ connDirs χ by
    obtain ⟨ι, _, q, hcard, hq⟩ := h
    let e : Fin (connRho χ) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨LinearMap.pi fun i => LinearMap.proj (q (e i)), ?_⟩
    ext C
    rw [LinearMap.mem_ker, ← hq, funext_iff]
    exact ⟨fun h i => by have := h (e.symm i); rwa [LinearMap.pi_apply, LinearMap.proj_apply,
      e.apply_symm_apply] at this, fun h i => h (e i)⟩
  cases χ with
  | none =>
    refine ⟨Fin (L + 1) ⊕ Fin L, inferInstance, Sum.elim
      (fun j => ⟨(Fin.last L, j), Fin.le_last j⟩) (fun k => ⟨(k.castSucc, 0), Fin.zero_le _⟩),
      ?_, fun C => ⟨fun h => ⟨fun j => h (Sum.inl j), fun _ k => ?_⟩, ?_⟩⟩
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, connRho]
      omega
    · -- the entry `(L, 0)` is one of the last row
      induction k using Fin.lastCases with
      | last => exact h (Sum.inl 0)
      | cast k => exact h (Sum.inr k)
    · rintro ⟨h, h0⟩ (j | k)
      · exact h j
      · exact h0 rfl k.castSucc
  | rms ε =>
    refine ⟨Fin (L + 1), inferInstance, fun j => ⟨(Fin.last L, j), Fin.le_last j⟩,
      Fintype.card_fin _, fun C => ⟨fun h => ⟨h, fun h0 => ?_⟩, fun h => h.1⟩⟩
    cases h0

/-- **The limit of the rescaled derivatives,** the expression of Lemma 7 with `m = 1`, as a linear
map of the direction `(Ė, (ẇ, ξ), Ḋ)`. -/
private noncomputable def limitMap_dns (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (E : Matrix dIn d ℝ) (w : LayerWts κ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) :
    (Matrix dIn d ℝ × (LayerWts κ × connDirs χ) × Matrix d dOut ℝ) →ₗ[ℝ] Matrix T dOut ℝ where
  toFun η := fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) (x * E)
    (x * η.1 + densePsi κ χ w (x * E) η.2.1) * D + (χ (Fin.last L)).map (x * E) * η.2.2
  map_add' η η' := by
    show fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) (x * E)
        (x * (η.1 + η'.1) + densePsi κ χ w (x * E) (η.2.1 + η'.2.1)) * D
      + (χ (Fin.last L)).map (x * E) * (η.2.2 + η'.2.2) = _
    rw [Matrix.mul_add, map_add (densePsi κ χ w (x * E)), add_add_add_comm, map_add,
      Matrix.add_mul, Matrix.mul_add, add_add_add_comm]
  map_smul' c η := by
    show fderiv ℝ ((χ (Fin.last L)).map : Matrix T d ℝ → Matrix T d ℝ) (x * E)
        (x * (c • η.1) + densePsi κ χ w (x * E) (c • η.2.1)) * D
      + (χ (Fin.last L)).map (x * E) * (c • η.2.2) = _
    rw [Matrix.mul_smul, map_smul, ← smul_add, map_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_add, RingHom.id_apply]

/-- **Lemma 12, what its proof shows:** at some weights the flat directions of the dense network at
`C = (1, …, 1)` whose component at the connections lies in `connDirs χ` form a space of dimension
at most `dim 𝔤` plus the layer symmetries. -/
theorem exists_finrank_flatOf_connDirs_le (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ))) :
    ∃ θ₀ : NetParams d dIn dOut (LayerWts κ), Module.finrank ℝ
      (flatOf (denseFam κ χ) ((θ₀.1, (θ₀.2.1, 1), θ₀.2.2) :
          NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)))
        ⊓ (connDirs χ).comap (connProj κ) : Submodule ℝ _)
      ≤ χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  have : Nonempty T := ⟨t⟩
  -- weights of the layers at which the solutions of (14) are the layer symmetries, and ends of
  -- rank `d`
  obtain ⟨w, hw⟩ := exists_finrank_layerSolutions_le κ sym hχ hd t hfree
  obtain ⟨E, hE⟩ := (generically_rank_eq_card hIn).exists_mem
  obtain ⟨D', hD'⟩ := (generically_rank_eq_card hOut).exists_mem
  obtain ⟨D, hD⟩ : ∃ D : Matrix d dOut ℝ, D.rank = Fintype.card d :=
    ⟨D'ᵀ, by rw [Matrix.rank_transpose, hD']⟩
  -- "The rank is lower semicontinuous, so it suffices to study the directions for which the limit
  -- vanishes": one small `τ ≠ 0`
  obtain ⟨τ, hτ, hτ0⟩ := ((eventually_finrank_comap_flatOf_le (denseFam κ χ)
    (smallPoint κ E w D) (smallDir κ χ) (limitMap_dns κ χ E w D)
    fun x η => tendsto_fderiv_denseFam κ hκ hχ E w D x η).and self_mem_nhdsWithin).exists
  -- Lemma 7 with `m = 1`: these directions are given by `Ξ ∈ 𝔤` and by a solution of (14)
  have hlim : Module.finrank ℝ (⨅ x, LinearMap.ker (limitMap_dns κ χ E w D x) : Submodule ℝ _)
      ≤ χ.dim (Fintype.card d) + Module.finrank ℝ
        (layerSolutions (χ (Fin.last L)) (densePsi κ χ w)) := by
    rw [← χ.dim_get (Fin.last L)]
    refine finrank_ends_le (hχ (Fin.last L)) hE hD one_pos (densePsi κ χ w)
      (fun hN η => densePsi_bounded κ hκ hχ (mt (χ.get_eq_none_iff _).2 hN) w η) _ fun η hη x => ?_
    simp only [one_smul]
    exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hη x)
  refine ⟨(E, fun ℓ => ((w ℓ).1, τ • (w ℓ).2), D), ?_⟩
  -- the flat directions with `Ċ ∈ connDirs χ` are images of the rescaling of the directions
  have hle : (flatOf (denseFam κ χ) (smallPoint κ E w D τ) ⊓ (connDirs χ).comap (connProj κ))
      ≤ ((flatOf (denseFam κ χ) (smallPoint κ E w D τ)).comap (smallDir κ χ τ)).map
          (smallDir κ χ τ) := by
    intro η hη
    obtain ⟨η', rfl⟩ := mem_range_smallDir κ χ hτ0 η hη.2
    exact Submodule.mem_map_of_mem hη.1
  calc _ ≤ _ := Submodule.finrank_mono hle
    _ ≤ _ := Submodule.finrank_map_le _ _
    _ ≤ _ := hτ
    _ ≤ _ := hlim
    _ ≤ _ := Nat.add_le_add_left hw _

/-- **Lemma 12 (Dense connections).** -/
theorem exists_finrank_flatOf_denseFam_le (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (t : T)
    (hfree : ∀ ℓ (e₀ : d → ℝ), e₀ ≠ 0 → ∃ q, Nonempty (FreeForm (κ ℓ) q t e₀ (sym ℓ))) :
    ∃ θ₀ : NetParams d dIn dOut (LayerWts κ), Module.finrank ℝ
      (flatOf (denseFam κ χ) ((θ₀.1, (θ₀.2.1, 1), θ₀.2.2) :
          NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ))))
      ≤ χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ + connRho χ := by
  obtain ⟨θ₀, h⟩ := exists_finrank_flatOf_connDirs_le κ sym hχ hd hIn hOut hsym t hfree
  refine ⟨θ₀, ?_⟩
  -- "It suffices to show that the flat directions with `Ċ_{L+1,j} = 0` for all `j`, and in the case
  -- (id) also `Ċ_k0 = 0`, form a space of dimension at most `dim 𝔤 + layer symmetries`, because
  -- these are `ϱ` conditions"
  obtain ⟨f, hf⟩ := exists_ker_eq_connDirs_dns χ
  have h1 := finrank_le_inf_ker_dns
    (flatOf (denseFam κ χ) ((θ₀.1, (θ₀.2.1, 1), θ₀.2.2) :
      NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)))) (f ∘ₗ connProj κ)
  rw [LinearMap.ker_comp, hf, Module.finrank_fin_fun] at h1
  omega

end HyperLatent
