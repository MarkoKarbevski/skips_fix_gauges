import SkipsLean.DepthMixed.BlockStep
import SkipsLean.Dimension.GenericRank

/-!
# Steps at every block give the functional dimension

Proposition D.4 of the dimension paper, in the case (+), for blocks of any kinds in any order: if
every block has a step (`BlockStep`), the flat directions are those of `L + 1` antisymmetric changes
of basis and of the symmetries inside the blocks. As the network is real-analytic in the weights,
one such parameter gives the lower bound at almost every parameter.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise Topology

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut] {ε : ℝ}

/-- **Proposition D.4, case (+), for blocks of any kinds:** if `θ` is regular and every block `ℓ`
has a step with a space `V ℓ` of dimension at most `s ℓ`, then
`P ≤ fd(θ) + (L + 1) d (d - 1) / 2 + ∑ s_ℓ`. -/
theorem finrank_le_funDim_of_blockStep [Nonempty T] (hε : 0 < ε) (A : Arch T d L)
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut)
    (hθ : Regular A θ) (s : Fin L → ℕ)
    (V : ∀ ℓ, Submodule ℝ (Matrix d (A.r ℓ) ℝ × Matrix (A.w ℓ) d ℝ))
    (hs : ∀ ℓ, Module.finrank ℝ (V ℓ) ≤ s ℓ) (hV : ∀ ℓ, BlockStep A θ ℓ (V ℓ)) :
    Module.finrank ℝ (Params A dIn dOut)
      ≤ funDim A 0 θ + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, s ℓ) := by
  classical
  -- **the claims at all hidden states:** the changes of basis after `h_k`, by the steps
  have claim : ∀ k : Fin (L + 1), ∀ (Z : Matrix d d ℝ) (η : Params A dIn dOut),
      SuffixFlat A θ k Z η →
      ∃ X : Fin (L + 1) → antisymmetric d, (X k : Matrix d d ℝ) = Z ∧
        (∀ ℓ : Fin L, k ≤ ℓ.castSucc →
          (η.read ℓ + (X ℓ.castSucc : Matrix d d ℝ) * θ.read ℓ,
            η.write ℓ - θ.write ℓ * (X ℓ.succ : Matrix d d ℝ)) ∈ V ℓ) ∧
        η.D = -((X (Fin.last L) : Matrix d d ℝ) * θ.D) := by
    intro k
    induction k using Fin.reverseInduction with
    | last =>
      -- Lemma D.5
      intro Z η h
      obtain ⟨X, hX, hXa, -, hXD⟩ := claimRMS_last A θ hε hχ hθ.rank_D Z η h
      have hZa : Z ∈ antisymmetric d := hX ▸ hXa (Fin.last L) le_rfl
      refine ⟨fun _ => ⟨Z, hZa⟩, rfl, fun ℓ hℓ => absurd hℓ (not_le.2 (Fin.castSucc_lt_last ℓ)), ?_⟩
      rw [hXD, hX]
    | cast j ih =>
      -- the step for block `j`, then the claim after it
      intro Z η h
      obtain ⟨hZa, Z', hmem, hZ'⟩ := hV j Z η h
      obtain ⟨X, hX, hXV, hXD⟩ := ih Z' η hZ'
      refine ⟨Function.update X j.castSucc ⟨Z, hZa⟩, by rw [Function.update_self], ?_, ?_⟩
      · intro ℓ hℓ
        have hne : ℓ.succ ≠ j.castSucc := by
          have : (j : ℕ) ≤ (ℓ : ℕ) := hℓ
          intro e
          have := congrArg Fin.val e
          simp only [Fin.val_succ, Fin.val_castSucc] at this
          omega
        rw [Function.update_of_ne hne]
        rcases eq_or_ne ℓ j with rfl | hℓj
        · rw [Function.update_self, hX]
          exact hmem
        · have hne' : ℓ.castSucc ≠ j.castSucc := fun e => hℓj (Fin.castSucc_injective L e)
          rw [Function.update_of_ne hne']
          refine hXV ℓ ?_
          have h1 : (j : ℕ) ≤ (ℓ : ℕ) := hℓ
          have h2 : (j : ℕ) ≠ (ℓ : ℕ) := fun e => hℓj (Fin.ext e.symm)
          show (j : ℕ) + 1 ≤ (ℓ : ℕ)
          omega
      · rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne', hXD]
  -- the map from the families `(X, v)` to the parameters
  let Φ : ((Fin (L + 1) → antisymmetric d) × (∀ ℓ, V ℓ)) →ₗ[ℝ] Params A dIn dOut :=
    { toFun := fun p =>
        { E := θ.E * (p.1 0 : Matrix d d ℝ)
          read := fun ℓ => (p.2 ℓ : Matrix d (A.r ℓ) ℝ × Matrix (A.w ℓ) d ℝ).1
            - (p.1 ℓ.castSucc : Matrix d d ℝ) * θ.read ℓ
          write := fun ℓ => (p.2 ℓ : Matrix d (A.r ℓ) ℝ × Matrix (A.w ℓ) d ℝ).2
            + θ.write ℓ * (p.1 ℓ.succ : Matrix d d ℝ)
          D := -((p.1 (Fin.last L) : Matrix d d ℝ) * θ.D) }
      map_add' := fun p q => by
        apply Params.ext'
        · simp [Matrix.mul_add]
        · intro ℓ
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, Matrix.add_mul,
            Params.add_read]
          abel
        · intro ℓ
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, Matrix.mul_add,
            Params.add_write]
          abel
        · simp only [Prod.fst_add, Pi.add_apply, Submodule.coe_add, Matrix.add_mul, Params.add_D]
          abel
      map_smul' := fun c p => by
        apply Params.ext'
        · simp
        · intro ℓ
          simp [smul_sub]
        · intro ℓ
          simp [smul_add]
        · simp }
  -- every flat direction is in its range
  have hflat : flat A 0 θ ≤ LinearMap.range Φ := by
    intro η hη
    have hx : ∀ x : Matrix T dIn ℝ,
        fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ 0 h') (x * θ.E) (x * η.E)
          + fderiv ℝ (fun θ' : Params A dIn dOut => suffix A 0 θ' 0 (x * θ.E)) θ η = 0 := by
      intro x
      rw [← fderiv_eval_eq_fderiv_suffix_rmsNorm A θ hε hχ hf x η]
      exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hη x)
    obtain ⟨Z, hEZ, hZ⟩ :=
      suffixFlat_of_flat_at_write_rmsNorm A θ hε hχ hf hθ 0 θ.E hθ.rank_E η.E η hx
    obtain ⟨X, hX0, hXV, hXD⟩ := claim 0 Z η hZ
    refine ⟨(X, fun ℓ => ⟨_, hXV ℓ (Fin.zero_le _)⟩), Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_)
      hXD.symm⟩
    · show θ.E * (X 0 : Matrix d d ℝ) = η.E
      rw [hX0, hEZ]
    · exact add_sub_cancel_right _ _
    · exact sub_add_cancel _ _
  -- a space of dimension at most `(L + 1) d (d - 1) / 2 + ∑ s_ℓ`
  have hdim : Module.finrank ℝ (LinearMap.range Φ)
      ≤ (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, s ℓ := by
    calc Module.finrank ℝ (LinearMap.range Φ)
        ≤ Module.finrank ℝ ((Fin (L + 1) → antisymmetric d) × (∀ ℓ, V ℓ)) :=
          LinearMap.finrank_range_le Φ
      _ = (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + ∑ ℓ, Module.finrank ℝ (V ℓ) := by
        rw [Module.finrank_prod, Module.finrank_pi_fintype, finrank_antisymmetric,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          Module.finrank_pi_fintype]
      _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum fun ℓ _ => hs ℓ) _
  -- `fd(θ) + dim K(θ) = P`
  have h := funDim_add_finrank_flat' (S := 0) θ
  have hmono := Submodule.finrank_mono hflat
  omega

/-- **The lower bound at almost every parameter:** if every block has weights with a step
(`HasBlockStep`), then for almost all weights
`P ≤ fd(θ) + (L + 1) d (d - 1) / 2 + ∑ s_ℓ`. -/
theorem ae_finrank_le_funDim_of_hasBlockStep [Nonempty T] (hε : 0 < ε) (A : Arch T d L)
    (hχ : A.χ = rmsNorm ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (s : Fin L → ℕ) (hs : ∀ ℓ, HasBlockStep A dIn dOut ℓ (s ℓ))
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Module.finrank ℝ (Params A dIn dOut)
      ≤ funDim A 0 θ + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, s ℓ) := by
  classical
  -- one regular parameter with a step at every block, from the weights of the blocks
  choose R W hW hn hstep using hs
  obtain ⟨E, hE⟩ : ∃ E : Matrix dIn d ℝ, E.rank = Fintype.card d := by
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hdIn
    refine ⟨(1 : Matrix dIn dIn ℝ).submatrix id f, ?_⟩
    have h1 : ((1 : Matrix dIn dIn ℝ).submatrix id f).submatrix f id = (1 : Matrix d d ℝ) := by
      ext i j
      simp [Matrix.one_apply, f.injective.eq_iff]
    have h2 := Matrix.rank_submatrix_le ((1 : Matrix dIn dIn ℝ).submatrix id f) f id
    rw [h1, Matrix.rank_one] at h2
    exact le_antisymm (Matrix.rank_le_card_width _) h2
  obtain ⟨D, hD⟩ : ∃ D : Matrix d dOut ℝ, D.rank = Fintype.card d := by
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hdOut
    refine ⟨(1 : Matrix dOut dOut ℝ).submatrix f id, ?_⟩
    have h1 : ((1 : Matrix dOut dOut ℝ).submatrix f id).submatrix id f = (1 : Matrix d d ℝ) := by
      ext i j
      simp [Matrix.one_apply, f.injective.eq_iff]
    have h2 := Matrix.rank_submatrix_le ((1 : Matrix dOut dOut ℝ).submatrix f id) id f
    rw [h1, Matrix.rank_one] at h2
    exact le_antisymm (Matrix.rank_le_card_height _) h2
  let θ₀ : Params A dIn dOut := ⟨E, R, W, D⟩
  have hθ₀ : Regular A θ₀ := ⟨hE, hD, hW, hn⟩
  choose V hVs hV using fun ℓ => hstep ℓ θ₀ rfl rfl hθ₀
  have h1 := finrank_le_funDim_of_blockStep hε A hχ hf θ₀ hθ₀ s V hVs hV
  -- generic parameters have at least its functional dimension
  filter_upwards [ae_funDim_ge A 0 hf (by rw [hχ]; exact analyticOnNhd_rmsNorm hε) μ θ₀] with θ h2
  omega

end Skips
