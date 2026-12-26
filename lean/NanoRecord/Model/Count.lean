import NanoRecord.Model.Tangent

/-!
# The number of the tangent directions

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, Step 5,
the count: "The dimensions of these spaces add up to `𝒩`."

* `symCount`: the number `𝒩` of equation (5) of the paper, for general sizes.
* `symCount_record`: it is `204,027` at the sizes of the record.
* `finrank_dirs`: the space `V` of the parameters of all families (`Dirs`) has the dimension `𝒩`;
  `finrank_dirs_record`: at the sizes of the record it is `204,027`.
* `symCountItems`, `symCount_eq_sum`, `symCountItems_record`: the five terms of `𝒩`, for (S1) to
  (S5) in this order, which are `25,248`, `147,085`, `30,976`, `664` and `54` at the sizes of the
  record.
-/

namespace NanoRecord

open Matrix MeasureTheory

variable {P pl hid V NB F cs cg : Type*} [DecidableEq P] [Fintype pl] [DecidableEq pl]

/-- The number `𝒩` of equation (5) of the paper, for `p` pairs of heads (`H = 2p`), `n` planes of
the rotation (`d_R = 2n`, `d_h = 4n`), `h` hidden units of an MLP and `m` hidden features of the
small nets: the five summands are those of (S1), (S2), (S3), (S4), (S5). -/
def symCount (p n h m : ℕ) : ℕ :=
  (4 * p * n + 4 * p * (n + n * (2 * n - 1)) + 3 * p * n)
    + (2 * p * (4 * n) ^ 2 + 2 * p * (1 + 2 * n * (4 * n - 1)) + p + 4)
    + 11 * h + (10 * m + 8 * p) + (42 + 4 * p)

/-- At the sizes of the record, `𝒩 = 204,027`. -/
theorem symCount_record : symCount 3 32 2816 64 = 204027 := by
  norm_num [symCount]

section SkewDim

variable {n : Type*} [Fintype n]

/-- The entries below the diagonal, for a numbering of the entries `n`. -/
private noncomputable def lowerEntries (n : Type*) [Fintype n] :
    skewMat n →ₗ[ℝ] ((Σ j : Fin (Fintype.card n), Fin j) → ℝ) where
  toFun X x := X.1 ((Fintype.equivFin n).symm x.1)
    ((Fintype.equivFin n).symm ⟨x.2, x.2.2.trans x.1.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma lowerEntries_injective : Function.Injective (lowerEntries n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨X, hX⟩ h
  have hskew : ∀ x y, X y x = -X x y := fun x y => congrFun (congrFun hX x) y
  have hlow : ∀ a b, Fintype.equivFin n b < Fintype.equivFin n a → X a b = 0 := by
    intro a b hab
    have h' := congrFun h ⟨Fintype.equivFin n a, ⟨Fintype.equivFin n b, hab⟩⟩
    change X ((Fintype.equivFin n).symm (Fintype.equivFin n a))
      ((Fintype.equivFin n).symm (Fintype.equivFin n b)) = 0 at h'
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
  refine Subtype.ext ?_
  ext a b
  change X a b = 0
  rcases lt_trichotomy (Fintype.equivFin n a) (Fintype.equivFin n b) with hab | hab | hab
  · rw [hskew b a, hlow b a hab, neg_zero]
  · obtain rfl := (Fintype.equivFin n).injective hab
    have := hskew a a
    linarith
  · exact hlow a b hab

private lemma lowerEntries_surjective : Function.Surjective (lowerEntries n) := by
  intro w
  let φ := Fintype.equivFin n
  let X : Matrix n n ℝ := fun x y =>
    if h : φ y < φ x then w ⟨φ x, ⟨φ y, h⟩⟩
    else if h : φ x < φ y then -w ⟨φ y, ⟨φ x, h⟩⟩ else 0
  have hX : Xᵀ = -X := by
    ext a b
    change X b a = -X a b
    rcases lt_trichotomy (φ a) (φ b) with hab | hab | hab
    · simp [X, hab, hab.not_gt]
    · simp [X, hab]
    · simp [X, hab, hab.not_gt]
  refine ⟨⟨X, hX⟩, ?_⟩
  ext ⟨j, i⟩
  have hij : (⟨i, i.2.trans j.2⟩ : Fin (Fintype.card n)) < j := i.2
  change X (φ.symm j) (φ.symm ⟨i, i.2.trans j.2⟩) = w ⟨j, i⟩
  have hcast : ∀ (k : Fin (Fintype.card n)) (h : (i : ℕ) < k), k = j →
      w ⟨k, ⟨i, h⟩⟩ = w ⟨j, i⟩ := by
    rintro k h rfl
    rfl
  simpa [X, hij] using hcast _ _ (φ.apply_symm_apply j)

private lemma skewMat_equiv (n : Type*) [Fintype n] :
    Nonempty (skewMat n ≃ₗ[ℝ] ((Σ j : Fin (Fintype.card n), Fin j) → ℝ)) :=
  ⟨LinearEquiv.ofBijective (lowerEntries n) ⟨lowerEntries_injective, lowerEntries_surjective⟩⟩

private lemma finrank_skewMat (n : Type*) [Fintype n] :
    Module.finrank ℝ (skewMat n) = Fintype.card n * (Fintype.card n - 1) / 2 := by
  obtain ⟨e⟩ := skewMat_equiv n
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range fun i => i, Finset.sum_range_id]

private lemma finite_skewMat (n : Type*) [Fintype n] : Module.Finite ℝ (skewMat n) := by
  obtain ⟨e⟩ := skewMat_equiv n
  exact Module.Finite.equiv e.symm

private lemma finrank_skewMat_rot (pl : Type*) [Fintype pl] :
    Module.finrank ℝ (skewMat (Rot pl)) = Fintype.card pl * (2 * Fintype.card pl - 1) := by
  rw [finrank_skewMat, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm (Fintype.card pl) 2,
    Nat.mul_assoc, Nat.mul_div_cancel_left _ Nat.two_pos]

private lemma finrank_skewMat_wide (pl : Type*) [Fintype pl] :
    Module.finrank ℝ (skewMat (Wide pl)) = 2 * Fintype.card pl * (4 * Fintype.card pl - 1) := by
  rw [finrank_skewMat, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    show 2 * (Fintype.card pl * 2) = 2 * (2 * Fintype.card pl) by ring, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ Nat.two_pos, show 2 * (2 * Fintype.card pl) = 4 * Fintype.card pl by
      ring]

end SkewDim

section Dim

variable {M N : Type*} {_ : AddCommMonoid M} {_ : Module ℝ M} {_ : AddCommMonoid N}
  {_ : Module ℝ N}

/-- `M` has the finite dimension `d`. -/
private def HasDim (M : Type*) [AddCommMonoid M] [Module ℝ M] (d : ℕ) : Prop :=
  Module.Free ℝ M ∧ Module.Finite ℝ M ∧ Module.finrank ℝ M = d

private lemma hasDim_real : HasDim ℝ 1 :=
  ⟨inferInstance, inferInstance, Module.finrank_self ℝ⟩

private lemma hasDim_prod {a b : ℕ} (hM : HasDim M a) (hN : HasDim N b) :
    HasDim (M × N) (a + b) := by
  obtain ⟨_, _, h⟩ := hM
  obtain ⟨_, _, h'⟩ := hN
  exact ⟨inferInstance, inferInstance, by rw [Module.finrank_prod, h, h']⟩

private lemma hasDim_pi (ι : Type*) [Fintype ι] {a : ℕ} (hM : HasDim M a) :
    HasDim (ι → M) (Fintype.card ι * a) := by
  obtain ⟨_, _, h⟩ := hM
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [Module.finrank_pi_fintype, Finset.sum_const, h, Finset.card_univ, smul_eq_mul]

private lemma hasDim_matrix (m n : Type*) [Fintype m] [Fintype n] :
    HasDim (Matrix m n ℝ) (Fintype.card m * (Fintype.card n * 1)) :=
  hasDim_pi m (hasDim_pi n hasDim_real)

private lemma hasDim_rot (pl : Type*) [Fintype pl] :
    HasDim (skewMat (Rot pl)) (Fintype.card pl * (2 * Fintype.card pl - 1)) :=
  ⟨inferInstance, finite_skewMat _, finrank_skewMat_rot pl⟩

private lemma hasDim_wide (pl : Type*) [Fintype pl] :
    HasDim (skewMat (Wide pl)) (2 * Fintype.card pl * (4 * Fintype.card pl - 1)) :=
  ⟨inferInstance, finite_skewMat _, finrank_skewMat_wide pl⟩

private lemma finrank_of_equiv (e : M ≃ N)
    (hadd : ∀ x y, e (x + y) = e x + e y) (hsmul : ∀ (c : ℝ) x, e (c • x) = c • e x) {d : ℕ}
    (hN : HasDim N d) : Module.finrank ℝ M = d :=
  (LinearEquiv.finrank_eq { e with map_add' := hadd, map_smul' := hsmul }).trans hN.2.2

end Dim

omit [DecidableEq P] [DecidableEq pl] in
/-- **Step 5, the count.** The parameter spaces of all families have the total dimension `𝒩`. -/
theorem finrank_dirs [Fintype P] [Fintype hid] [Fintype F] :
    Module.finrank ℝ (Dirs P pl hid F)
      = symCount (Fintype.card P) (Fintype.card pl) (Fintype.card hid) (Fintype.card F) := by
  have hR := hasDim_real
  have hQ := hasDim_pi (Head P) (hasDim_pi pl hR)
  have hQ' := hasDim_pi (Head P) (hasDim_prod (hasDim_pi pl hR) (hasDim_rot pl))
  have hq := hasDim_pi P (hasDim_pi pl hR)
  have hK := hasDim_pi P (hasDim_matrix (Wide pl) (Wide pl))
  have hO := hasDim_pi (Head P) (hasDim_prod hR (hasDim_wide pl))
  have hH := hasDim_pi (Head P) hR
  have hA := hasDim_pi AttLayer hR
  have h := hasDim_prod hQ <| hasDim_prod hQ <| hasDim_prod hQ' <| hasDim_prod hQ' <|
    hasDim_prod hq <| hasDim_prod hq <| hasDim_prod hq <| hasDim_prod hK <| hasDim_prod hK <|
    hasDim_prod hO <| hasDim_prod (hasDim_pi P hR) <| hasDim_prod (hasDim_pi (Fin 3) hR) <|
    hasDim_prod hR <| hasDim_prod (hasDim_pi (Fin 11) (hasDim_pi hid hR)) <|
    hasDim_prod (hasDim_pi (Fin 10) (hasDim_pi F hR)) <|
    hasDim_prod (hasDim_pi (Head P) (hasDim_pi (Fin 4) hR)) <| hasDim_prod hA <|
    hasDim_prod hA <|
    hasDim_prod (hasDim_pi {ℓ : Fin 11 // ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11))} hR) <|
    hasDim_prod hR <| hasDim_prod (hasDim_pi {ℓ : Fin 11 // ℓ ≠ 7 ∧ ℓ ≠ 10} hR) <|
    hasDim_prod hR <| hasDim_prod hH <| hasDim_prod hH <| hasDim_prod hR <| hasDim_prod hR <|
    hasDim_prod hR <| hasDim_prod hR <| hasDim_prod hR <| hasDim_prod hR <| hasDim_prod hR <|
    hasDim_prod hR <| hasDim_prod hR <| hasDim_prod hR hR
  refine (finrank_of_equiv Dirs.equivProd (fun _ _ => rfl) (fun _ _ => rfl) h).trans ?_
  have h6 : Fintype.card {ℓ : Fin 11 // ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11))} = 6 := by
    decide
  have h9 : Fintype.card {ℓ : Fin 11 // ℓ ≠ 7 ∧ ℓ ≠ 10} = 9 := by decide
  have h7 : Fintype.card AttLayer = 7 := by decide
  rw [h6, h9, h7]
  simp only [Fintype.card_prod, Fintype.card_fin, symCount]
  ring

/-- The five terms of `𝒩` in equation (5) of the paper: those of (S1), (S2), (S3), (S4), (S5),
in this order. -/
def symCountItems (p n h m : ℕ) : Fin 5 → ℕ :=
  ![4 * p * n + 4 * p * (n + n * (2 * n - 1)) + 3 * p * n,
    2 * p * (4 * n) ^ 2 + 2 * p * (1 + 2 * n * (4 * n - 1)) + p + 4,
    11 * h, 10 * m + 8 * p, 42 + 4 * p]

/-- `𝒩` is the sum of its five terms. -/
theorem symCount_eq_sum (p n h m : ℕ) : symCount p n h m = ∑ k, symCountItems p n h m k := by
  simp [symCount, symCountItems, Fin.sum_univ_succ]
  ring

/-- At the sizes of the record the five terms are `25,248`, `147,085`, `30,976`, `664`, `54`. -/
theorem symCountItems_record :
    symCountItems 3 32 2816 64 = ![25248, 147085, 30976, 664, 54] := by
  simp [symCountItems]

/-- At the sizes of the record, the parameter spaces of all families have the total dimension
`204,027`. -/
theorem finrank_dirs_record :
    Module.finrank ℝ (Dirs (Fin 3) (Fin 32) (Fin 2816) (Fin 64)) = 204027 := by
  rw [finrank_dirs]
  simpa using symCount_record

end NanoRecord
