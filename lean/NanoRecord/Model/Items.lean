import NanoRecord.Model.IndependenceAE

/-!
# Step 8, last claim: each of the five items alone

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, Step 8:
"So the tangent directions at `θ` of all families span a space of dimension `𝒩`, and those of
each of the five items (S1) to (S5) alone span a space whose dimension is the term of this item
in (5)."

The items have the numbers `0, …, 4` for (S1), …, (S5), as the terms of `symCountItems`
(`Model/Count.lean`).

* `Dirs.only k f`: the parameters `f` of the families with all parameters outside the item `k`
  set to zero; `Dirs.onlyₗ k` is this map as a linear map. The range of `Dirs.onlyₗ k` is the
  product of the parameter spaces of the families of the item `k`.
* `finrank_range_only`: the dimension of this product is the term of the item.
* `finrank_tangent_item`: for `θ ∈ 𝒢` the tangent directions of the item `k` alone span a space
  of the dimension of its term. `ae_finrank_tangent_item`: the same at almost all `θ`.
-/

namespace NanoRecord

open Matrix

variable {P pl hid V NB F cs cg : Type*}

namespace Dirs

/-- The parameters of the families with all parameters outside the item `k` set to zero:
`k = 0` keeps (S1), `k = 1` keeps (S2), `k = 2` keeps (S3), `k = 3` keeps (S4) and `k = 4` keeps
(S5). -/
def only (k : Fin 5) (f : Dirs P pl hid F) : Dirs P pl hid F where
  q1 := if k = 0 then f.q1 else 0
  q8 := if k = 0 then f.q8 else 0
  q3 := if k = 0 then f.q3 else 0
  q10 := if k = 0 then f.q10 else 0
  q0 := if k = 0 then f.q0 else 0
  q2 := if k = 0 then f.q2 else 0
  q5 := if k = 0 then f.q5 else 0
  v0 := if k = 1 then f.v0 else 0
  v5 := if k = 1 then f.v5 else 0
  v3 := if k = 1 then f.v3 else 0
  c2 := if k = 1 then f.c2 else 0
  d := if k = 1 then f.d else 0
  e := if k = 1 then f.e else 0
  u := if k = 2 then f.u else 0
  m := if k = 3 then f.m else 0
  t := if k = 3 then f.t else 0
  g1 := if k = 4 then f.g1 else 0
  g2 := if k = 4 then f.g2 else 0
  g3 := if k = 4 then f.g3 else 0
  g4 := if k = 4 then f.g4 else 0
  g5 := if k = 4 then f.g5 else 0
  g6 := if k = 4 then f.g6 else 0
  g7a := if k = 4 then f.g7a else 0
  g7b := if k = 4 then f.g7b else 0
  g8 := if k = 4 then f.g8 else 0
  g9 := if k = 4 then f.g9 else 0
  g10 := if k = 4 then f.g10 else 0
  g11 := if k = 4 then f.g11 else 0
  g12 := if k = 4 then f.g12 else 0
  g13 := if k = 4 then f.g13 else 0
  g14 := if k = 4 then f.g14 else 0
  g15 := if k = 4 then f.g15 else 0
  g16 := if k = 4 then f.g16 else 0
  g17 := if k = 4 then f.g17 else 0
  g18 := if k = 4 then f.g18 else 0

end Dirs

private lemma ite_add_zero_aux {M : Type*} [AddCommGroup M] (p : Prop) [Decidable p] (a b : M) :
    (if p then a + b else 0) = (if p then a else 0) + if p then b else 0 := by
  split_ifs
  · rfl
  · exact (add_zero 0).symm

private lemma ite_smul_zero_aux {M : Type*} [AddCommGroup M] [Module ℝ M] (p : Prop)
    [Decidable p] (c : ℝ) (a : M) :
    (if p then c • a else 0) = c • if p then a else 0 := by
  split_ifs
  · rfl
  · exact (smul_zero c).symm

/-- Two elements of `Dirs` with equal fields are equal. -/
private lemma dirs_ext {f g : Dirs P pl hid F}
    (hq1 : f.q1 = g.q1) (hq8 : f.q8 = g.q8) (hq3 : f.q3 = g.q3) (hq10 : f.q10 = g.q10)
    (hq0 : f.q0 = g.q0) (hq2 : f.q2 = g.q2) (hq5 : f.q5 = g.q5) (hv0 : f.v0 = g.v0)
    (hv5 : f.v5 = g.v5) (hv3 : f.v3 = g.v3) (hc2 : f.c2 = g.c2) (hd : f.d = g.d) (he : f.e = g.e)
    (hu : f.u = g.u) (hm : f.m = g.m) (ht : f.t = g.t) (hg1 : f.g1 = g.g1) (hg2 : f.g2 = g.g2)
    (hg3 : f.g3 = g.g3) (hg4 : f.g4 = g.g4) (hg5 : f.g5 = g.g5) (hg6 : f.g6 = g.g6)
    (hg7a : f.g7a = g.g7a) (hg7b : f.g7b = g.g7b) (hg8 : f.g8 = g.g8) (hg9 : f.g9 = g.g9)
    (hg10 : f.g10 = g.g10) (hg11 : f.g11 = g.g11) (hg12 : f.g12 = g.g12) (hg13 : f.g13 = g.g13)
    (hg14 : f.g14 = g.g14) (hg15 : f.g15 = g.g15) (hg16 : f.g16 = g.g16) (hg17 : f.g17 = g.g17)
    (hg18 : f.g18 = g.g18) :
    f = g := by
  cases f; cases g
  congr

/-- `Dirs.only k` is linear. -/
theorem isLinearMap_only (k : Fin 5) :
    IsLinearMap ℝ (Dirs.only (P := P) (pl := pl) (hid := hid) (F := F) k) := by
  refine ⟨fun f g => dirs_ext
      (ite_add_zero_aux _ f.q1 g.q1) (ite_add_zero_aux _ f.q8 g.q8) (ite_add_zero_aux _ f.q3 g.q3)
      (ite_add_zero_aux _ f.q10 g.q10) (ite_add_zero_aux _ f.q0 g.q0)
      (ite_add_zero_aux _ f.q2 g.q2) (ite_add_zero_aux _ f.q5 g.q5) (ite_add_zero_aux _ f.v0 g.v0)
      (ite_add_zero_aux _ f.v5 g.v5) (ite_add_zero_aux _ f.v3 g.v3) (ite_add_zero_aux _ f.c2 g.c2)
      (ite_add_zero_aux _ f.d g.d) (ite_add_zero_aux _ f.e g.e) (ite_add_zero_aux _ f.u g.u)
      (ite_add_zero_aux _ f.m g.m) (ite_add_zero_aux _ f.t g.t) (ite_add_zero_aux _ f.g1 g.g1)
      (ite_add_zero_aux _ f.g2 g.g2) (ite_add_zero_aux _ f.g3 g.g3) (ite_add_zero_aux _ f.g4 g.g4)
      (ite_add_zero_aux _ f.g5 g.g5) (ite_add_zero_aux _ f.g6 g.g6)
      (ite_add_zero_aux _ f.g7a g.g7a) (ite_add_zero_aux _ f.g7b g.g7b)
      (ite_add_zero_aux _ f.g8 g.g8) (ite_add_zero_aux _ f.g9 g.g9)
      (ite_add_zero_aux _ f.g10 g.g10) (ite_add_zero_aux _ f.g11 g.g11)
      (ite_add_zero_aux _ f.g12 g.g12) (ite_add_zero_aux _ f.g13 g.g13)
      (ite_add_zero_aux _ f.g14 g.g14) (ite_add_zero_aux _ f.g15 g.g15)
      (ite_add_zero_aux _ f.g16 g.g16) (ite_add_zero_aux _ f.g17 g.g17)
      (ite_add_zero_aux _ f.g18 g.g18),
    fun c f => dirs_ext
      (ite_smul_zero_aux _ c f.q1) (ite_smul_zero_aux _ c f.q8) (ite_smul_zero_aux _ c f.q3)
      (ite_smul_zero_aux _ c f.q10) (ite_smul_zero_aux _ c f.q0) (ite_smul_zero_aux _ c f.q2)
      (ite_smul_zero_aux _ c f.q5) (ite_smul_zero_aux _ c f.v0) (ite_smul_zero_aux _ c f.v5)
      (ite_smul_zero_aux _ c f.v3) (ite_smul_zero_aux _ c f.c2) (ite_smul_zero_aux _ c f.d)
      (ite_smul_zero_aux _ c f.e) (ite_smul_zero_aux _ c f.u) (ite_smul_zero_aux _ c f.m)
      (ite_smul_zero_aux _ c f.t) (ite_smul_zero_aux _ c f.g1) (ite_smul_zero_aux _ c f.g2)
      (ite_smul_zero_aux _ c f.g3) (ite_smul_zero_aux _ c f.g4) (ite_smul_zero_aux _ c f.g5)
      (ite_smul_zero_aux _ c f.g6) (ite_smul_zero_aux _ c f.g7a) (ite_smul_zero_aux _ c f.g7b)
      (ite_smul_zero_aux _ c f.g8) (ite_smul_zero_aux _ c f.g9) (ite_smul_zero_aux _ c f.g10)
      (ite_smul_zero_aux _ c f.g11) (ite_smul_zero_aux _ c f.g12) (ite_smul_zero_aux _ c f.g13)
      (ite_smul_zero_aux _ c f.g14) (ite_smul_zero_aux _ c f.g15) (ite_smul_zero_aux _ c f.g16)
      (ite_smul_zero_aux _ c f.g17) (ite_smul_zero_aux _ c f.g18)⟩

/-- `Dirs.only k` as a linear map. -/
noncomputable def Dirs.onlyₗ (k : Fin 5) : Dirs P pl hid F →ₗ[ℝ] Dirs P pl hid F :=
  (isLinearMap_only k).mk' _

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

/-- The dimension of the range of a linear map `L` that is determined by the values `π (L f)`:
`ι` is a right inverse of `π` on this range. -/
private lemma finrank_range_of {D : Type*} [AddCommGroup D] [Module ℝ D] {d : ℕ}
    (hN : HasDim N d) (L : D →ₗ[ℝ] D) (π : D → N) (ι : N → D)
    (hadd : ∀ x y, π (x + y) = π x + π y) (hsmul : ∀ (c : ℝ) x, π (c • x) = c • π x)
    (h1 : ∀ f, L (ι (π (L f))) = L f) (h2 : ∀ n, π (L (ι n)) = n) :
    Module.finrank ℝ (LinearMap.range L) = d := by
  have e : LinearMap.range L ≃ₗ[ℝ] N :=
    { toFun := fun x => π x.1
      map_add' := fun x y => hadd x.1 y.1
      map_smul' := fun c x => hsmul c x.1
      invFun := fun n => ⟨L (ι n), ι n, rfl⟩
      left_inv := by
        rintro ⟨_, f, rfl⟩
        exact Subtype.ext (h1 f)
      right_inv := h2 }
  exact e.finrank_eq.trans hN.2.2

end Dim

private lemma finrank_range_only_0 [Fintype P] [Fintype pl]
    (p : ℕ) (hp : p = Fintype.card P) (n : ℕ) (hn : n = Fintype.card pl) :
    Module.finrank ℝ (LinearMap.range (Dirs.onlyₗ (P := P) (pl := pl) (hid := hid) (F := F) 0))
      = 4 * p * n + 4 * p * (n + n * (2 * n - 1)) + 3 * p * n := by
  subst hp
  subst hn
  have hR := hasDim_real
  have hQ := hasDim_pi (Head P) (hasDim_pi pl hR)
  have hQ' := hasDim_pi (Head P) (hasDim_prod (hasDim_pi pl hR) (hasDim_rot pl))
  have hq := hasDim_pi P (hasDim_pi pl hR)
  have h := hasDim_prod hQ <| hasDim_prod hQ <| hasDim_prod hQ' <| hasDim_prod hQ' <|
    hasDim_prod hq <| hasDim_prod hq hq
  refine (finrank_range_of h (Dirs.onlyₗ 0)
    (fun f => (f.q1, f.q8, f.q3, f.q10, f.q0, f.q2, f.q5))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

private lemma finrank_range_only_1 [Fintype P] [Fintype pl]
    (p : ℕ) (hp : p = Fintype.card P) (n : ℕ) (hn : n = Fintype.card pl) :
    Module.finrank ℝ (LinearMap.range (Dirs.onlyₗ (P := P) (pl := pl) (hid := hid) (F := F) 1))
      = 2 * p * (4 * n) ^ 2 + 2 * p * (1 + 2 * n * (4 * n - 1)) + p + 4 := by
  subst hp
  subst hn
  have hR := hasDim_real
  have hK := hasDim_pi P (hasDim_matrix (Wide pl) (Wide pl))
  have hO := hasDim_pi (Head P) (hasDim_prod hR (hasDim_wide pl))
  have h := hasDim_prod hK <| hasDim_prod hK <| hasDim_prod hO <| hasDim_prod (hasDim_pi P hR) <|
    hasDim_prod (hasDim_pi (Fin 3) hR) hR
  refine (finrank_range_of h (Dirs.onlyₗ 1)
    (fun f => (f.v0, f.v5, f.v3, f.c2, f.d, f.e))
    (fun x => ⟨0, 0, 0, 0, 0, 0, 0, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

private lemma finrank_range_only_2 [Fintype hid]
    (h : ℕ) (hh : h = Fintype.card hid) :
    Module.finrank ℝ (LinearMap.range (Dirs.onlyₗ (P := P) (pl := pl) (hid := hid) (F := F) 2))
      = 11 * h := by
  subst hh
  have hR := hasDim_real
  have hu := hasDim_pi (Fin 11) (hasDim_pi hid hR)
  refine (finrank_range_of hu (Dirs.onlyₗ 2) (fun f => f.u)
    (fun x => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, x, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)).trans ?_
  simp only [Fintype.card_fin]
  ring

private lemma finrank_range_only_3 [Fintype P] [Fintype F]
    (m : ℕ) (hm : m = Fintype.card F) (p : ℕ) (hp : p = Fintype.card P) :
    Module.finrank ℝ (LinearMap.range (Dirs.onlyₗ (P := P) (pl := pl) (hid := hid) (F := F) 3))
      = 10 * m + 8 * p := by
  subst hm
  subst hp
  have hR := hasDim_real
  have h :=
    hasDim_prod (hasDim_pi (Fin 10) (hasDim_pi F hR)) (hasDim_pi (Head P) (hasDim_pi (Fin 4) hR))
  refine (finrank_range_of h (Dirs.onlyₗ 3)
    (fun f => (f.m, f.t))
    (fun x => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, x.1, x.2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

private lemma finrank_range_only_4 [Fintype P]
    (p : ℕ) (hp : p = Fintype.card P) :
    Module.finrank ℝ (LinearMap.range (Dirs.onlyₗ (P := P) (pl := pl) (hid := hid) (F := F) 4))
      = 42 + 4 * p := by
  subst hp
  have hR := hasDim_real
  have hH := hasDim_pi (Head P) hR
  have hA := hasDim_pi AttLayer hR
  have h := hasDim_prod hA <| hasDim_prod hA <|
    hasDim_prod (hasDim_pi {ℓ : Fin 11 // ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11))} hR) <|
    hasDim_prod hR <| hasDim_prod (hasDim_pi {ℓ : Fin 11 // ℓ ≠ 7 ∧ ℓ ≠ 10} hR) <|
    hasDim_prod hR <| hasDim_prod hH <| hasDim_prod hH <| hasDim_prod hR <| hasDim_prod hR <|
    hasDim_prod hR <| hasDim_prod hR <| hasDim_prod hR <| hasDim_prod hR <| hasDim_prod hR <|
    hasDim_prod hR <| hasDim_prod hR <| hasDim_prod hR hR
  refine (finrank_range_of h (Dirs.onlyₗ 4)
    (fun f => (f.g1, f.g2, f.g3, f.g4, f.g5, f.g6, f.g7a, f.g7b, f.g8, f.g9, f.g10, f.g11, f.g12,
      f.g13, f.g14, f.g15, f.g16, f.g17, f.g18))
    (fun x => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, x.1, x.2.1, x.2.2.1, x.2.2.2.1,
      x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)).trans ?_
  have h6 : Fintype.card {ℓ : Fin 11 // ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11))} = 6 := by
    decide
  have h9 : Fintype.card {ℓ : Fin 11 // ℓ ≠ 7 ∧ ℓ ≠ 10} = 9 := by decide
  have h7 : Fintype.card AttLayer = 7 := by decide
  rw [h6, h9, h7]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Step 5, the dimensions of the five items.** The parameter spaces of the families of the
item `k` have, together, the dimension of the term of this item in equation (5). -/
theorem finrank_range_only [Fintype P] [Fintype pl] [Fintype hid] [Fintype F] (k : Fin 5) :
    Module.finrank ℝ (LinearMap.range (Dirs.onlyₗ (P := P) (pl := pl) (hid := hid) (F := F) k))
      = symCountItems (Fintype.card P) (Fintype.card pl) (Fintype.card hid) (Fintype.card F) k := by
  fin_cases k
  · exact finrank_range_only_0 _ rfl _ rfl
  · exact finrank_range_only_1 _ rfl _ rfl
  · exact finrank_range_only_2 _ rfl
  · exact finrank_range_only_3 _ rfl _ rfl
  · exact finrank_range_only_4 _ rfl

/-- **Step 8, last claim.** For `θ` in `𝒢` the tangent directions at `θ` of the item `k` alone
span a space whose dimension is the term of this item in equation (5). -/
theorem finrank_tangent_item [Fintype P] [DecidableEq P] [Fintype pl] [DecidableEq pl]
    [Fintype hid] [Fintype F] (θ : Params P pl hid V NB F cs cg) (hθ : Generic θ) (k : Fin 5) :
    Module.finrank ℝ ((LinearMap.range (Dirs.onlyₗ (F := F) (hid := hid) k)).map (tangent θ))
      = symCountItems (Fintype.card P) (Fintype.card pl) (Fintype.card hid) (Fintype.card F) k := by
  rw [← finrank_range_only (P := P) (pl := pl) (hid := hid) (F := F) k]
  exact (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective (tangent θ) (tangent_injective θ hθ) _)).symm

/-- **Step 8, last claim, at almost all `θ`.** For almost all `θ` the tangent directions at `θ`
of each of the five items alone span a space whose dimension is the term of this item in
equation (5). -/
theorem ae_finrank_tangent_item [Fintype P] [DecidableEq P] [Fintype pl] [DecidableEq pl]
    [Fintype hid] [Fintype V] [Fintype NB] [Fintype F] [Fintype cs] [Fintype cg] [Nonempty P]
    [Nonempty pl] [Nonempty V] [Nonempty F]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, ∀ k : Fin 5,
      Module.finrank ℝ
          ((LinearMap.range (Dirs.onlyₗ (F := F) (hid := hid) k)).map (tangent (e x)))
        = symCountItems (Fintype.card P) (Fintype.card pl) (Fintype.card hid) (Fintype.card F)
          k := by
  filter_upwards [ae_generic e μ] with x hx k
  exact finrank_tangent_item (e x) hx k

end NanoRecord
