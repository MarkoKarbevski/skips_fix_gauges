import SkipsLean.Imports

/-!
# A null set with finitely many connected pieces on every slice has a null closure

This file replaces the o-minimal fact of Lemma A.23 of the skips paper ("the closure of a definable
set of measure zero has measure zero") by an elementary statement. `S ⊆ ℝ^r` is a null set. Suppose
that one number `K` serves all coordinate slices `{y ∈ S : y_i = c_i for i ∈ I}`: for every set `I`
of coordinates and almost every `c`, the slice is a union of at most `K` connected sets. Then the
closure of `S` has measure zero.

The proof counts the closed cells of a grid of mesh `δ` that meet `S`, in a fixed box. For almost
every position of the grid no vertex of it lies in `S`. In each cell that meets `S` take a point `y`
of `S` with the most coordinates on the grid, and let `I` be the set of these coordinates; it is not
the set of all coordinates. The connected piece of the slice through `y` stays strictly inside the
cell in the other coordinates, since otherwise the cell would contain a point of `S` with more
coordinates on the grid. So the cell is determined by `I`, by the piece, and by the position of the
face that contains `y`. There are `O(δ^{-(r-1)})` such data, the cells have the volume `δ^r`, and
they contain the closure of `S` in the box.
-/

namespace Skips

open MeasureTheory

/-- `S` is a union of at most `K` connected sets (some of them may be empty). -/
def IsUnionOfConnected {X : Type*} [TopologicalSpace X] (K : ℕ) (S : Set X) : Prop :=
  ∃ C : Fin K → Set X, (∀ j, IsPreconnected (C j)) ∧ S = ⋃ j, C j

open Classical in
/-- The integer vector of a face: on `I` the coordinate is the lower or (on `E`) the upper end of
the cell `z`, off `I` it is `0`. -/
private noncomputable def faceVec_slc {r : ℕ} (z : Fin r → ℤ) (I E : Finset (Fin r)) :
    Fin r → ℤ :=
  fun i => if i ∈ I then (if i ∈ E then z i + 1 else z i) else 0

/-- A cell `z` of the grid `a + δ ℤ^r` that meets `S` has a face, given by the set `I` of its fixed
coordinates, in whose relative interior one of the connected pieces of the slice lies. The face is
not a vertex, since no vertex lies in `S`. -/
private lemma exists_piece_slc {r K : ℕ} {S : Set (Fin r → ℝ)} {a : Fin r → ℝ} {δ : ℝ}
    (C : Finset (Fin r) → (Fin r → ℤ) → Fin K → Set (Fin r → ℝ))
    (hC : ∀ I w j, IsPreconnected (C I w j))
    (hCS : ∀ I w, {y | y ∈ S ∧ ∀ i ∈ I, y i = a i + δ * w i} = ⋃ j, C I w j)
    (hvert : ∀ w : Fin r → ℤ, (fun i => a i + δ * w i) ∉ S) (z : Fin r → ℤ)
    (hz : ∃ y ∈ S, ∀ i, a i + δ * z i ≤ y i ∧ y i ≤ a i + δ * (z i + 1)) :
    ∃ (I E : Finset (Fin r)) (j : Fin K), I ≠ Finset.univ ∧
      (C I (faceVec_slc z I E) j).Nonempty ∧
      ∀ p ∈ C I (faceVec_slc z I E) j, ∀ i ∉ I,
        a i + δ * z i < p i ∧ p i < a i + δ * (z i + 1) := by
  classical
  -- `B y` is the set of the coordinates of `y` that lie on the grid
  let B : (Fin r → ℝ) → Finset (Fin r) := fun y =>
    Finset.univ.filter fun i => y i = a i + δ * z i ∨ y i = a i + δ * (z i + 1)
  let Q : Set (Fin r → ℝ) := {y | ∀ i, a i + δ * z i ≤ y i ∧ y i ≤ a i + δ * (z i + 1)}
  -- a point `y` of `S` in the cell with the most coordinates on the grid
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Finset (Fin r) => ∃ y ∈ S, y ∈ Q ∧ B y = I) Finset.card (by
      obtain ⟨y, hyS, hyQ⟩ := hz
      exact ⟨B y, by simpa using ⟨y, hyS, hyQ, rfl⟩⟩)
  obtain ⟨y, hyS, hyQ, hyI⟩ := (Finset.mem_filter.1 hI).2
  have hmemI : ∀ i, i ∈ I ↔ (y i = a i + δ * z i ∨ y i = a i + δ * (z i + 1)) := by
    intro i; rw [← hyI]; simp [B]
  let E : Finset (Fin r) := Finset.univ.filter fun i => y i = a i + δ * (z i + 1)
  -- on `I` the point `y` agrees with the grid point of the face
  have hyw : ∀ i ∈ I, y i = a i + δ * (faceVec_slc z I E i : ℤ) := by
    intro i hi
    by_cases hE : i ∈ E
    · have h1 : faceVec_slc z I E i = z i + 1 := by simp [faceVec_slc, hi, hE]
      rw [h1]; push_cast
      exact (Finset.mem_filter.1 hE).2
    · have h1 : faceVec_slc z I E i = z i := by simp [faceVec_slc, hi, hE]
      rw [h1]
      rcases (hmemI i).1 hi with h | h
      · exact h
      · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩) hE
  have hymem : y ∈ ⋃ j, C I (faceVec_slc z I E) j := by
    rw [← hCS]; exact ⟨hyS, hyw⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hymem
  refine ⟨I, E, j, ?_, ⟨y, hj⟩, ?_⟩
  · -- `y` is not a vertex
    intro hun
    refine hvert (faceVec_slc z I E) ?_
    have h : (fun i => a i + δ * (faceVec_slc z I E i : ℤ)) = y :=
      funext fun i => (hyw i (hun ▸ Finset.mem_univ i)).symm
    rw [h]; exact hyS
  · -- the open set of the points whose free coordinates are inside the cell
    let O : Set (Fin r → ℝ) :=
      ⋂ i, {p | i ∉ I → a i + δ * z i < p i ∧ p i < a i + δ * (z i + 1)}
    have hO : IsOpen O := by
      refine isOpen_iInter_of_finite fun i => ?_
      by_cases hi : i ∈ I
      · simp [hi]
      · have h2 := (isOpen_lt (continuous_const (y := a i + δ * z i))
          (continuous_apply (A := fun _ : Fin r => ℝ) i)).inter
          (isOpen_lt (continuous_apply (A := fun _ : Fin r => ℝ) i)
          (continuous_const (y := a i + δ * (z i + 1))))
        simp only [hi, not_false_eq_true, forall_const]
        exact h2
    have hsub : C I (faceVec_slc z I E) j ⊆ O := by
      refine (hC _ _ _).subset_of_closure_inter_subset hO ⟨y, hj, ?_⟩ ?_
      · refine Set.mem_iInter.2 fun i hi => ?_
        have h := fun h => hi ((hmemI i).2 h)
        exact ⟨lt_of_le_of_ne (hyQ i).1 fun e => h (Or.inl e.symm),
          lt_of_le_of_ne (hyQ i).2 fun e => h (Or.inr e)⟩
      · -- a point `x` of the piece in the closure of `O` has no more coordinates on the grid
        rintro x ⟨hxO, hxC⟩
        have hx : x ∈ {y | y ∈ S ∧ ∀ i ∈ I, y i = a i + δ * (faceVec_slc z I E i : ℤ)} := by
          rw [hCS]; exact Set.mem_iUnion.2 ⟨j, hxC⟩
        have hxy : ∀ i ∈ I, x i = y i := fun i hi => (hx.2 i hi).trans (hyw i hi).symm
        have hxle : ∀ i ∉ I, a i + δ * z i ≤ x i ∧ x i ≤ a i + δ * (z i + 1) := by
          intro i hi
          have hcl : IsClosed {p : Fin r → ℝ | a i + δ * z i ≤ p i ∧ p i ≤ a i + δ * (z i + 1)} :=
            (isClosed_le continuous_const (continuous_apply i)).inter
              (isClosed_le (continuous_apply i) continuous_const)
          refine closure_minimal (fun p hp => ?_) hcl hxO
          have := Set.mem_iInter.1 hp i hi
          exact ⟨this.1.le, this.2.le⟩
        have hxQ : x ∈ Q := by
          intro i
          by_cases hi : i ∈ I
          · rw [hxy i hi]; exact hyQ i
          · exact hxle i hi
        have hIB : I ⊆ B x := by
          intro i hi
          refine Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
          rw [hxy i hi]; exact (hmemI i).1 hi
        have hcard := hmax (B x) (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx.1, hxQ, rfl⟩)
        have hBI : I = B x := Finset.eq_of_subset_of_card_le hIB hcard
        refine Set.mem_iInter.2 fun i hi => ?_
        have h : ¬ (x i = a i + δ * z i ∨ x i = a i + δ * (z i + 1)) := fun h =>
          hi (hBI ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
        exact ⟨lt_of_le_of_ne (hxle i hi).1 fun e => h (Or.inl e.symm),
          lt_of_le_of_ne (hxle i hi).2 fun e => h (Or.inr e)⟩
    intro p hp i hi
    exact Set.mem_iInter.1 (hsub hp) i hi

/-- The cells of the grid `a + δ ℤ^r` that meet `S`, among those with corners in `[-m, m]^r`, are at
most `2^r 2^r K r (2 m + 1)^(r-1)`: the face and the piece of `exists_piece_slc` determine the cell,
and a face that is not a vertex has a free coordinate. -/
private lemma card_cells_le_slc {r K : ℕ} {S : Set (Fin r → ℝ)} {a : Fin r → ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hK : ∀ (I : Finset (Fin r)) (w : Fin r → ℤ),
      IsUnionOfConnected K {y | y ∈ S ∧ ∀ i ∈ I, y i = a i + δ * w i})
    (hvert : ∀ w : Fin r → ℤ, (fun i => a i + δ * w i) ∉ S) (m : ℕ) (Z : Finset (Fin r → ℤ))
    (hZm : ∀ z ∈ Z, ∀ i, -(m : ℤ) ≤ z i ∧ z i + 1 ≤ m)
    (hZ : ∀ z ∈ Z, ∃ y ∈ S, ∀ i, a i + δ * z i ≤ y i ∧ y i ≤ a i + δ * (z i + 1)) :
    Z.card ≤ 2 ^ r * (2 ^ r * (K * (r * (2 * m + 1) ^ (r - 1)))) := by
  classical
  choose C hC hCS using hK
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  have : Nonempty (Fin K) :=
    ⟨(exists_piece_slc C hC hCS hvert z₀ (hZ z₀ hz₀)).choose_spec.choose_spec.choose⟩
  choose! I E j hI hne hin using fun z (hz : z ∈ Z) =>
    exists_piece_slc C hC hCS hvert z (hZ z hz)
  -- the integer vectors in `[-m, m]^r` with a zero coordinate
  let W : Finset (Fin r → ℤ) := Finset.univ.biUnion fun i₀ : Fin r =>
    Fintype.piFinset fun i => if i = i₀ then {0} else Finset.Icc (-(m : ℤ)) m
  have hW : W.card ≤ r * (2 * m + 1) ^ (r - 1) := by
    have h1 : ∀ i₀ : Fin r, (Fintype.piFinset fun i => if i = i₀ then ({0} : Finset ℤ) else
        Finset.Icc (-(m : ℤ)) m).card ≤ (2 * m + 1) ^ (r - 1) := by
      intro i₀
      rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h2 : ∀ i ∈ Finset.univ.erase i₀, (if i = i₀ then ({0} : Finset ℤ) else
          Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
        intro i hi
        rw [ite_eq_right (Finset.ne_of_mem_erase hi), Int.card_Icc]
        omega
      rw [Finset.prod_congr rfl h2]
      simp
    calc W.card ≤ ∑ i₀ : Fin r, _ := Finset.card_biUnion_le
      _ ≤ ∑ _i₀ : Fin r, (2 * m + 1) ^ (r - 1) := Finset.sum_le_sum fun i₀ _ => h1 i₀
      _ = r * (2 * m + 1) ^ (r - 1) := by simp
  let T : Finset (Finset (Fin r) × Finset (Fin r) × Fin K × (Fin r → ℤ)) :=
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ W
  have hT : T.card = 2 ^ r * (2 ^ r * (K * W.card)) := by
    simp [T, Finset.card_product]
  have hle : Z.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn
      (fun z => (I z, E z, j z, faceVec_slc z (I z) (E z))) ?_ ?_
    · -- the vector of the face lies in `W`
      intro z hz
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ I z := by
        by_contra h
        push Not at h
        exact hI z hz (Finset.eq_univ_iff_forall.2 h)
      have hw : faceVec_slc z (I z) (E z) ∈ W := by
        refine Finset.mem_biUnion.2 ⟨i₀, Finset.mem_univ _, Fintype.mem_piFinset.2 fun i => ?_⟩
        have hb := hZm z hz i
        by_cases hi : i = i₀
        · subst hi
          simp [faceVec_slc, hi₀]
        · rw [ite_eq_right hi, Finset.mem_Icc]
          unfold faceVec_slc
          split_ifs <;> constructor <;> omega
      simp [T, hw]
    · -- the face and a point of the piece determine the cell
      intro z hz z' hz' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      funext i
      by_cases hi : i ∈ I z
      · have h5 := congrFun h4 i
        rw [← h1, ← h2] at h5
        unfold faceVec_slc at h5
        split_ifs at h5 <;> omega
      · obtain ⟨p, hp⟩ := hne z hz
        have hp' : p ∈ C (I z') (faceVec_slc z' (I z') (E z')) (j z') := by
          rw [← h4, ← h1, ← h3]; exact hp
        have k1 := hin z hz p hp i hi
        have k2 := hin z' hz' p hp' i (h1 ▸ hi)
        have e1 : (z i : ℝ) < z' i + 1 := by
          have := k1.1.trans k2.2
          exact lt_of_mul_lt_mul_left (by linarith) hδ.le
        have e2 : (z' i : ℝ) < z i + 1 := by
          have := k2.1.trans k1.2
          exact lt_of_mul_lt_mul_left (by linarith) hδ.le
        have e1' : z i < z' i + 1 := by exact_mod_cast e1
        have e2' : z' i < z i + 1 := by exact_mod_cast e2
        omega
  calc Z.card ≤ T.card := hle
    _ = 2 ^ r * (2 ^ r * (K * W.card)) := hT
    _ ≤ _ := by gcongr

/-- For every mesh `δ` there is a translate `a` of the grid in `(0, 1)^r` such that the hypothesis
on the slices holds at every grid point and no grid point lies in `S`. -/
private lemma exists_translate_slc {r K : ℕ} {S : Set (Fin r → ℝ)}
    (hK : ∀ I : Finset (Fin r), ∀ᵐ c : Fin r → ℝ,
      IsUnionOfConnected K {y | y ∈ S ∧ ∀ i ∈ I, y i = c i})
    (hS : volume S = 0) (δ : ℝ) :
    ∃ a : Fin r → ℝ, (∀ i, 0 < a i ∧ a i < 1) ∧
      (∀ (I : Finset (Fin r)) (w : Fin r → ℤ),
        IsUnionOfConnected K {y | y ∈ S ∧ ∀ i ∈ I, y i = a i + δ * w i}) ∧
      ∀ w : Fin r → ℤ, (fun i => a i + δ * w i) ∉ S := by
  have hSae : ∀ᵐ c : Fin r → ℝ, c ∉ S := measure_eq_zero_iff_ae_notMem.1 hS
  have hae : ∀ᵐ a : Fin r → ℝ, ∀ w : Fin r → ℤ,
      (∀ I : Finset (Fin r), IsUnionOfConnected K {y | y ∈ S ∧ ∀ i ∈ I, y i = a i + δ * w i}) ∧
        (fun i => a i + δ * w i) ∉ S := by
    refine ae_all_iff.2 fun w => ?_
    have h := (ae_all_iff.2 hK).and hSae
    exact (measurePreserving_add_right volume
      (fun i => δ * (w i : ℝ))).quasiMeasurePreserving.tendsto_ae.eventually h
  have hopen : IsOpen (Set.pi Set.univ fun _ : Fin r => Set.Ioo (0 : ℝ) 1) :=
    isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  obtain ⟨a, ha1, ha2⟩ := (Measure.dense_of_ae hae).inter_open_nonempty _ hopen
    ⟨fun _ => 1 / 2, fun i _ => by constructor <;> norm_num⟩
  exact ⟨a, fun i => ha1 i (Set.mem_univ i), fun I w => (ha2 w).1 I, fun w => (ha2 w).2⟩

/-- The bound of the volume at mesh `1 / N`: in the open box `(-M, M)^(k+1)` the closure of `S` is
covered by the cells that meet `S`. -/
private lemma volume_closure_box_le_slc {k K : ℕ} {S : Set (Fin (k + 1) → ℝ)}
    (hK : ∀ I : Finset (Fin (k + 1)), ∀ᵐ c : Fin (k + 1) → ℝ,
      IsUnionOfConnected K {y | y ∈ S ∧ ∀ i ∈ I, y i = c i})
    (hS : volume S = 0) (M N : ℕ) (hN : 0 < N) :
    volume (closure S ∩ {y | ∀ i, -(M : ℝ) < y i ∧ y i < M}) ≤ ENNReal.ofReal
      ((2 ^ (k + 1) * (2 ^ (k + 1) * (K * ((k + 1) * (3 * (M + 1)) ^ k)))) * (N : ℝ)⁻¹) := by
  classical
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set δ : ℝ := (N : ℝ)⁻¹ with hδdef
  have hδ : 0 < δ := inv_pos.2 hN'
  have hδN : δ * N = 1 := inv_mul_cancel₀ hN'.ne'
  obtain ⟨a, ha, hKa, hva⟩ := exists_translate_slc hK hS δ
  let m : ℕ := (M + 1) * N
  let Q : (Fin (k + 1) → ℤ) → Set (Fin (k + 1) → ℝ) := fun z =>
    Set.Icc (fun i => a i + δ * z i) (fun i => a i + δ * (z i + 1))
  -- the cells near the box that meet `S`
  let Z : Finset (Fin (k + 1) → ℤ) :=
    (Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) (m - 1)).filter fun z => ∃ y ∈ S, y ∈ Q z
  have hcard : Z.card ≤ 2 ^ (k + 1) * (2 ^ (k + 1) * (K * ((k + 1) * (2 * m + 1) ^ k))) := by
    refine card_cells_le_slc hδ hKa hva m Z (fun z hz i => ?_) fun z hz => ?_
    · have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hz).1 i)
      omega
    · obtain ⟨y, hyS, hy⟩ := (Finset.mem_filter.1 hz).2
      exact ⟨y, hyS, fun i => ⟨hy.1 i, hy.2 i⟩⟩
  -- they cover `S` in the box
  have hcov : S ∩ {y | ∀ i, -(M : ℝ) < y i ∧ y i < M} ⊆ ⋃ z ∈ Z, Q z := by
    rintro y ⟨hyS, hyM⟩
    let z : Fin (k + 1) → ℤ := fun i => ⌊(y i - a i) * N⌋
    have hyQ : y ∈ Q z := by
      constructor <;> intro i
      · have h1 : (z i : ℝ) ≤ (y i - a i) * N := Int.floor_le _
        have h2 : δ * z i ≤ δ * ((y i - a i) * N) := mul_le_mul_of_nonneg_left h1 hδ.le
        have h3 : δ * ((y i - a i) * N) = y i - a i := by linear_combination (y i - a i) * hδN
        show a i + δ * z i ≤ y i
        linarith
      · have h1 : (y i - a i) * N ≤ (z i : ℝ) + 1 := (Int.lt_floor_add_one _).le
        have h2 : δ * ((y i - a i) * N) ≤ δ * (z i + 1) := mul_le_mul_of_nonneg_left h1 hδ.le
        have h3 : δ * ((y i - a i) * N) = y i - a i := by linear_combination (y i - a i) * hδN
        show y i ≤ a i + δ * (z i + 1)
        linarith
    refine Set.mem_iUnion₂.2 ⟨z, Finset.mem_filter.2 ⟨?_, y, hyS, hyQ⟩, hyQ⟩
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have hm : ((m : ℤ) : ℝ) = (M + 1) * N := by simp [m]
    constructor
    · refine Int.le_floor.2 ?_
      rw [Int.cast_neg, hm, ← neg_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [(hyM i).1, (ha i).2]) hN'.le
    · refine Int.le_sub_one_of_lt (Int.floor_lt.2 ?_)
      rw [hm]
      exact mul_lt_mul_of_pos_right (by linarith [(hyM i).2, (ha i).1]) hN'
  -- so they cover the closure of `S` in the box, as finitely many closed sets
  have hbox : IsOpen {y : Fin (k + 1) → ℝ | ∀ i, -(M : ℝ) < y i ∧ y i < M} := by
    have h : IsOpen (Set.pi Set.univ fun _ : Fin (k + 1) => Set.Ioo (-(M : ℝ)) M) :=
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    convert h using 1
    ext y; simp
  have hcov' : closure S ∩ {y | ∀ i, -(M : ℝ) < y i ∧ y i < M} ⊆ ⋃ z ∈ Z, Q z := by
    refine (Set.inter_comm _ _).subset.trans (hbox.inter_closure.trans ?_)
    refine closure_minimal ((Set.inter_comm _ _).subset.trans hcov) ?_
    exact Z.finite_toSet.isClosed_biUnion fun z _ => isClosed_Icc
  have hQ : ∀ z, volume (Q z) = ENNReal.ofReal (δ ^ (k + 1)) := by
    intro z
    rw [Real.volume_Icc_pi]
    have h : ∀ i, a i + δ * ((z i : ℝ) + 1) - (a i + δ * z i) = δ := fun i => by ring
    simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow hδ.le]
  have hcardR : (Z.card : ℝ) ≤
      2 ^ (k + 1) * (2 ^ (k + 1) * (K * ((k + 1) * (3 * (M + 1) * N) ^ k))) := by
    have h1 : (Z.card : ℝ) ≤
        2 ^ (k + 1) * (2 ^ (k + 1) * (K * ((k + 1) * (2 * m + 1) ^ k))) := by
      exact_mod_cast hcard
    have h2 : (2 * (m : ℝ) + 1) ≤ 3 * (M + 1) * N := by
      have h3 : 1 ≤ m := Nat.mul_pos (Nat.succ_pos M) hN
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast h3
      have h5 : (m : ℝ) = (M + 1) * N := by simp [m]
      linarith
    refine h1.trans ?_
    gcongr
  calc volume (closure S ∩ {y | ∀ i, -(M : ℝ) < y i ∧ y i < M})
      ≤ volume (⋃ z ∈ Z, Q z) := measure_mono hcov'
    _ ≤ ∑ z ∈ Z, volume (Q z) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (Z.card * δ ^ (k + 1)) := by
        rw [Finset.sum_congr rfl fun z _ => hQ z, Finset.sum_const, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        refine (mul_le_mul_of_nonneg_right hcardR (pow_nonneg hδ.le _)).trans (le_of_eq ?_)
        have h : (3 * ((M : ℝ) + 1) * N) ^ k * δ ^ (k + 1) = (3 * (M + 1)) ^ k * δ := by
          rw [mul_pow, pow_succ]
          have h1 : (N : ℝ) ^ k * δ ^ k = 1 := by
            rw [← mul_pow, mul_comm (N : ℝ), hδN, one_pow]
          linear_combination (3 * ((M : ℝ) + 1)) ^ k * δ * h1
        linear_combination (2 ^ (k + 1) * (2 ^ (k + 1) * ((K : ℝ) * (k + 1)))) * h

/-- **A null set whose coordinate slices are, for almost every position of the slice, unions of at
most `K` connected sets has a null closure.** -/
theorem volume_closure_eq_zero_of_slices {r : ℕ} {S : Set (Fin r → ℝ)} (K : ℕ)
    (hK : ∀ I : Finset (Fin r), ∀ᵐ c : Fin r → ℝ,
      IsUnionOfConnected K {y | y ∈ S ∧ ∀ i ∈ I, y i = c i})
    (hS : volume S = 0) : volume (closure S) = 0 := by
  rcases r with _ | k
  · -- in dimension `0` a null set is empty
    have h : S = ∅ := by
      by_contra hne
      obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hne
      have hu : S = Set.univ := Set.eq_univ_of_forall fun x => Subsingleton.elim y x ▸ hy
      rw [hu] at hS
      simp [volume_pi] at hS
    simp [h]
  -- it is enough to treat every box `(-M, M)^(k+1)`
  have hun : closure S ⊆ ⋃ M : ℕ, closure S ∩ {y | ∀ i, -(M : ℝ) < y i ∧ y i < M} := by
    intro y hy
    obtain ⟨M, hM⟩ := exists_nat_gt ‖y‖
    refine Set.mem_iUnion.2 ⟨M, hy, fun i => ?_⟩
    exact abs_lt.1 ((Real.norm_eq_abs (y i) ▸ norm_le_pi_norm y i).trans_lt hM)
  refine measure_mono_null hun (measure_iUnion_null fun M => ?_)
  -- the bound at mesh `1 / N` tends to `0`
  have hlim : Filter.Tendsto (fun N : ℕ => ENNReal.ofReal
      ((2 ^ (k + 1) * (2 ^ (k + 1) * (K * ((k + 1) * (3 * (M + 1)) ^ k)))) * (N : ℝ)⁻¹))
      Filter.atTop (nhds 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      ((2 : ℝ) ^ (k + 1) * (2 ^ (k + 1) * (K * ((k + 1) * (3 * (M + 1)) ^ k)))))
    simpa using h
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [Filter.eventually_gt_atTop 0] with N hN
  exact volume_closure_box_le_slc hK hS M N hN

end Skips
