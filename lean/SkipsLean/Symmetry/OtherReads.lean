import SkipsLean.Symmetry.ChangeOfBasis
import SkipsLean.Network.Biases
import SkipsLean.Basic.RMSNorm

/-!
# Changes of basis for other reads: a tied readout, BatchNorm, maps that act on each channel

Paper (extended abstract): Appendix B.

* "Networks whose normalization is removed": "If the readout is tied to the embedding, `D = Eᵀ`, the
  changes of basis have to keep it so: `G_L⁻¹ Eᵀ = (E G_0)ᵀ`, which for `E` of rank `d_model` means
  `G_0ᵀ G_L = I`. In a residual network `G_0 = G_L`, so the one change of basis is orthogonal also
  without normalization. Without skips, `L` of the `L+1` changes of basis are left." `tied_iff`,
  `tied_iff_orthogonal`, `bijective_tied_families`.
* "BatchNorm": "At inference, BatchNorm is a fixed affine map of every coordinate, which folds into
  the read that follows and its bias. A network with BatchNorm in the place of RMSNorm is then a
  network without normalization and with biases". `evalAffine`, `exists_evalB_eq_evalAffine`, and
  `exists_evalB_eq_of_affine` for one affine map in all places.
* "Convolutional networks": "A change of basis is redundant only if that map can undo it. A full
  matrix undoes every invertible matrix, which gives `d²` dimensions. A map that acts on each
  channel separately, such as a ReLU or a depthwise convolution, undoes only rescalings and
  permutations of the channels, which gives `d`." `relu_commutes_iff`, `depthwise_commutes_iff`;
  `depthwise_undoes_iff` is the case in which the channels keep their order.
-/

namespace Skips

open Matrix

variable {T d dIn dOut : Type*} [Fintype d] [DecidableEq d] [Fintype dIn]

/-! ### A readout tied to the embedding -/

/-- **A tied readout stays tied** under the changes of basis `G_0` at `h_0` and `G_L` at `h_L` if
and only if `G_0ᵀ G_L = I`, for `E` of rank `d`. Here `G₁` is `G_L`. -/
theorem tied_iff {E : Matrix dIn d ℝ} (hE : E.rank = Fintype.card d) {G₀ G₁ : Matrix d d ℝ}
    (hG₁ : IsUnit G₁.det) : G₁⁻¹ * Eᵀ = (E * G₀)ᵀ ↔ G₀ᵀ * G₁ = 1 := by
  -- `E` has a left inverse `B`, since its rank is the number of its columns
  obtain ⟨B, hB⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.1
    (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
  have hB' : Eᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, hB, Matrix.transpose_one]
  rw [Matrix.transpose_mul]
  constructor
  · intro h
    -- cancel `Eᵀ` on the right: `G_L⁻¹ = G_0ᵀ`
    have h1 : G₁⁻¹ = G₀ᵀ := by
      have h2 := congrArg (fun X => X * Bᵀ) h
      simpa only [Matrix.mul_assoc, hB', Matrix.mul_one] using h2
    rw [← h1, Matrix.nonsing_inv_mul _ hG₁]
  · intro h
    rw [Matrix.inv_eq_left_inv h]

/-- **With identity skips and a tied readout** the one change of basis is orthogonal. -/
theorem tied_iff_orthogonal {E : Matrix dIn d ℝ} (hE : E.rank = Fintype.card d) {G : Matrix d d ℝ}
    (hG : IsUnit G.det) : G⁻¹ * Eᵀ = (E * G)ᵀ ↔ G ∈ Matrix.orthogonalGroup d ℝ := by
  rw [tied_iff hE hG, Matrix.mem_orthogonalGroup_iff']

omit [Fintype dIn] in
/-- **Without skips and with a tied readout `L` of the `L + 1` changes of basis are left,** for
`L ≥ 1` blocks, here `L + 1` of them: the families `G_0, …, G_{L+1}` with `G_0ᵀ G_{L+1} = I` are
given by any invertible `G_0, …, G_L`. -/
theorem bijective_tied_families (L : ℕ) : Function.Bijective
    fun G : {G : Fin (L + 2) → GL d ℝ //
        (G 0 : Matrix d d ℝ)ᵀ * (G (Fin.last (L + 1)) : Matrix d d ℝ) = 1} =>
      fun ℓ : Fin (L + 1) => G.1 ℓ.castSucc := by
  constructor
  · intro G G' h
    have h0 : ∀ ℓ : Fin (L + 1), G.1 ℓ.castSucc = G'.1 ℓ.castSucc := fun ℓ => congrFun h ℓ
    refine Subtype.ext (funext fun j => ?_)
    induction j using Fin.lastCases with
    | cast ℓ => exact h0 ℓ
    | last =>
      -- `G_0ᵀ` has one right inverse
      have h1 := G.2
      have h2 := G'.2
      have h3 : G.1 0 = G'.1 0 := h0 0
      rw [← h3] at h2
      refine Units.ext ?_
      calc (G.1 (Fin.last (L + 1)) : Matrix d d ℝ)
          = (G.1 (Fin.last (L + 1)) : Matrix d d ℝ)
            * ((G.1 0 : Matrix d d ℝ)ᵀ * (G'.1 (Fin.last (L + 1)) : Matrix d d ℝ)) := by
            rw [h2, Matrix.mul_one]
        _ = (G'.1 (Fin.last (L + 1)) : Matrix d d ℝ) := by
            rw [← Matrix.mul_assoc, mul_eq_one_comm.1 h1, Matrix.one_mul]
  · intro G
    -- the last matrix is `(G_0⁻¹)ᵀ`
    let N : GL d ℝ := ⟨(↑(G 0)⁻¹ : Matrix d d ℝ)ᵀ, (G 0 : Matrix d d ℝ)ᵀ,
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
    refine ⟨⟨Fin.snoc (α := fun _ => GL d ℝ) G N, ?_⟩, ?_⟩
    · have h1 : Fin.snoc (α := fun _ => GL d ℝ) G N 0 = G 0 :=
        Fin.snoc_castSucc (α := fun _ => GL d ℝ) N G 0
      have h2 : Fin.snoc (α := fun _ => GL d ℝ) G N (Fin.last (L + 1)) = N :=
        Fin.snoc_last (α := fun _ => GL d ℝ) N G
      rw [h1, h2]
      show (G 0 : Matrix d d ℝ)ᵀ * (↑(G 0)⁻¹ : Matrix d d ℝ)ᵀ = 1
      rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    · funext ℓ
      exact Fin.snoc_castSucc (α := fun _ => GL d ℝ) N G ℓ

/-! ### BatchNorm at inference -/

omit [Fintype dIn] in
/-- Helper: the affine map `h ↦ h diag(a) + 1 b` before a weight `W` with the bias `c` folds into
the weight `diag(a) W` with the bias `b W + c`. -/
private theorem affine_fold_otr {n : Type*} (a b : d → ℝ) (h : Matrix T d ℝ) (W : Matrix d n ℝ)
    (c : n → ℝ) : h * (Matrix.diagonal a * W) + (Matrix.of fun _ => b ᵥ* W + c)
      = (h * Matrix.diagonal a + Matrix.of fun _ => b) * W + Matrix.of fun _ => c := by
  rw [Matrix.add_mul, Matrix.mul_assoc, add_assoc]
  rfl

/-- **A fixed affine map of every coordinate in the place of the normalization folds into the reads
and their biases:** the network with `χ(h) = h diag(a) + 1 b`, the weights `θ` and the biases `β`
computes the function of a network without normalization with the same embedding, writes and biases
of these, whose reads and readout are multiplied by `diag(a)` on the left. -/
theorem exists_evalB_eq_of_affine {L : ℕ} (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (a b : d → ℝ)
    (θ : Params { A with χ := fun h => h * Matrix.diagonal a + Matrix.of fun _ => b } dIn dOut)
    (β : Biases { A with χ := fun h => h * Matrix.diagonal a + Matrix.of fun _ => b } dOut) :
    ∃ (θ' : Params { A with χ := id } dIn dOut) (β' : Biases { A with χ := id } dOut),
      θ'.E = θ.E ∧ (∀ ℓ, θ'.read ℓ = Matrix.diagonal a * θ.read ℓ) ∧
      (∀ ℓ, θ'.write ℓ = θ.write ℓ) ∧ θ'.D = Matrix.diagonal a * θ.D ∧
      β'.E = β.E ∧ (∀ ℓ, β'.write ℓ = β.write ℓ) ∧
      ∀ x, evalB { A with χ := id } S θ' β' x
        = evalB { A with χ := fun h => h * Matrix.diagonal a + Matrix.of fun _ => b } S θ β x := by
  let θ' : Params { A with χ := id } dIn dOut :=
    ⟨θ.E, fun ℓ => Matrix.diagonal a * θ.read ℓ, θ.write, Matrix.diagonal a * θ.D⟩
  let β' : Biases { A with χ := id } dOut :=
    ⟨β.E, fun ℓ => b ᵥ* θ.read ℓ + β.read ℓ, β.write, b ᵥ* θ.D + β.D⟩
  refine ⟨θ', β', rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, fun x => ?_⟩
  -- the hidden states of the two networks agree
  have hh : ∀ k, hiddenB { A with χ := id } S θ' β' x k
      = hiddenB { A with χ := fun h => h * Matrix.diagonal a + Matrix.of fun _ => b }
          S θ β x k := by
    intro k
    induction k using Fin.induction with
    | zero => rw [hiddenB_zero, hiddenB_zero]
    | succ ℓ ih =>
      rw [hiddenB_succ, hiddenB_succ, ih]
      have h1 := affine_fold_otr a b (hiddenB { A with
        χ := fun h => h * Matrix.diagonal a + Matrix.of fun _ => b } S θ β x ℓ.castSucc)
        (θ.read ℓ) (β.read ℓ)
      exact congrArg (fun X => _ + (A.f ℓ X * θ.write ℓ + Matrix.of fun _ => β.write ℓ)) h1
  rw [evalB, evalB, hh]
  exact affine_fold_otr a b _ θ.D β.D

/-- **The hidden states of a network whose normalizations are fixed affine maps,** one for every
hidden state: the reads of `h_ℓ` see `h_ℓ diag(a_ℓ) + 1 b_ℓ`, as after BatchNorm at inference. -/
def hiddenAffine {L : ℕ} (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (a b : Fin (L + 1) → d → ℝ)
    (θ : Params A dIn dOut) (β : Biases A dOut) (x : Matrix T dIn ℝ) :
    Fin (L + 1) → Matrix T d ℝ :=
  Fin.induction (motive := fun _ => Matrix T d ℝ) (x * θ.E + Matrix.of fun _ => β.E)
    (fun ℓ h => h * S ℓ
      + (A.f ℓ ((h * Matrix.diagonal (a ℓ.castSucc) + Matrix.of fun _ => b ℓ.castSucc) * θ.read ℓ
          + Matrix.of fun _ => β.read ℓ) * θ.write ℓ + Matrix.of fun _ => β.write ℓ))

/-- The function of this network; the readout sees `h_L diag(a_L) + 1 b_L`. -/
def evalAffine {L : ℕ} (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (a b : Fin (L + 1) → d → ℝ)
    (θ : Params A dIn dOut) (β : Biases A dOut) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  (hiddenAffine A S a b θ β x (Fin.last L) * Matrix.diagonal (a (Fin.last L))
    + Matrix.of fun _ => b (Fin.last L)) * θ.D + Matrix.of fun _ => β.D

/-- **BatchNorm at inference folds into the reads and their biases:** a network with one fixed
affine map of every coordinate at every hidden state computes the function of a network without
normalization and with biases, with the same embedding and writes. -/
theorem exists_evalB_eq_evalAffine {L : ℕ} (A : Arch T d L) (hA : A.χ = id)
    (S : Fin L → Matrix d d ℝ) (a b : Fin (L + 1) → d → ℝ) (θ : Params A dIn dOut)
    (β : Biases A dOut) :
    ∃ (θ' : Params A dIn dOut) (β' : Biases A dOut),
      θ'.E = θ.E ∧ (∀ ℓ, θ'.read ℓ = Matrix.diagonal (a ℓ.castSucc) * θ.read ℓ) ∧
      (∀ ℓ, θ'.write ℓ = θ.write ℓ) ∧ θ'.D = Matrix.diagonal (a (Fin.last L)) * θ.D ∧
      β'.E = β.E ∧ (∀ ℓ, β'.write ℓ = β.write ℓ) ∧
      ∀ x, evalB A S θ' β' x = evalAffine A S a b θ β x := by
  let θ' : Params A dIn dOut :=
    ⟨θ.E, fun ℓ => Matrix.diagonal (a ℓ.castSucc) * θ.read ℓ, θ.write,
      Matrix.diagonal (a (Fin.last L)) * θ.D⟩
  let β' : Biases A dOut :=
    ⟨β.E, fun ℓ => b ℓ.castSucc ᵥ* θ.read ℓ + β.read ℓ, β.write, b (Fin.last L) ᵥ* θ.D + β.D⟩
  refine ⟨θ', β', rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, fun x => ?_⟩
  -- the hidden states of the two networks agree
  have hh : ∀ k, hiddenB A S θ' β' x k = hiddenAffine A S a b θ β x k := by
    intro k
    induction k using Fin.induction with
    | zero => rw [hiddenB_zero]; rfl
    | succ ℓ ih =>
      rw [hiddenB_succ, ih, hA]
      have h1 := affine_fold_otr (a ℓ.castSucc) (b ℓ.castSucc)
        (hiddenAffine A S a b θ β x ℓ.castSucc) (θ.read ℓ) (β.read ℓ)
      exact congrArg (fun X => _ + (A.f ℓ X * θ.write ℓ + Matrix.of fun _ => β.write ℓ)) h1
  rw [evalB, hh, hA]
  exact affine_fold_otr (a (Fin.last L)) (b (Fin.last L)) _ θ.D β.D

/-! ### Maps that act on each channel -/

/-- **A ReLU undoes only a positive rescaling of each channel, up to the order of the channels:**
an invertible `G` has a matrix `M` with `relu(h G) = relu(h) M` for all rows `h` if and only if
every row and every column of `G` has exactly one nonzero entry, and this entry is positive. -/
theorem relu_commutes_iff {G : Matrix d d ℝ} (hG : IsUnit G.det) :
    (∃ M : Matrix d d ℝ, ∀ h : d → ℝ, (fun j => max ((h ᵥ* G) j) 0) = (fun i => max (h i) 0) ᵥ* M) ↔
      ∃ (π : Equiv.Perm d) (c : d → ℝ), (∀ i, 0 < c i) ∧
        G = Matrix.of fun i j => if j = π i then c i else 0 := by
  constructor
  · rintro ⟨M, hM⟩
    -- the rows `e_i` and `-e_i` give `G ≥ 0` and `M = G`
    have h0 : ∀ i j, 0 ≤ G i j := by
      intro i j
      have h1 := congrFun (hM (-Pi.single i 1)) j
      have h2 : (fun k => max ((-Pi.single i 1 : d → ℝ) k) 0) = 0 := by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      rw [h2, Matrix.zero_vecMul, Matrix.neg_vecMul, Matrix.single_one_vecMul] at h1
      have h3 : max (-G i j) 0 = 0 := h1
      have h4 := le_max_left (-G i j) 0
      linarith
    have hpos : ∀ i, (fun k => max ((Pi.single i 1 : d → ℝ) k) 0) = Pi.single i 1 := by
      intro i
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    have hMG : ∀ i j, M i j = G i j := by
      intro i j
      have h1 := congrFun (hM (Pi.single i 1)) j
      rw [hpos, Matrix.single_one_vecMul, Matrix.single_one_vecMul] at h1
      have h2 : max (G i j) 0 = M i j := h1
      rw [← h2, max_eq_left (h0 i j)]
    -- the row `e_i - e_k` shows that a column has at most one nonzero entry
    have huniq : ∀ i k j, G i j ≠ 0 → G k j ≠ 0 → i = k := by
      intro i k j hi hk
      by_contra hik
      have h1 := congrFun (hM (Pi.single i 1 - Pi.single k 1)) j
      have h2 : (fun l => max ((Pi.single i 1 - Pi.single k 1 : d → ℝ) l) 0)
          = Pi.single i 1 := by
        funext l
        by_cases hl : l = i
        · subst hl; simp [hik]
        · by_cases hl' : l = k
          · subst hl'; simp [hl]
          · simp [hl, hl']
      rw [h2, Matrix.sub_vecMul, Matrix.single_one_vecMul, Matrix.single_one_vecMul,
        Matrix.single_one_vecMul] at h1
      have h3 : max (G i j - G k j) 0 = M i j := h1
      rw [hMG] at h3
      have hi' := lt_of_le_of_ne (h0 i j) (Ne.symm hi)
      have hk' := lt_of_le_of_ne (h0 k j) (Ne.symm hk)
      rcases max_cases (G i j - G k j) 0 with h | h <;> linarith [h.1]
    -- `G` is invertible: no column and no row vanishes
    have hcol : ∀ j, ∃ i, G i j ≠ 0 := by
      intro j
      by_contra h
      push Not at h
      exact hG.ne_zero (Matrix.det_eq_zero_of_column_eq_zero j h)
    have hrow : ∀ i, ∃ j, G i j ≠ 0 := by
      intro i
      by_contra h
      push Not at h
      exact hG.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i h)
    -- the row of the nonzero entry of a column is a bijection
    choose s hs using hcol
    have hsurj : Function.Surjective s := fun i => by
      obtain ⟨j, hj⟩ := hrow i
      exact ⟨j, huniq _ _ j (hs j) hj⟩
    let e : Equiv.Perm d := Equiv.ofBijective s (Finite.surjective_iff_bijective.1 hsurj)
    have he : ∀ i, s (e.symm i) = i := fun i => e.apply_symm_apply i
    refine ⟨e.symm, fun i => G i (e.symm i), fun i => ?_, ?_⟩
    · have h1 := hs (e.symm i)
      rw [he] at h1
      exact lt_of_le_of_ne (h0 _ _) (Ne.symm h1)
    · ext i j
      rw [Matrix.of_apply]
      split_ifs with h
      · rw [h]
      · by_contra hne
        refine h ?_
        have h1 : s j = i := huniq _ _ j (hs j) hne
        rw [← h1]
        exact (e.symm_apply_apply j).symm
  · rintro ⟨π, c, hc, rfl⟩
    refine ⟨Matrix.of fun i j => if j = π i then c i else 0, fun h => ?_⟩
    -- channel `j` of `h G` is `c_i h_i` with `π i = j`
    have hv : ∀ (v : d → ℝ) (j : d),
        (v ᵥ* Matrix.of fun i j => if j = π i then c i else 0) j
          = v (π.symm j) * c (π.symm j) := by
      intro v j
      show ∑ i, v i * (if j = π i then c i else 0) = _
      rw [Finset.sum_eq_single (π.symm j)]
      · simp
      · intro i _ hi
        have : j ≠ π i := fun h => hi (by rw [h, Equiv.symm_apply_apply])
        simp [this]
      · simp
    funext j
    rw [hv]
    simp only [hv]
    rw [max_mul_of_nonneg _ _ (hc _).le, zero_mul]

/-- **A depthwise convolution undoes only a rescaling of each channel.** At two positions a
depthwise kernel sends the rows `(h, h')` to `h diag(k) + h' diag(k')`. If no entry of `k`
vanishes, some depthwise kernel `(m, m')` undoes the invertible change of basis `G`, that is, sends
`(h G, h' G)` to the same row for all `h`, `h'`, if and only if `G` is diagonal. -/
theorem depthwise_undoes_iff {k k' : d → ℝ} (hk : ∀ i, k i ≠ 0) {G : Matrix d d ℝ}
    (hG : IsUnit G.det) :
    (∃ m m' : d → ℝ, ∀ h h' : d → ℝ,
        (h ᵥ* G) ᵥ* Matrix.diagonal m + (h' ᵥ* G) ᵥ* Matrix.diagonal m'
          = h ᵥ* Matrix.diagonal k + h' ᵥ* Matrix.diagonal k') ↔
      ∀ i j, i ≠ j → G i j = 0 := by
  constructor
  · rintro ⟨m, m', h⟩ i j hij
    -- `h' = 0` and `h = e_i` give `G diag(m) = diag(k)`
    have key : ∀ i j, G i j * m j = Matrix.diagonal k i j := by
      intro i j
      have h1 := congrFun (h (Pi.single i 1) 0) j
      rw [Matrix.zero_vecMul, Matrix.zero_vecMul, Matrix.zero_vecMul, add_zero, add_zero,
        Matrix.single_one_vecMul, Matrix.single_one_vecMul, Matrix.vecMul_diagonal] at h1
      exact h1
    -- so no `m_j` vanishes
    have hm : m j ≠ 0 := by
      intro h0
      have h1 := key j j
      rw [h0, mul_zero, Matrix.diagonal_apply_eq] at h1
      exact hk j h1.symm
    have h1 := key i j
    rw [Matrix.diagonal_apply_ne _ hij] at h1
    exact (mul_eq_zero.1 h1).resolve_right hm
  · intro h
    -- a diagonal `G` is undone by `k / G_ii` and `k' / G_ii`
    have hD : G = Matrix.diagonal fun i => G i i := by
      ext i j
      by_cases hij : i = j
      · subst hij; rw [Matrix.diagonal_apply_eq]
      · rw [Matrix.diagonal_apply_ne _ hij, h i j hij]
    have hne : ∀ i, G i i ≠ 0 := by
      intro i hi
      refine hG.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_)
      by_cases hij : i = j
      · subst hij; exact hi
      · exact h i j hij
    have hv : ∀ (v : d → ℝ) (j : d), (v ᵥ* G) j = v j * G j j := by
      intro v j
      rw [hD, Matrix.vecMul_diagonal, Matrix.diagonal_apply_eq]
    refine ⟨fun i => k i / G i i, fun i => k' i / G i i, fun v v' => ?_⟩
    funext j
    simp only [Pi.add_apply, Matrix.vecMul_diagonal, hv]
    have := hne j
    field_simp

/-- Helper: an invertible matrix with at most one nonzero entry in every column is a permutation
matrix times nonzero numbers. -/
private theorem exists_perm_of_unique_otr {G : Matrix d d ℝ} (hG : IsUnit G.det)
    (huniq : ∀ i k j, G i j ≠ 0 → G k j ≠ 0 → i = k) :
    ∃ (π : Equiv.Perm d) (c : d → ℝ), (∀ i, c i ≠ 0) ∧
      G = Matrix.of fun i j => if j = π i then c i else 0 := by
  -- no column and no row vanishes
  have hcol : ∀ j, ∃ i, G i j ≠ 0 := by
    intro j
    by_contra h
    push Not at h
    exact hG.ne_zero (Matrix.det_eq_zero_of_column_eq_zero j h)
  have hrow : ∀ i, ∃ j, G i j ≠ 0 := by
    intro i
    by_contra h
    push Not at h
    exact hG.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i h)
  -- the row of the nonzero entry of a column is a bijection
  choose s hs using hcol
  have hsurj : Function.Surjective s := fun i => by
    obtain ⟨j, hj⟩ := hrow i
    exact ⟨j, huniq _ _ j (hs j) hj⟩
  let e : Equiv.Perm d := Equiv.ofBijective s (Finite.surjective_iff_bijective.1 hsurj)
  have he : ∀ i, s (e.symm i) = i := fun i => e.apply_symm_apply i
  refine ⟨e.symm, fun i => G i (e.symm i), fun i => ?_, ?_⟩
  · have h1 := hs (e.symm i)
    rwa [he] at h1
  · ext i j
    rw [Matrix.of_apply]
    split_ifs with h
    · rw [h]
    · by_contra hne
      refine h ?_
      have h1 : s j = i := huniq _ _ j (hs j) hne
      rw [← h1]
      exact (e.symm_apply_apply j).symm

/-- **A depthwise convolution undoes only rescalings and permutations of the channels.** At two
positions a depthwise kernel sends the rows `(h, h')` to `h diag(k) + h' diag(k')`. Let no entry of
`k` vanish and let the quotients `k'_i / k_i` be different. For an invertible change of basis `G`
there are a depthwise kernel `(m, m')` and an invertible matrix `M`, which the matrix after the
convolution can absorb, with `(h G) diag(m) + (h' G) diag(m') = (h diag(k) + h' diag(k')) M` for all
`h`, `h'`, if and only if every row and every column of `G` has exactly one nonzero entry. -/
theorem depthwise_commutes_iff {k k' : d → ℝ} (hk : ∀ i, k i ≠ 0)
    (hkk : Function.Injective fun i => k' i / k i) {G : Matrix d d ℝ} (hG : IsUnit G.det) :
    (∃ (m m' : d → ℝ) (M : Matrix d d ℝ), IsUnit M.det ∧ ∀ h h' : d → ℝ,
        (h ᵥ* G) ᵥ* Matrix.diagonal m + (h' ᵥ* G) ᵥ* Matrix.diagonal m'
          = (h ᵥ* Matrix.diagonal k + h' ᵥ* Matrix.diagonal k') ᵥ* M) ↔
      ∃ (π : Equiv.Perm d) (c : d → ℝ), (∀ i, c i ≠ 0) ∧
        G = Matrix.of fun i j => if j = π i then c i else 0 := by
  constructor
  · rintro ⟨m, m', M, hM, h⟩
    -- `h' = 0` gives `G diag(m) = diag(k) M`, and `h = 0` gives `G diag(m') = diag(k') M`
    have key : ∀ i j, G i j * m j = k i * M i j := by
      intro i j
      have h1 := congrFun (h (Pi.single i 1) 0) j
      rw [Matrix.zero_vecMul, Matrix.zero_vecMul, Matrix.zero_vecMul, add_zero, add_zero,
        Matrix.vecMul_vecMul _ (Matrix.diagonal k) M, Matrix.single_one_vecMul,
        Matrix.single_one_vecMul, Matrix.vecMul_diagonal] at h1
      exact h1.trans (Matrix.diagonal_mul k M i j)
    have key' : ∀ i j, G i j * m' j = k' i * M i j := by
      intro i j
      have h1 := congrFun (h 0 (Pi.single i 1)) j
      rw [Matrix.zero_vecMul, Matrix.zero_vecMul, Matrix.zero_vecMul, zero_add, zero_add,
        Matrix.vecMul_vecMul _ (Matrix.diagonal k') M, Matrix.single_one_vecMul,
        Matrix.single_one_vecMul, Matrix.vecMul_diagonal] at h1
      exact h1.trans (Matrix.diagonal_mul k' M i j)
    -- no `m_j` vanishes: else the column `j` of the invertible `M` vanishes
    have hm : ∀ j, m j ≠ 0 := by
      intro j h0
      refine hM.ne_zero (Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_)
      have h1 := key i j
      rw [h0, mul_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (hk i)
    -- a nonzero entry `G_ij` forces `k'_i / k_i = m'_j / m_j`
    have hq : ∀ i j, G i j ≠ 0 → k' i / k i = m' j / m j := by
      intro i j hij
      rw [div_eq_div_iff (hk i) (hm j)]
      refine mul_left_cancel₀ hij ?_
      linear_combination k' i * key i j - k i * key' i j
    -- the quotients are different, so every column has at most one nonzero entry
    exact exists_perm_of_unique_otr hG fun i l j hi hl => hkk ((hq i j hi).trans (hq l j hl).symm)
  · rintro ⟨π, c, -, hGc⟩
    -- the kernel follows the channels, `m_{π i} = k_i` and `m'_{π i} = k'_i`, and `M = G`
    refine ⟨fun j => k (π.symm j), fun j => k' (π.symm j), G, hG, fun v v' => ?_⟩
    -- channel `j` of `v G` is `v_i c_i` with `π i = j`
    have hv : ∀ (v : d → ℝ) (j : d), (v ᵥ* G) j = v (π.symm j) * c (π.symm j) := by
      intro v j
      rw [hGc]
      show ∑ i, v i * (if j = π i then c i else 0) = _
      rw [Finset.sum_eq_single (π.symm j)]
      · simp
      · intro i _ hi
        have : j ≠ π i := fun h => hi (by rw [h, Equiv.symm_apply_apply])
        simp [this]
      · simp
    funext j
    simp only [Pi.add_apply, Matrix.vecMul_diagonal, hv]
    ring

end Skips
