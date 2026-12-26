import LinearHybrid.General.Entries
import LinearHybrid.General.Analytic
import HyperLatent.Layers.Spec

/-!
# Reductions of the parts of a layer

A reduction of a network first applies a change of basis, which multiplies the reads of a layer from
the left by a matrix `B`, and then the maps inside the layer, which give some entries of its weights
fixed values. For almost all weights both can be done. The proof has to say for which ones, in a way
that survives the changes of basis before. There the matrix `B` is known up to a lower triangular
factor: it is `S A`, where the entries of `A` are polynomials in the weights and `S` is `Lower`. So
the condition on the weights of the layer may depend on `A`, and it may not depend on `S`.

* `Lower`: lower triangular matrices with nonzero diagonal entries.
* `Reducible`: what a reduction of a network uses of a layer.
* `ReducibleBy F R`: the same for any space of weights `E`, with entries `F`, and for a relation `R
  B θ θ'` that says that the weights `θ'` do for an input `v` what the weights `θ` do for `v B`.
* `ReducibleBy.prod`, `ReducibleBy.pi`, `ReducibleBy.extend`, `ReducibleBy.comap`,
  `ReducibleBy.free`, `ReducibleBy.mono`: weights that consist of several parts.
* `Reducible.of_diagonal`: from `ReducibleBy` to `Reducible`, for the layers whose maps multiply the
  rows of the write by numbers.
* `Reducible.generically`: the reduction of one layer by itself.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

variable {T : Type} {d : ℕ}

/-- **Lower triangular with nonzero diagonal entries,** for a numbering `num` of the rows. -/
def Lower {w : Type} {N : ℕ} (num : w → Fin N) (S : Matrix w w ℝ) : Prop :=
  (∀ i j, num i < num j → S i j = 0) ∧ ∀ i, S i i ≠ 0

/-- **What a reduction uses of a layer** `𝓛(v) = f(R, v) W`, for the entries `F` of its inner
weights and a numbering `num` of the rows of its write `W`. The reads of the layer are multiplied
from the left by `S A`, where `A` is a matrix that is known up to a lower triangular factor `S`. If
a function `test` does not vanish at `A` and the inner weights `R`, there are inner weights `R'`
with the fixed values that compute the same numbers up to a matrix `S' (next A R)`, which can be
moved into the write. Here `S'` is again lower triangular, and `test` and `next` are analytic. At `A
= 1` there are weights with `test 1 R ≠ 0` and `next 1 R = 1`. -/
def Reducible (s : LayerSpec T (Fin d)) (F : Entries s.In) {N : ℕ} (num : s.w → Fin N) : Prop :=
  ∃ (test : Matrix (Fin d) (Fin d) ℝ → s.In → ℝ)
    (next : Matrix (Fin d) (Fin d) ℝ → s.In → Matrix s.w s.w ℝ),
    AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × s.In => test x.1 x.2) Set.univ ∧
    AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × s.In => next x.1 x.2) Set.univ ∧
    (∃ R, test 1 R ≠ 0 ∧ ∀ W : Matrix s.w (Fin d) ℝ, next 1 R * W = W) ∧
    ∀ A R, test A R ≠ 0 → ∀ S : Matrix (Fin d) (Fin d) ℝ, Lower id S →
      ∃ (R' : s.In) (S' : Matrix s.w s.w ℝ), F.Fixed R' ∧ Lower num S' ∧
        ∀ v : Matrix T (Fin d) ℝ, s.f R (v * (S * A)) = s.f R' v * (S' * next A R)

/-- **Weights with fixed entries that do the same.** `F` are entries of the weights `E`, and `R B θ
θ'` says that `θ'` does for an input `v` what `θ` does for the input `v B`. If `test` does not
vanish at `A` and `θ`, then for every lower triangular matrix `S` there are weights `θ'` with the
fixed values that do for `v` what `θ` does for `v S A`. -/
def ReducibleBy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Entries E)
    (R : Matrix (Fin d) (Fin d) ℝ → E → E → Prop) : Prop :=
  ∃ test : Matrix (Fin d) (Fin d) ℝ → E → ℝ,
    AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × E => test x.1 x.2) Set.univ ∧
    (∃ θ, test 1 θ ≠ 0) ∧
    ∀ A θ, test A θ ≠ 0 → ∀ S : Matrix (Fin d) (Fin d) ℝ, Lower id S →
      ∃ θ', F.Fixed θ' ∧ R (S * A) θ θ'

namespace ReducibleBy

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {F : Entries E} {F' : Entries E'}
  {R R' : Matrix (Fin d) (Fin d) ℝ → E → E → Prop}

/-- A weaker relation. -/
theorem mono (h : ReducibleBy F R) (hR : ∀ B θ θ', R B θ θ' → R' B θ θ') : ReducibleBy F R' := by
  obtain ⟨test, h1, h2, h3⟩ := h
  refine ⟨test, h1, h2, fun A θ hθ S hS => ?_⟩
  obtain ⟨θ', h4, h5⟩ := h3 A θ hθ S hS
  exact ⟨θ', h4, hR _ _ _ h5⟩

/-- The same entries, or fewer of them, in another form. -/
theorem of_fixed {F₂ : Entries E} (h : ReducibleBy F R) (hF : ∀ θ, F.Fixed θ → F₂.Fixed θ) :
    ReducibleBy F₂ R := by
  obtain ⟨test, h1, h2, h3⟩ := h
  refine ⟨test, h1, h2, fun A θ hθ S hS => ?_⟩
  obtain ⟨θ', h4, h5⟩ := h3 A θ hθ S hS
  exact ⟨θ', hF _ h4, h5⟩

/-- **Weights that consist of two parts.** -/
theorem prod {R' : Matrix (Fin d) (Fin d) ℝ → E' → E' → Prop} (h : ReducibleBy F R)
    (h' : ReducibleBy F' R') :
    ReducibleBy (F.prod F') fun B x x' => R B x.1 x'.1 ∧ R' B x.2 x'.2 := by
  obtain ⟨test, h1, ⟨θ, h2⟩, h3⟩ := h
  obtain ⟨test', h1', ⟨θ', h2'⟩, h3'⟩ := h'
  refine ⟨fun A x => test A x.1 * test' A x.2, ?_, ⟨(θ, θ'), mul_ne_zero h2 h2'⟩,
    fun A x hx S hS => ?_⟩
  · have e1 : AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × E × E' => (x.1, x.2.1))
        Set.univ := analyticOnNhd_fst.prod (analyticOnNhd_fst.comp analyticOnNhd_snd
          (Set.mapsTo_univ _ _))
    have e2 : AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × E × E' => (x.1, x.2.2))
        Set.univ := analyticOnNhd_fst.prod (analyticOnNhd_snd.comp analyticOnNhd_snd
          (Set.mapsTo_univ _ _))
    exact (h1.comp e1 (Set.mapsTo_univ _ _)).mul (h1'.comp e2 (Set.mapsTo_univ _ _))
  · obtain ⟨y, h4, h5⟩ := h3 A x.1 (left_ne_zero_of_mul hx) S hS
    obtain ⟨y', h4', h5'⟩ := h3' A x.2 (right_ne_zero_of_mul hx) S hS
    exact ⟨(y, y'), Entries.fixed_prod.2 ⟨h4, h4'⟩, h5, h5'⟩

/-- **The same weights in another form,** through a linear equivalence `l`. -/
theorem comap [FiniteDimensional ℝ E] {R' : Matrix (Fin d) (Fin d) ℝ → E' → E' → Prop}
    (h : ReducibleBy F' R') (l : E ≃ₗ[ℝ] E') :
    ReducibleBy (F'.comap l.toLinearMap) fun B x x' => R' B (l x) (l x') := by
  obtain ⟨test, h1, ⟨θ, h2⟩, h3⟩ := h
  refine ⟨fun A x => test A (l x), ?_, ⟨l.symm θ, ?_⟩, fun A x hx S hS => ?_⟩
  · have e1 : AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × E => (x.1, l x.2)) Set.univ :=
      analyticOnNhd_fst.prod ((l.toLinearMap.toContinuousLinearMap.analyticOnNhd Set.univ).comp
        analyticOnNhd_snd (Set.mapsTo_univ _ _))
    exact h1.comp e1 (Set.mapsTo_univ _ _)
  · show test 1 (l (l.symm θ)) ≠ 0
    rwa [l.apply_symm_apply]
  · obtain ⟨y, h4, h5⟩ := h3 A (l x) hx S hS
    refine ⟨l.symm y, Entries.fixed_comap.2 ?_, ?_⟩
    · show F'.Fixed (l (l.symm y))
      rwa [l.apply_symm_apply]
    · show R' (S * A) (l x) (l (l.symm y))
      rwa [l.apply_symm_apply]

/-- **A part without fixed entries.** -/
theorem free (h : ∀ B θ, ∃ θ', R B θ θ') : ReducibleBy .none R :=
  ⟨fun _ _ => 1, analyticOnNhd_const, ⟨0, one_ne_zero⟩, fun A θ _ S _ => by
    obtain ⟨θ', h1⟩ := h (S * A) θ
    exact ⟨θ', Entries.fixed_none _, h1⟩⟩

/-- **More weights without fixed entries,** which may depend on the choice of the others. -/
theorem extend {Q : Matrix (Fin d) (Fin d) ℝ → E × E' → E × E' → Prop} (h : ReducibleBy F R)
    (hQ : ∀ B x x', R B x.1 x' → ∃ y', Q B x (x', y')) :
    ReducibleBy (F.prod (.none : Entries E')) Q := by
  obtain ⟨test, h1, ⟨θ, h2⟩, h3⟩ := h
  refine ⟨fun A x => test A x.1, ?_, ⟨(θ, 0), h2⟩, fun A x hx S hS => ?_⟩
  · have e1 : AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × E × E' => (x.1, x.2.1))
        Set.univ := analyticOnNhd_fst.prod (analyticOnNhd_fst.comp analyticOnNhd_snd
          (Set.mapsTo_univ _ _))
    exact h1.comp e1 (Set.mapsTo_univ _ _)
  · obtain ⟨x', h4, h5⟩ := h3 A x.1 hx S hS
    obtain ⟨y', h6⟩ := hQ _ _ _ h5
    exact ⟨(x', y'), Entries.fixed_prod.2 ⟨h4, Entries.fixed_none _⟩, h6⟩

/-- **A finite family of weights.** -/
theorem pi {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {F : ∀ i, Entries (E i)}
    {R : ∀ i, Matrix (Fin d) (Fin d) ℝ → E i → E i → Prop} (h : ∀ i, ReducibleBy (F i) (R i)) :
    ReducibleBy (.pi F) fun B x x' => ∀ i, R i B (x i) (x' i) := by
  choose test h1 h2 h3 using h
  choose θ h2 using h2
  refine ⟨fun A x => ∏ i, test i A (x i), ?_, ⟨θ, Finset.prod_ne_zero_iff.2 fun i _ => h2 i⟩,
    fun A x hx S hS => ?_⟩
  · refine Finset.analyticOnNhd_fun_prod _ fun i _ => ?_
    have e1 : AnalyticOnNhd ℝ (fun x : Matrix (Fin d) (Fin d) ℝ × (∀ i, E i) => (x.1, x.2 i))
        Set.univ := analyticOnNhd_fst.prod
          (((ContinuousLinearMap.proj (R := ℝ) (φ := E) i).analyticOnNhd _).comp analyticOnNhd_snd
            (Set.mapsTo_univ _ _))
    exact (h1 i).comp e1 (Set.mapsTo_univ _ _)
  · choose x' h4 h5 using fun i =>
      h3 i A (x i) (Finset.prod_ne_zero_iff.1 hx i (Finset.mem_univ i)) S hS
    exact ⟨x', Entries.fixed_pi.2 h4, h5⟩

end ReducibleBy

/-- **From the parts to the layer:** if the maps inside a layer multiply the numbers that it writes
by nonzero numbers `a j`, which are moved into the rows of the write, then `next = 1`. -/
theorem Reducible.of_diagonal {s : LayerSpec T (Fin d)} {F : Entries s.In}
    (h : ReducibleBy F fun (B : Matrix (Fin d) (Fin d) ℝ) R R' => ∃ a : s.w → ℝ, (∀ j, a j ≠ 0) ∧
      ∀ (v : Matrix T (Fin d) ℝ) t j, s.f R (v * B) t j = a j * s.f R' v t j) {N : ℕ}
    (num : s.w → Fin N) : Reducible s F num := by
  classical
  obtain ⟨test, h1, ⟨R, h2⟩, h3⟩ := h
  refine ⟨test, fun _ _ => 1, h1, analyticOnNhd_const, ⟨R, h2, fun W => Matrix.one_mul W⟩,
    fun A R hR S hS => ?_⟩
  obtain ⟨R', h4, a, h5, h6⟩ := h3 A R hR S hS
  refine ⟨R', diagonal a, h4, ⟨fun i j hij => diagonal_apply_ne _ ?_, fun i => ?_⟩, fun v => ?_⟩
  · rintro rfl
    exact lt_irrefl _ hij
  · rw [diagonal_apply_eq]
    exact h5 i
  · ext t j
    rw [Matrix.mul_one, Matrix.mul_diagonal, h6, mul_comm]

/-- The same entries, or fewer of them, in another form. -/
theorem Reducible.of_fixed {s : LayerSpec T (Fin d)} {F F' : Entries s.In} {N : ℕ}
    {num : s.w → Fin N} (h : Reducible s F num) (hF : ∀ R, F.Fixed R → F'.Fixed R) :
    Reducible s F' num := by
  obtain ⟨test, next, h1, h2, h3, h4⟩ := h
  refine ⟨test, next, h1, h2, h3, fun A R hR S hS => ?_⟩
  obtain ⟨R', S', h5, h6⟩ := h4 A R hR S hS
  exact ⟨R', S', hF _ h5, h6⟩

/-! ### Lower triangular matrices and first rows -/

/-- The first rows of a product `S X` with a lower triangular matrix: row `i` is a combination of
the rows `k ≤ i` of `X`. In particular the first row is multiplied by a number. -/
theorem Lower.mul_first {S : Matrix (Fin d) (Fin d) ℝ} (hS : Lower id S) {n : Type}
    (X : Matrix (Fin d) n ℝ) {i : Fin d} (hi : (i : ℕ) = 0) (j : n) :
    (S * X) i j = S i i * X i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    have h1 : id i < id k := Fin.lt_def.2 (by
      have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext (h.trans hi.symm))
      show (i : ℕ) < k
      omega)
    rw [hS.1 i k h1, zero_mul]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The first `r` rows and columns of a lower triangular matrix form an invertible matrix. -/
theorem Lower.det_first {S : Matrix (Fin d) (Fin d) ℝ} (hS : Lower id S) {r : ℕ} (hr : r ≤ d) :
    (S.submatrix (Fin.castLE hr) (Fin.castLE hr)).det ≠ 0 := by
  have h1 : (S.submatrix (Fin.castLE hr) (Fin.castLE hr)).det
      = ∏ i, S (Fin.castLE hr i) (Fin.castLE hr i) :=
    Matrix.det_of_isLowerTriangular _ fun i j hij => hS.1 _ _ (by
      show Fin.castLE hr i < Fin.castLE hr j
      exact hij)
  rw [h1]
  exact Finset.prod_ne_zero_iff.2 fun i _ => hS.2 _

/-- **The first `r` rows of `S X` are invertible if those of `X` are,** for a lower triangular
matrix `S`. Here `X` has `r` columns. -/
theorem Lower.isUnit_first {S : Matrix (Fin d) (Fin d) ℝ} (hS : Lower id S) {r : ℕ} (hr : r ≤ d)
    {X : Matrix (Fin d) (Fin r) ℝ} (hX : (X.submatrix (Fin.castLE hr) id).det ≠ 0) :
    ((S * X).submatrix (Fin.castLE hr) id).det ≠ 0 := by
  -- the first rows of the product are the product of the first blocks
  have h1 : (S * X).submatrix (Fin.castLE hr) id
      = S.submatrix (Fin.castLE hr) (Fin.castLE hr) * X.submatrix (Fin.castLE hr) id := by
    ext i j
    rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine (Finset.sum_of_injOn (Fin.castLE hr) ((Fin.castLE_injective hr).injOn)
      (fun _ _ => Finset.mem_univ _) (fun k _ hk => ?_) fun k _ => rfl).symm
    have h2 : id (Fin.castLE hr i) < id k := by
      by_contra h3
      refine hk ⟨⟨k, lt_of_le_of_lt (Fin.le_def.1 (not_lt.1 h3)) i.2⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext rfl
    rw [hS.1 _ _ h2, zero_mul]
  rw [h1, Matrix.det_mul]
  exact mul_ne_zero (hS.det_first hr) hX

/-! ### One layer -/

/-- The identity matrix is lower triangular. -/
theorem lower_one : Lower id (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨fun i j h => Matrix.one_apply_ne (ne_of_lt h), fun i => by
    rw [Matrix.one_apply_eq]
    exact one_ne_zero⟩

/-- **The reduction of one layer without a change of basis:** at generic weights there are weights
that compute the same map and have the fixed values. -/
theorem Reducible.generically {s : LayerSpec T (Fin d)} {F : Entries s.In} {N : ℕ}
    {num : s.w → Fin N} (h : Reducible s F num) :
    Generically fun q : s.Wt => ∃ q' : s.Wt, (∀ v, s.out q' v = s.out q v) ∧ F.Fixed q'.1 := by
  obtain ⟨test, next, h1, -, ⟨R, h2, -⟩, h3⟩ := h
  refine ⟨fun q => test 1 q.1, ?_, ⟨(R, 0), h2⟩, fun q hq => ?_⟩
  · have e1 : AnalyticOnNhd ℝ (fun q : s.Wt => ((1 : Matrix (Fin d) (Fin d) ℝ), q.1)) Set.univ :=
      analyticOnNhd_const.prod analyticOnNhd_fst
    exact h1.comp e1 (Set.mapsTo_univ _ _)
  · obtain ⟨R', S', h4, -, h5⟩ := h3 1 q.1 hq 1 lower_one
    refine ⟨(R', S' * next 1 q.1 * q.2), fun v => ?_, h4⟩
    have h6 := h5 v
    rw [Matrix.mul_one, Matrix.mul_one] at h6
    show s.f R' v * (S' * next 1 q.1 * q.2) = s.f q.1 v * q.2
    rw [h6]
    exact (Matrix.mul_assoc _ _ _).symm

end LinearHybrid
