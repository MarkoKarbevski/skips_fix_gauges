import SkipsLean.Imports

/-!
# Five coordinates

Let numbers `z_ij`, `1 ≤ i ≠ j ≤ 5`, be such that for all `G` in an open subset of `ℝ⁵` there are
`ζ_i` and `η_i` with

  `z_ij G_j² + z_ji G_i² = ζ_i G_j + ζ_j G_i - η_i - η_j`   (`i ≠ j`).

Then `z_ij` does not depend on `i`. An earlier proof of Theorem 5 used this lemma. The proof in the
paper and in `Diffusion/Exact/` does without it.
-/

namespace Diffusion

/-- The combination of the ten equations in which `ζ` and `η` cancel. -/
private noncomputable def fiveP (z : Fin 5 → Fin 5 → ℝ) (G : Fin 5 → ℝ) : ℝ :=
  let T : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ := fun i j k l m =>
    (G i - G j) * ((G k - G l) * (G l - G m) * (G k - G m)) * (z i j * G j ^ 2 + z j i * G i ^ 2)
  T 0 1 2 3 4 - T 0 2 1 3 4 + T 0 3 1 2 4 - T 0 4 1 2 3 + T 1 2 0 3 4 - T 1 3 0 2 4
    + T 1 4 0 2 3 + T 2 3 0 1 4 - T 2 4 0 1 3 + T 3 4 0 1 2

/-- At a point where `ζ` and `η` exist, the combination vanishes. -/
private lemma fiveP_eq_zero {z : Fin 5 → Fin 5 → ℝ} {G ζ η : Fin 5 → ℝ}
    (h : ∀ i j, i ≠ j →
      z i j * G j ^ 2 + z j i * G i ^ 2 = ζ i * G j + ζ j * G i - η i - η j) :
    fiveP z G = 0 := by
  simp only [fiveP]
  rw [h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide), h 0 4 (by decide),
    h 1 2 (by decide), h 1 3 (by decide), h 1 4 (by decide), h 2 3 (by decide),
    h 2 4 (by decide), h 3 4 (by decide)]
  ring

/-- If the combination vanishes on a nonempty open set, it vanishes everywhere. -/
private lemma fiveP_eq_zero_everywhere {z : Fin 5 → Fin 5 → ℝ} {U : Set (Fin 5 → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ G ∈ U, fiveP z G = 0) (G : Fin 5 → ℝ) :
    fiveP z G = 0 := by
  obtain ⟨G₀, hG₀⟩ := hne
  -- the combination is a polynomial, so it is analytic
  have hc : ContDiff ℝ ⊤ (fiveP z) := by
    unfold fiveP
    fun_prop
  have h1 : fiveP z = fun _ => 0 :=
    AnalyticOnNhd.eq_of_eventuallyEq (z₀ := G₀) hc.analyticOnNhd analyticOnNhd_const
      (Filter.eventually_of_mem (hU.mem_nhds hG₀) h)
  exact congrFun h1 G

/-- The claim for the labels `0`, `1` and `2`. -/
private lemma five_coordinates_aux {z : Fin 5 → Fin 5 → ℝ} {U : Set (Fin 5 → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty)
    (h : ∀ G ∈ U, ∃ ζ η : Fin 5 → ℝ, ∀ i j, i ≠ j →
      z i j * G j ^ 2 + z j i * G i ^ 2 = ζ i * G j + ζ j * G i - η i - η j) :
    z 0 2 = z 1 2 := by
  have key := fiveP_eq_zero_everywhere (z := z) hU hne fun G hG => by
    obtain ⟨ζ, η, h1⟩ := h G hG
    exact fiveP_eq_zero h1
  -- three points with `G 0 = G 1 = 0` give three equations for `z 0 j - z 1 j`, `j = 2, 3, 4`
  have h1 := key ![0, 0, 1, 2, 3]
  have h2 := key ![0, 0, 1, 2, -1]
  have h3 := key ![0, 0, 1, -2, 3]
  simp [fiveP] at h1 h2 h3
  linarith

/-- Three different labels are the first three of a list of all five. -/
private lemma exists_labels : ∀ i k j : Fin 5, i ≠ k → i ≠ j → k ≠ j →
    ∃ d e : Fin 5, Function.Injective ![i, k, j, d, e] := by
  decide

/-- **Five coordinates.** -/
theorem five_coordinates {z : Fin 5 → Fin 5 → ℝ} {U : Set (Fin 5 → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty)
    (h : ∀ G ∈ U, ∃ ζ η : Fin 5 → ℝ, ∀ i j, i ≠ j →
      z i j * G j ^ 2 + z j i * G i ^ 2 = ζ i * G j + ζ j * G i - η i - η j)
    {i k j : Fin 5} (hi : i ≠ j) (hk : k ≠ j) : z i j = z k j := by
  by_cases hik : i = k
  · rw [hik]
  obtain ⟨d, e, hinj⟩ := exists_labels i k j hik hi hk
  -- relabel the coordinates by the permutation `s`
  let s : Equiv.Perm (Fin 5) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  have hs : ∀ G : Fin 5 → ℝ, (fun a => G (s.symm (s a))) = G := fun G => by simp
  refine five_coordinates_aux (z := fun a b => z (s a) (s b))
    (U := (fun G a => G (s.symm a)) ⁻¹' U) (hU.preimage (by fun_prop)) ?_ ?_
  · obtain ⟨G, hG⟩ := hne
    exact ⟨fun a => G (s a), by simpa using hG⟩
  · intro G hG
    obtain ⟨ζ, η, h1⟩ := h _ hG
    refine ⟨fun a => ζ (s a), fun a => η (s a), fun a b hab => ?_⟩
    simpa using h1 (s a) (s b) (s.injective.ne hab)

end Diffusion
