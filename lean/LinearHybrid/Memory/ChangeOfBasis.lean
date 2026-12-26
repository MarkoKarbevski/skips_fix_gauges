import LinearHybrid.Memory.Defs

/-!
# The changes of basis of the memory (Proposition 1)

Paper, **Proposition 1** (Changes of basis of the memory): "In (3) replace `q_t` by `q_t K`, `k_t`
by `k_t K^{-⊤}` and `A_t` by `A'_t`. The outputs `o_t` stay the same for all queries, keys and
values if and only if `K A'_t K⁻¹ = A_t` for all `t ≥ 2` and all keys. Let `A'_t` be the transition
with the new key and the old gates. The matrices `K` that satisfy this for all values of the gates
are the following", with a table of five transitions.

The change of basis is called `G` here, because `K` is the type of the channels. A transition may
depend on the key of its token, so it is a function of the key. The first token has the number `0`,
so `t ≥ 2` is `(t : ℕ) ≠ 0`.

* `readout_changeOfBasis_iff`: the equivalence.
* `follows_scalar`: `α_t I`, all invertible matrices.
* `follows_diagonal_iff`: `Diag(α_t)`, the diagonal ones.
* `follows_delta_iff`: `α_t (I - β_t k_tᵀ k_t)`, the orthogonal ones.
* `follows_delta_diagonal_iff`: `(I - β_t k_tᵀ k_t) Diag(α_t)`, the diagonal ones with entries `±1`.

The rotations are in `LinearHybrid/Memory/Rotation.lean`, and the table with the dimensions is in
`LinearHybrid/Memory/Dimension.lean`.
-/

namespace LinearHybrid

open Matrix

variable {n : ℕ} {K V : Type*} [Fintype K] [DecidableEq K]

/-- The key `k K^{-⊤}` after the change of basis is `K⁻¹ kᵀ`, as a column. -/
theorem newKey_eq (G : Matrix K K ℝ) (k : K → ℝ) : k ᵥ* (G⁻¹)ᵀ = G⁻¹ *ᵥ k :=
  vecMul_transpose _ _

/-- **The memory after a change of basis, with any writes:** if every token writes `K⁻¹ B_t` in the
place of `B_t` and the transitions follow, the memory becomes `K⁻¹ S_t`. -/
theorem memory_changeOfBasis_writes {G : Matrix K K ℝ} (hG : IsUnit G.det)
    {A A' : Fin n → Matrix K K ℝ} (h : ∀ t : Fin n, (t : ℕ) ≠ 0 → G * A' t * G⁻¹ = A t)
    (B : Fin n → Matrix K V ℝ) (m : ℕ) :
    memory A' (fun t => G⁻¹ * B t) m = G⁻¹ * memory A B m := by
  induction m with
  | zero => rw [memory_zero, memory_zero, Matrix.mul_zero]
  | succ m ih =>
    by_cases hm : m < n
    · rw [show m + 1 = ((⟨m, hm⟩ : Fin n) : ℕ) + 1 from rfl, memory_succ, memory_succ]
      show A' ⟨m, hm⟩ * memory A' _ m + _ = G⁻¹ * (A ⟨m, hm⟩ * memory A _ m + _)
      rw [Matrix.mul_add, ih]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · -- the first token: the memory is still `0`
        rw [memory_zero, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
      · rw [← h ⟨m, hm⟩ hm0.ne', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.one_mul]
    · rw [memory, memory, dite_eq_right hm, dite_eq_right hm]
      exact ih

/-- **The memory after the change of basis** is `K⁻¹ S_t`, if the transitions follow. -/
theorem memory_changeOfBasis {G : Matrix K K ℝ} (hG : IsUnit G.det) {A A' : Fin n → Matrix K K ℝ}
    (h : ∀ t : Fin n, (t : ℕ) ≠ 0 → G * A' t * G⁻¹ = A t) (β : Fin n → ℝ) (k : Fin n → K → ℝ)
    (u : Fin n → V → ℝ) (m : ℕ) :
    memory A' (writes β (fun t => k t ᵥ* (G⁻¹)ᵀ) u) m = G⁻¹ * memory A (writes β k u) m := by
  rw [← memory_changeOfBasis_writes hG h]
  refine congrArg (memory A' · m) (funext fun t => ?_)
  rw [writes, writes, newKey_eq, Matrix.mul_smul, mul_vecMulVec]

/-- Two matrices with the same products `q M xᵀ` are equal. -/
private theorem eq_of_dotProduct {M N : Matrix K K ℝ}
    (h : ∀ q x : K → ℝ, q ⬝ᵥ M *ᵥ x = q ⬝ᵥ N *ᵥ x) : M = N := by
  ext i j
  have h1 := h (Pi.single i 1) (Pi.single j 1)
  simpa using h1

omit [DecidableEq K] in
/-- If only the token before `t` writes a value, the output at `t` is `β_{t-1} (q_t A_t k_{t-1}ᵀ)`
times this value. -/
private theorem readout_two (A : Fin n → Matrix K K ℝ) (β : Fin n → ℝ) (q k : Fin n → K → ℝ)
    (u : Fin n → V → ℝ) {s t : Fin n} (hst : (s : ℕ) + 1 = t) (hu : ∀ r, r ≠ s → u r = 0)
    (j : V) : readout A β q k u t j = β s * (q t ⬝ᵥ A t *ᵥ k s) * u s j := by
  have hw : ∀ r, r ≠ s → writes β k u r = 0 := fun r hr => by
    rw [writes, hu r hr, vecMulVec_zero, smul_zero]
  have hts : t ≠ s := fun h => by rw [h] at hst; omega
  rw [readout, memory_succ, hw t hts, add_zero, ← hst,
    memory_succ_of_first _ _ s fun r hr => hw r hr.ne, writes, Matrix.mul_smul, mul_vecMulVec,
    vecMul_smul, vecMul_vecMulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_assoc]

/-- **Proposition 1, the equivalence:** with the queries `q_t K` and the keys `k_t K^{-⊤}`, for an
invertible matrix `K`, the transitions `A'` give the same outputs as the transitions `A` with the
old queries and keys, for all queries, keys and values, if and only if `K A'_t K⁻¹ = A_t` at every
token but the first, for all keys of this token. The write gates `β_t` are positive, and the values
have at least one channel. -/
theorem readout_changeOfBasis_iff [Nonempty V] {G : Matrix K K ℝ} (hG : IsUnit G.det)
    (A A' : Fin n → (K → ℝ) → Matrix K K ℝ) {β : Fin n → ℝ} (hβ : ∀ t, 0 < β t) :
    (∀ (q k : Fin n → K → ℝ) (u : Fin n → V → ℝ) (t : Fin n),
      readout (fun s => A' s (k s)) β (fun s => q s ᵥ* G) (fun s => k s ᵥ* (G⁻¹)ᵀ) u t
        = readout (fun s => A s (k s)) β q k u t)
      ↔ ∀ t : Fin n, (t : ℕ) ≠ 0 → ∀ k : K → ℝ, G * A' t k * G⁻¹ = A t k := by
  constructor
  · intro h t ht κ
    -- the token before `t` is the only one with a value
    obtain ⟨s, hst⟩ : ∃ s : Fin n, (s : ℕ) + 1 = t :=
      ⟨⟨t - 1, (Nat.sub_le _ _).trans_lt t.2⟩, Nat.succ_pred_eq_of_ne_zero ht⟩
    have hts : t ≠ s := fun h => by rw [h] at hst; omega
    obtain ⟨j⟩ := ‹Nonempty V›
    refine eq_of_dotProduct fun q x => ?_
    have h1 := congrFun (h (fun _ => q) (Function.update (fun _ => x) t κ)
      (Function.update 0 s fun _ => 1) t) j
    rw [readout_two _ _ _ _ _ hst (fun r hr => Function.update_of_ne hr _ _),
      readout_two _ _ _ _ _ hst (fun r hr => Function.update_of_ne hr _ _)] at h1
    simp only [Function.update_self, Function.update_of_ne hts.symm, mul_one] at h1
    have h2 := mul_left_cancel₀ (hβ s).ne' h1
    rw [← h2, newKey_eq, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  · intro h q k u t
    rw [readout, readout, memory_changeOfBasis hG (fun s hs => h s hs (k s)), vecMul_vecMul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG, Matrix.one_mul]

/-! ### The five transitions -/

/-- The transition of the delta rule, `I - β kᵀ k`. -/
def deltaRule (β : ℝ) (k : K → ℝ) : Matrix K K ℝ := 1 - β • vecMulVec k k

/-- **`A_t = α_t I`** (Mamba-2): every invertible matrix satisfies (4). -/
theorem follows_scalar {G : Matrix K K ℝ} (hG : IsUnit G.det) (α : ℝ) :
    G * (α • (1 : Matrix K K ℝ)) * G⁻¹ = α • (1 : Matrix K K ℝ) := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_nonsing_inv G hG]

/-- `G M G⁻¹ = N` says that `G M = N G`. -/
private theorem conj_eq_iff {G M N : Matrix K K ℝ} (hG : IsUnit G.det) :
    G * M * G⁻¹ = N ↔ G * M = N * G := by
  constructor
  · rintro rfl
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG, Matrix.mul_one]

/-- **`A_t = Diag(α_t)`** (gated linear attention): exactly the diagonal matrices satisfy (4) for
all values of the forget gates in `(0, 1)`. -/
theorem follows_diagonal_iff {G : Matrix K K ℝ} (hG : IsUnit G.det) :
    (∀ α : K → ℝ, (∀ l, α l ∈ Set.Ioo (0 : ℝ) 1) → G * diagonal α * G⁻¹ = diagonal α)
      ↔ ∃ g : K → ℝ, G = diagonal g := by
  constructor
  · intro h
    refine ⟨fun i => G i i, ?_⟩
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq]
    rw [diagonal_apply_ne _ hij]
    -- gates that are different at the channels `i` and `j`
    have h1 := (conj_eq_iff hG).1 (h (fun l => if l = i then 1 / 2 else 1 / 3) fun l => by
      split_ifs <;> constructor <;> norm_num)
    have h2 := congrFun (congrFun h1 i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h2
    simp only [ite_true, hij.symm, ite_false] at h2
    linarith
  · rintro ⟨g, rfl⟩ α _
    refine (conj_eq_iff hG).2 ?_
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun l => mul_comm _ _)

/-- The transition of the delta rule with the new key, after the change of basis:
`K (I - β (k K^{-⊤})ᵀ (k K^{-⊤})) = K - β kᵀ (k K^{-⊤})`. -/
private theorem mul_deltaRule_newKey {G : Matrix K K ℝ} (hG : IsUnit G.det) (β : ℝ) (k : K → ℝ) :
    G * deltaRule β (k ᵥ* (G⁻¹)ᵀ) = G - β • vecMulVec k (k ᵥ* (G⁻¹)ᵀ) := by
  rw [deltaRule, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec, newKey_eq,
    mulVec_mulVec, Matrix.mul_nonsing_inv G hG, one_mulVec]

/-- If `kᵀ (k K^{-⊤}) = kᵀ (k K)` for all keys `k`, then `K Kᵀ = I`. -/
private theorem orthogonal_of_keys {G : Matrix K K ℝ} (hG : IsUnit G.det)
    (h : ∀ k : K → ℝ, vecMulVec k (k ᵥ* (G⁻¹)ᵀ) = vecMulVec k (k ᵥ* G)) : G * Gᵀ = 1 := by
  have h1 : (G⁻¹)ᵀ = G := by
    ext i j
    have h2 := congrFun (congrFun (h (Pi.single i 1)) i) j
    simpa [vecMulVec_apply] using h2
  have h2 : Gᵀ = G⁻¹ := by rw [← h1, transpose_transpose, h1]
  rw [h2, Matrix.mul_nonsing_inv G hG]

/-- **`A_t = α_t (I - β_t k_tᵀ k_t)`** (Gated DeltaNet): exactly the orthogonal matrices satisfy (4)
for all keys and all values of the two gates in `(0, 1)`. -/
theorem follows_delta_iff {G : Matrix K K ℝ} (hG : IsUnit G.det) :
    (∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ k : K → ℝ,
      G * (α • deltaRule β (k ᵥ* (G⁻¹)ᵀ)) * G⁻¹ = α • deltaRule β k) ↔ G * Gᵀ = 1 := by
  -- for one key and one value of the gates
  have key : ∀ α ≠ (0 : ℝ), ∀ β ≠ (0 : ℝ), ∀ k : K → ℝ,
      G * (α • deltaRule β (k ᵥ* (G⁻¹)ᵀ)) * G⁻¹ = α • deltaRule β k
        ↔ vecMulVec k (k ᵥ* (G⁻¹)ᵀ) = vecMulVec k (k ᵥ* G) := by
    intro α hα β hβ k
    rw [conj_eq_iff hG, Matrix.mul_smul, Matrix.smul_mul, (smul_right_injective _ hα).eq_iff,
      mul_deltaRule_newKey hG, deltaRule, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      vecMulVec_mul, sub_right_inj, (smul_right_injective _ hβ).eq_iff]
  constructor
  · intro h
    refine orthogonal_of_keys hG fun k => ?_
    exact (key (1 / 2) (by norm_num) (1 / 2) (by norm_num) k).1
      (h _ ⟨by norm_num, by norm_num⟩ _ ⟨by norm_num, by norm_num⟩ k)
  · intro h α hα β hβ k
    refine (key α hα.1.ne' β hβ.1.ne' k).2 ?_
    have h1 : G⁻¹ = Gᵀ := Matrix.inv_eq_right_inv h
    rw [h1, transpose_transpose]

/-- **`A_t = (I - β_t k_tᵀ k_t) Diag(α_t)`** (Kimi Delta Attention): exactly the diagonal matrices
with entries `±1` satisfy (4) for all keys and all values of the gates in `(0, 1)`. -/
theorem follows_delta_diagonal_iff {G : Matrix K K ℝ} (hG : IsUnit G.det) :
    (∀ α : K → ℝ, (∀ l, α l ∈ Set.Ioo (0 : ℝ) 1) → ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ k : K → ℝ,
      G * (deltaRule β (k ᵥ* (G⁻¹)ᵀ) * diagonal α) * G⁻¹ = deltaRule β k * diagonal α)
      ↔ ∃ g : K → ℝ, (∀ l, g l = 1 ∨ g l = -1) ∧ G = diagonal g := by
  constructor
  · intro h
    -- the case `k = 0` shows that `G` is diagonal
    obtain ⟨g, rfl⟩ := (follows_diagonal_iff hG).1 fun α hα => by
      have h1 := h α hα (1 / 2) ⟨by norm_num, by norm_num⟩ 0
      rwa [zero_vecMul, deltaRule, vecMulVec_zero, smul_zero, sub_zero, Matrix.one_mul] at h1
    -- then the forget gates cancel, and `G` is also orthogonal
    have ho : diagonal g * (diagonal g)ᵀ = 1 := by
      refine (follows_delta_iff hG).1 fun α hα β hβ k => ?_
      have h1 := (conj_eq_iff hG).1 (h (fun _ => α) (fun _ => hα) β hβ k)
      refine (conj_eq_iff hG).2 ?_
      have h2 : ∀ M : Matrix K K ℝ, M * diagonal (fun _ => α) = α • M := fun M => by
        rw [show diagonal (fun _ : K => α) = α • (1 : Matrix K K ℝ) from
          (smul_one_eq_diagonal α).symm, Matrix.mul_smul, Matrix.mul_one]
      rwa [h2, h2] at h1
    refine ⟨g, fun l => ?_, rfl⟩
    have h1 := congrFun (congrFun ho l) l
    rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq] at h1
    exact mul_self_eq_one_iff.1 h1
  · rintro ⟨g, hg, rfl⟩ α hα β hβ k
    have ho : diagonal g * (diagonal g)ᵀ = 1 := by
      rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun l => by rcases hg l with h | h <;> rw [h] <;> norm_num)
    -- the delta rule and the forget gates follow one after the other
    have h1 := (conj_eq_iff hG).1 ((follows_delta_iff hG).2 ho (1 / 2)
      ⟨by norm_num, by norm_num⟩ β hβ k)
    rw [Matrix.mul_smul, Matrix.smul_mul,
      (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)).eq_iff] at h1
    refine (conj_eq_iff hG).2 ?_
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    exact congrArg (deltaRule β k * diagonal ·) (funext fun l => mul_comm _ _)

end LinearHybrid
