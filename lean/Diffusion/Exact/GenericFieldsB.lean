import Diffusion.Exact.GenericFieldsA
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Theorem 5: the conditions on products of matrices and modulations

The conditions of `GoodAt` on what the first layer reads and writes, and on what the readout sees of
it.

* `ratio`, `inv_gate`, `inv_scale`: two timesteps. `gate_mono`: the relation of Step 3 for four
  coordinates. The witness has the gates `x^0, x^1, x^3, x^8`, with a different `x` for every
  timestep, and the matrix of the relation is a Vandermonde matrix.
* `pair`: the readout tells two heads apart. `head_out` and `head_visible` follow.
* `read_span`, `read_diag`, `read_out`: the rows that the first layer reads.
* `fill_image`, `fill_text`: the states that the first layer reaches.
* `value_indep`, `gate_ne`, `value_ne`, `output_ne`: the hidden units.
-/

namespace Diffusion.Qwen21.Design.GenericFields

open Matrix
open HyperLatent (Generically)
open scoped Matrix.Norms.Elementwise

variable {N : Design} {T : Type*} [Fintype T]

/-! ### Two timesteps -/

/-- `ratio`: the ratios of the modulations at two timesteps are different. -/
theorem ratio [DecidableEq T] : Generically fun p : Point N T => ∀ k : Fin 5, ∀ j₁ j₂ : T,
    j₁ ≠ j₂ → ∀ i i', i ≠ i' →
      p.2 k (some j₂) i / p.2 k (some j₁) i ≠ p.2 k (some j₂) i' / p.2 k (some j₁) i' := by
  refine (mod_ne.and cross).mono fun p hp k j₁ j₂ hj i i' hi h => ?_
  refine hp.2 k (some j₁) (some j₂) (fun h => hj (Option.some.inj h)) i i' hi ?_
  exact (div_eq_div_iff (hp.1 _ _ _) (hp.1 _ _ _)).1 h

/-- `inv_scale` and `inv_gate`: the rows `1/s` at two timesteps are independent, and the rows
`1/g`. -/
theorem inv_mod [DecidableEq T] (hd : 9 ≤ N.d) : Generically fun p : Point N T =>
    ∀ k (j₁ j₂ : Option T), j₁ ≠ j₂ → LinearIndependent ℝ ![(p.2 k j₁)⁻¹, (p.2 k j₂)⁻¹] := by
  refine (mod_ne.and cross).mono fun p hp k j₁ j₂ hj => ?_
  exact li_inv (hp.1 k j₁) (hp.1 k j₂) ⟨0, by omega⟩ ⟨1, by omega⟩
    (hp.2 k j₁ j₂ hj _ _ (by simp))

/-- The eight products in the relation of Step 3, ordered by their values `x^5, x^7, …, x^19` at the
witness `(1, x, x^3, x^8)`. -/
def mono (gi gj gl gq : ℝ) : Fin 8 → ℝ :=
  ![gj ^ 2 * gi * gl, gl ^ 2 * gi * gj, gi ^ 2 * gj * gq, gi ^ 2 * gl * gq, gj ^ 2 * gl * gq,
    gl ^ 2 * gj * gq, gq ^ 2 * gi * gj, gq ^ 2 * gi * gl]

/-- The values at the witness. -/
theorem mono_witness (x : ℝ) (k : Fin 8) :
    mono 1 x (x ^ 3) (x ^ 8) k = x ^ 5 * (x ^ 2) ^ (k : ℕ) := by
  fin_cases k <;> simp [mono] <;> ring

/-- The matrix of the relation has the kernel zero at generic gates. -/
theorem ker_mono (hT : 8 ≤ Fintype.card T) (i j l q : Fin N.d) (hij : i ≠ j) (hil : i ≠ l)
    (hiq : i ≠ q) (hjl : j ≠ l) (hjq : j ≠ q) (hlq : l ≠ q) :
    Generically fun p : Point N T => ∀ v : Fin 8 → ℝ,
      (Matrix.of fun (a : T) k => mono (p.2 1 (some a) i) (p.2 1 (some a) j) (p.2 1 (some a) l)
        (p.2 1 (some a) q) k) *ᵥ v = 0 → v = 0 := by
  -- a different positive number for every timestep
  obtain ⟨φ⟩ : Nonempty (Fin 8 ↪ T) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hT)
  let x : T → ℝ := fun a => ((Fintype.equivFin T a : ℕ) : ℝ) + 1
  have hx : ∀ a, 0 < x a := fun a => by positivity
  have hinj : Function.Injective fun a => x a ^ 2 := by
    intro a b h
    have h1 : x a = x b := (pow_left_inj₀ (hx a).le (hx b).le two_ne_zero).1 h
    have h2 : ((Fintype.equivFin T a : ℕ) : ℝ) = (Fintype.equivFin T b : ℕ) := add_right_cancel h1
    exact (Fintype.equivFin T).injective (Fin.ext (Nat.cast_injective h2))
  refine generically_matrix (A := fun p : Point N T => Matrix.of fun (a : T) k =>
    mono (p.2 1 (some a) i) (p.2 1 (some a) j) (p.2 1 (some a) l) (p.2 1 (some a) q) k)
    (fun a k => ?_) (0, fun _ t c => t.elim 1 fun a =>
      if c = i then 1 else if c = j then x a else if c = l then x a ^ 3 else x a ^ 8) fun v hv => ?_
  · fin_cases k <;>
    · simp only [Matrix.of_apply, mono, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val]
      fun_prop
  · -- the relation at the timestep `φ a` is a value of a polynomial of degree seven
    refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
      (f := fun a => x (φ a) ^ 2) (hinj.comp φ.injective) fun a => ?_
    have h1 := congrFun hv (φ a)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Option.elim_some, ite_true, hij.symm,
      hil.symm, hiq.symm, hjl.symm, hjq.symm, hlq.symm, ite_false, mono_witness, Pi.zero_apply,
      mul_assoc, ← Finset.mul_sum] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left (pow_pos (hx _) 5).ne'
    rw [← h2]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- `gate_mono`: the relation of Step 3 for four coordinates has only the trivial solution. -/
theorem gate_mono (hT : 8 ≤ Fintype.card T) : Generically fun p : Point N T =>
    ∀ (Z : Matrix (Fin N.d) (Fin N.d) ℝ) (i j l q : Fin N.d), i ≠ j → i ≠ l → i ≠ q →
    j ≠ l → j ≠ q → l ≠ q →
    (∀ a : T, Z i j * (p.2 1 (some a) j / p.2 1 (some a) i)
        + Z j i * (p.2 1 (some a) i / p.2 1 (some a) j)
        + Z l q * (p.2 1 (some a) q / p.2 1 (some a) l)
        + Z q l * (p.2 1 (some a) l / p.2 1 (some a) q)
      = Z i l * (p.2 1 (some a) l / p.2 1 (some a) i)
        + Z l i * (p.2 1 (some a) i / p.2 1 (some a) l)
        + Z j q * (p.2 1 (some a) q / p.2 1 (some a) j)
        + Z q j * (p.2 1 (some a) j / p.2 1 (some a) q)) →
    Z i j = 0 := by
  have h := mod_ne.and (Generically.all fun i => .all fun j => .all fun l => .all fun q =>
    generically_imp fun hij => generically_imp fun hil => generically_imp fun hiq =>
      generically_imp fun hjl => generically_imp fun hjq => generically_imp fun hlq =>
        ker_mono (N := N) hT i j l q hij hil hiq hjl hjq hlq)
  refine h.mono fun p hp Z i j l q hij hil hiq hjl hjq hlq hZ => ?_
  have h1 := hp.2 i j l q hij hil hiq hjl hjq hlq
    ![-Z q j, Z q l, -Z l i, Z j i, Z i j, -Z i l, Z l q, -Z j q] (funext fun a => ?_)
  · exact congrFun h1 4
  · -- the relation times the product of the four gates
    have h2 := hZ a
    have hi := hp.1 1 (some a) i
    have hj := hp.1 1 (some a) j
    have hl := hp.1 1 (some a) l
    have hq := hp.1 1 (some a) q
    field_simp at h2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Matrix.of_apply, mono,
      Matrix.cons_val, Pi.zero_apply]
    linear_combination h2

/-! ### The readout tells two heads apart -/

section Pair

/-- **The weights of the witness:** the embedding gives `e_0 - e_1`, every head reads the entry `0`,
the head `i` writes `e_0 - e_2` and all others `e_1 - e_2`, and the readout has the row `e_{o₀}` for
the coordinate `0` and `e_{o₁}` for the coordinate `1`. -/
noncomputable def pairWts (a₀ a₁ a₂ : Fin N.d) (x₀ : N.Head) (o₀ o₁ : Fin N.dOut) (i : Fin N.H) :
    N.Wts := fun e => match e with
  | .E _ a => diff a₀ a₁ a
  | .WV _ _ a x => if a = a₀ then if x = x₀ then 1 else 0 else 0
  | .WO _ i' x a => if x = x₀ then if i' = i then diff a₀ a₂ a else diff a₁ a₂ a else 0
  | .D a o => if a = a₀ then if o = o₀ then 1 else 0 else if a = a₁ then if o = o₁ then 1 else 0
      else 0
  | .gate _ a _ => diff a₀ a₁ a
  | .value _ a _ => diff a₀ a₁ a
  | .output _ _ a => diff a₀ a₂ a
  | _ => 0

variable {a₀ a₁ a₂ : Fin N.d} {x₀ : N.Head} {o₀ o₁ : Fin N.dOut} {i : Fin N.H}

/-- What the readout of the witness gives for a row with the sum zero. -/
theorem readout_witness (h₀₁ : a₀ ≠ a₁) {c : Fin N.d → ℝ} (hc : ∑ a, c a = 0) (o : Fin N.dOut) :
    (c ᵥ* readout (pairWts a₀ a₁ a₂ x₀ o₀ o₁ i) (fun _ => 1)) o
      = c a₀ * (if o = o₀ then 1 else 0) + c a₁ * if o = o₁ then 1 else 0 := by
  have h1 : c ᵥ* readout (pairWts a₀ a₁ a₂ x₀ o₀ o₁ i) (fun _ => 1)
      = c ᵥ* mD (pairWts a₀ a₁ a₂ x₀ o₀ o₁ i) := by
    rw [readout, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vecMul_centering_eq hc,
      Matrix.diagonal_one, Matrix.vecMul_one]
  rw [h1]
  show ∑ a, c a * (if a = a₀ then if o = o₀ then 1 else 0 else if a = a₁ then
    if o = o₁ then 1 else 0 else 0) = _
  have h2 : ∀ a, c a * (if a = a₀ then if o = o₀ then 1 else 0 else if a = a₁ then
      if o = o₁ then 1 else 0 else 0)
      = (if a = a₀ then c a₀ * (if o = o₀ then 1 else 0) else 0)
        + if a = a₁ then c a₁ * (if o = o₁ then 1 else 0) else 0 := by
    intro a
    by_cases h : a = a₀
    · subst h
      simp [h₀₁]
    · by_cases h' : a = a₁
      · subst h'
        simp [h₀₁.symm]
      · simp [h, h']
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- What a head of the witness writes. -/
theorem head_witness {u : Fin N.d → ℝ} (hu : u a₀ = 1) (b : Fin N.B) (i' : Fin N.H) :
    (u * fun _ => 1) ᵥ* headGate (pairWts a₀ a₁ a₂ x₀ o₀ o₁ i) b i' (fun _ => 1)
      = if i' = i then diff a₀ a₂ else diff a₁ a₂ := by
  have h1 : (u * fun _ => 1) ᵥ* mWV (pairWts a₀ a₁ a₂ x₀ o₀ o₁ i) b i'
      = fun x => if x = x₀ then 1 else 0 := by
    funext x
    show ∑ a, (u a * 1) * (if a = a₀ then if x = x₀ then 1 else 0 else 0) = _
    simp [hu]
  rw [headGate, Matrix.diagonal_one, Matrix.mul_one, ← Matrix.vecMul_vecMul, h1]
  funext a
  show ∑ x, (if x = x₀ then 1 else 0) * (if x = x₀ then if i' = i then diff a₀ a₂ a
    else diff a₁ a₂ a else 0) = _
  by_cases h : i' = i <;> simp [h]

/-- Both together, for two heads. -/
theorem li_witness (h₀₁ : a₀ ≠ a₁) (h₀₂ : a₀ ≠ a₂) (h₁₂ : a₁ ≠ a₂) (ho : o₀ ≠ o₁)
    {u : Fin N.d → ℝ} (hu : u a₀ = 1) (b : Fin N.B) {i' : Fin N.H} (hi : i ≠ i') :
    LinearIndependent ℝ
      ![((u * fun _ => 1) ᵥ* headGate (pairWts a₀ a₁ a₂ x₀ o₀ o₁ i) b i (fun _ => 1))
          ᵥ* readout (pairWts a₀ a₁ a₂ x₀ o₀ o₁ i) (fun _ => 1),
        ((u * fun _ => 1) ᵥ* headGate (pairWts a₀ a₁ a₂ x₀ o₀ o₁ i) b i' (fun _ => 1))
          ᵥ* readout (pairWts a₀ a₁ a₂ x₀ o₀ o₁ i) (fun _ => 1)] := by
  refine li_two o₀ o₁ ?_
  simp only [head_witness hu, hi.symm, ite_true, ite_false, readout_witness h₀₁ (sum_diff _ _)]
  simp [diff, h₀₁, h₀₁.symm, h₀₂, h₁₂, ho, ho.symm]

/-- The indices of the witness. -/
theorem exists_indices (hN : N.InScope) : ∃ (a₀ a₁ a₂ : Fin N.d) (_ : N.Head)
    (o₀ o₁ : Fin N.dOut), a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₁ ≠ a₂ ∧ o₀ ≠ o₁ := by
  have h1 := hN.le_d
  have h2 := hN.three_le_dOut
  exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, (⟨0, hN.p_pos⟩, 0), ⟨0, by omega⟩,
    ⟨1, by omega⟩, by simp, by simp, by simp, by simp⟩

/-- `text_pair`, for all blocks and timesteps: the readout tells every head from another one. -/
theorem text_pair (hN : N.InScope) : Generically fun p : Point N T => ∀ b (j : T) (j' : Option T) i,
    ∃ i', i ≠ i' ∧ ∃ y : Fin N.d → ℝ, LinearIndependent ℝ
    ![((y ᵥ* centering (Fin N.d) * p.2 0 j') ᵥ* headGate p.1 b i (p.2 1 (some j)))
        ᵥ* readout p.1 (p.2 4 (some j)),
      ((y ᵥ* centering (Fin N.d) * p.2 0 j') ᵥ* headGate p.1 b i' (p.2 1 (some j)))
        ᵥ* readout p.1 (p.2 4 (some j))] := by
  refine .all fun b => .all fun j => .all fun j' => .all fun i => ?_
  obtain ⟨i', hi⟩ := exists_other hN.two_le_H i
  obtain ⟨a₀, a₁, a₂, x₀, o₀, o₁, h₀₁, h₀₂, h₁₂, ho⟩ := exists_indices hN
  refine (generically_li (f := fun p : Point N T =>
    ![((diff a₀ a₁ ᵥ* centering (Fin N.d) * p.2 0 j') ᵥ* headGate p.1 b i (p.2 1 (some j)))
        ᵥ* readout p.1 (p.2 4 (some j)),
      ((diff a₀ a₁ ᵥ* centering (Fin N.d) * p.2 0 j') ᵥ* headGate p.1 b i' (p.2 1 (some j)))
        ᵥ* readout p.1 (p.2 4 (some j))]) (fun k o => ?_)
    (pairWts a₀ a₁ a₂ x₀ o₀ o₁ i, fun _ _ _ => 1) ?_).mono fun p hp => ⟨i', hi, _, hp⟩
  · fin_cases k <;>
    · simp only [headGate, readout, Matrix.mul_apply, mWV, mWO, mD, Matrix.of_apply, Matrix.vecMul,
        dotProduct, Pi.mul_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      fun_prop
  · refine li_witness h₀₁ h₀₂ h₁₂ ho ?_ b hi
    rw [vecMul_centering_eq (sum_diff _ _)]
    simp [diff, h₀₁]

/-- `image_pair`: the same behind a target token. -/
theorem image_pair (hN : N.InScope) : Generically fun p : Point N T => ∀ b (j : T) i,
    ∃ i', i ≠ i' ∧ ∃ w : Fin N.dIn → ℝ, LinearIndependent ℝ
    ![((w ᵥ* mE p.1 ᵥ* centering (Fin N.d) * p.2 0 (some j))
          ᵥ* headGate p.1 b i (p.2 1 (some j))) ᵥ* readout p.1 (p.2 4 (some j)),
      ((w ᵥ* mE p.1 ᵥ* centering (Fin N.d) * p.2 0 (some j))
          ᵥ* headGate p.1 b i' (p.2 1 (some j))) ᵥ* readout p.1 (p.2 4 (some j))] := by
  refine .all fun b => .all fun j => .all fun i => ?_
  obtain ⟨i', hi⟩ := exists_other hN.two_le_H i
  obtain ⟨a₀, a₁, a₂, x₀, o₀, o₁, h₀₁, h₀₂, h₁₂, ho⟩ := exists_indices hN
  have hI := hN.two_le_dIn
  -- the first image coordinate
  let w : Fin N.dIn → ℝ := fun a => if a = ⟨0, by omega⟩ then 1 else 0
  refine (generically_li (f := fun p : Point N T =>
    ![((w ᵥ* mE p.1 ᵥ* centering (Fin N.d) * p.2 0 (some j))
          ᵥ* headGate p.1 b i (p.2 1 (some j))) ᵥ* readout p.1 (p.2 4 (some j)),
      ((w ᵥ* mE p.1 ᵥ* centering (Fin N.d) * p.2 0 (some j))
          ᵥ* headGate p.1 b i' (p.2 1 (some j))) ᵥ* readout p.1 (p.2 4 (some j))]) (fun k o => ?_)
    (pairWts a₀ a₁ a₂ x₀ o₀ o₁ i, fun _ _ _ => 1) ?_).mono fun p hp => ⟨i', hi, _, hp⟩
  · fin_cases k <;>
    · simp only [headGate, readout, Matrix.mul_apply, mWV, mWO, mD, mE, Matrix.of_apply,
        Matrix.vecMul, dotProduct, Pi.mul_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      fun_prop
  · refine li_witness h₀₁ h₀₂ h₁₂ ho ?_ b hi
    have h1 : w ᵥ* mE (pairWts a₀ a₁ a₂ x₀ o₀ o₁ i) = diff a₀ a₁ := by
      funext a
      show ∑ x, w x * diff a₀ a₁ a = _
      simp [w]
    show (w ᵥ* mE (pairWts a₀ a₁ a₂ x₀ o₀ o₁ i) ᵥ* centering (Fin N.d)) a₀ = 1
    rw [h1, vecMul_centering_eq (sum_diff _ _)]
    simp [diff, h₀₁]

/-- `head_visible`: the readout sees every head of every layer. -/
theorem head_visible (hN : N.InScope) : Generically fun p : Point N T => ∀ b i (j : T)
    (j' : Option T), centering (Fin N.d) * diagonal (p.2 0 j') * headGate p.1 b i (p.2 1 (some j))
      * readout p.1 (p.2 4 (some j)) ≠ 0 := by
  refine (text_pair hN).mono fun p hp b i j j' h => ?_
  obtain ⟨i', -, y, hy⟩ := hp b j j' i
  -- the first row of `text_pair` is `y` times this matrix
  refine hy.ne_zero 0 ?_
  have h1 : y ᵥ* centering (Fin N.d) * p.2 0 j'
      = y ᵥ* centering (Fin N.d) ᵥ* diagonal (p.2 0 j') := by
    funext a
    rw [Matrix.vecMul_diagonal, Pi.mul_apply]
  show ((y ᵥ* centering (Fin N.d) * p.2 0 j') ᵥ* headGate p.1 b i (p.2 1 (some j)))
    ᵥ* readout p.1 (p.2 4 (some j)) = 0
  rw [h1, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, h, Matrix.vecMul_zero]

/-- `head_out`: the readout sees what every head writes. -/
theorem head_out (hN : N.InScope) : Generically fun p : Point N T => ∀ b (j : T) i,
    mWO p.1 b i * diagonal (p.2 1 (some j)) * readout p.1 (p.2 4 (some j)) ≠ 0 := by
  refine (head_visible hN).mono fun p hp b j i h => hp b i j none ?_
  rw [headGate, Matrix.mul_assoc (mWV p.1 b i), ← Matrix.mul_assoc _ (mWV p.1 b i),
    Matrix.mul_assoc _ _ (readout _ _), h, Matrix.mul_zero]

/-- `gate_ne`: no gate column vanishes behind a scale. -/
theorem gate_ne (hN : N.InScope) : Generically fun p : Point N T => ∀ b (j : T) a,
    centering (Fin N.d) *ᵥ ((mGate p.1 b)ᵀ a * p.2 2 (some j)) ≠ 0 := by
  refine .all fun b => .all fun j => .all fun a => ?_
  obtain ⟨a₀, a₁, a₂, x₀, o₀, o₁, h₀₁, -⟩ := exists_indices hN
  refine (generically_ne_zero (G := fun p : Point N T =>
    (centering (Fin N.d) *ᵥ ((mGate p.1 b)ᵀ a * p.2 2 (some j))) a₀) ?_
    (x₀ := (pairWts a₀ a₁ a₂ x₀ o₀ o₁ ⟨0, by have := hN.two_le_H; omega⟩, fun _ _ _ => 1)) ?_).mono
      fun p hp h => hp (congrFun h a₀)
  · simp only [Matrix.mulVec, dotProduct, Pi.mul_apply, Matrix.transpose_apply, mGate,
      Matrix.of_apply]
    fun_prop
  · show (centering (Fin N.d) *ᵥ (diff a₀ a₁ * fun _ => 1)) a₀ ≠ 0
    have h1 : (diff a₀ a₁ * fun _ => 1) = diff a₀ a₁ := mul_one _
    rw [h1, centering_mulVec_eq (sum_diff _ _)]
    simp [diff, h₀₁]

/-- `value_ne`: no value column vanishes behind a scale. -/
theorem value_ne (hN : N.InScope) : Generically fun p : Point N T => ∀ b (j : T) a,
    centering (Fin N.d) *ᵥ ((mValue p.1 b)ᵀ a * p.2 2 (some j)) ≠ 0 := by
  refine .all fun b => .all fun j => .all fun a => ?_
  obtain ⟨a₀, a₁, a₂, x₀, o₀, o₁, h₀₁, -⟩ := exists_indices hN
  refine (generically_ne_zero (G := fun p : Point N T =>
    (centering (Fin N.d) *ᵥ ((mValue p.1 b)ᵀ a * p.2 2 (some j))) a₀) ?_
    (x₀ := (pairWts a₀ a₁ a₂ x₀ o₀ o₁ ⟨0, by have := hN.two_le_H; omega⟩, fun _ _ _ => 1)) ?_).mono
      fun p hp h => hp (congrFun h a₀)
  · simp only [Matrix.mulVec, dotProduct, Pi.mul_apply, Matrix.transpose_apply, mValue,
      Matrix.of_apply]
    fun_prop
  · show (centering (Fin N.d) *ᵥ (diff a₀ a₁ * fun _ => 1)) a₀ ≠ 0
    have h1 : (diff a₀ a₁ * fun _ => 1) = diff a₀ a₁ := mul_one _
    rw [h1, centering_mulVec_eq (sum_diff _ _)]
    simp [diff, h₀₁]

/-- `output_ne`: the readout sees every output row of a SwiGLU layer. -/
theorem output_ne (hN : N.InScope) : Generically fun p : Point N T => ∀ b (j : T) a,
    (mOutput p.1 b a * p.2 3 (some j)) ᵥ* readout p.1 (p.2 4 (some j)) ≠ 0 := by
  refine .all fun b => .all fun j => .all fun a => ?_
  obtain ⟨a₀, a₁, a₂, x₀, o₀, o₁, h₀₁, h₀₂, h₁₂, ho⟩ := exists_indices hN
  refine (generically_ne_zero (G := fun p : Point N T =>
    ((mOutput p.1 b a * p.2 3 (some j)) ᵥ* readout p.1 (p.2 4 (some j))) o₀) ?_
    (x₀ := (pairWts a₀ a₁ a₂ x₀ o₀ o₁ ⟨0, by have := hN.two_le_H; omega⟩, fun _ _ _ => 1)) ?_).mono
      fun p hp h => hp (congrFun h o₀)
  · simp only [readout, Matrix.vecMul, dotProduct, Pi.mul_apply, Matrix.mul_apply, mOutput, mD,
      Matrix.of_apply]
    fun_prop
  · show ((diff a₀ a₂ * fun _ => 1) ᵥ* readout (pairWts a₀ a₁ a₂ x₀ o₀ o₁ _) fun _ => 1) o₀ ≠ 0
    have h1 : (diff a₀ a₂ * fun _ => 1) = diff a₀ a₂ := mul_one _
    rw [h1, readout_witness h₀₁ (sum_diff _ _)]
    simp [diff, h₀₁.symm, h₀₂, h₁₂, ho]

end Pair

/-! ### The rows that the first layer reads -/

section Read

/-- `read_span`: the rows `w E P ⊙ s` of all timesteps span everything. -/
theorem read_span [DecidableEq T] (hN : N.InScope) (hT : N.d ≤ Fintype.card T + 1) :
    Generically fun p : Point N T => ∀ c : Fin N.d → ℝ, (∀ (j : T) (w : Fin N.dIn → ℝ),
      (w ᵥ* mE p.1 ᵥ* centering (Fin N.d) * p.2 0 (some j)) ⬝ᵥ c = 0) → c = 0 := by
  have hd := hN.le_d
  refine ((scale_span hT).and (E_cols hd hN.two_le_dIn)).mono fun p hp c hc => ?_
  obtain ⟨h1, h2⟩ := hp
  -- if `(w E P) ⊙ c` has a zero entry, then it is zero
  have h3 : ∀ (w : Fin N.dIn → ℝ) (x y : Fin N.d),
      (w ᵥ* (mE p.1 * centering (Fin N.d))) x * c x = 0 →
        (w ᵥ* (mE p.1 * centering (Fin N.d))) y * c y = 0 := by
    intro w x y hx
    refine congrFun (h1 x (fun a => (w ᵥ* (mE p.1 * centering (Fin N.d))) a * c a) hx
      fun j => ?_) y
    rw [← hc j w, Matrix.vecMul_vecMul]
    exact Finset.sum_congr rfl fun a _ => by
      show p.2 0 (some j) a * (_ * c a) = _ * p.2 0 (some j) a * c a
      ring
  -- so `c` is zero at every coordinate `y`: compare with another coordinate `x`
  funext y
  by_contra hy
  obtain ⟨x, hx, -⟩ := exists_third (by omega) y y
  have h4 : ∀ a a', (mE p.1 * centering (Fin N.d)) a' x * (mE p.1 * centering (Fin N.d)) a y
      = (mE p.1 * centering (Fin N.d)) a x * (mE p.1 * centering (Fin N.d)) a' y := by
    intro a a'
    have h5 := h3 ((mE p.1 * centering (Fin N.d)) a' x • Pi.single a 1
      - (mE p.1 * centering (Fin N.d)) a x • Pi.single a' 1) x y (by
        simp only [Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.single_one_vecMul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
        ring)
    simp only [Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.single_one_vecMul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.row_apply] at h5
    exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right hy)
  -- the columns `x` and `y` of `E P` would be dependent
  have h6 := h2 x y hx
  refine h6.ne_zero 0 (funext fun a' => ?_)
  refine neg_eq_zero.1 ((LinearIndependent.pair_iff.1 h6
    ((mE p.1 * centering (Fin N.d)) a' y) (-(mE p.1 * centering (Fin N.d)) a' x)
      (funext fun a => ?_)).2)
  show (mE p.1 * centering (Fin N.d)) a' y * (mE p.1 * centering (Fin N.d)) a x
    + -(mE p.1 * centering (Fin N.d)) a' x * (mE p.1 * centering (Fin N.d)) a y = 0
  linear_combination -h4 a a'

/-- `read_diag`: the squares of the queries of a head at these rows span everything. -/
theorem read_diag [DecidableEq T] (hN : N.InScope) (hT : N.d ≤ Fintype.card T + 1) :
    Generically fun p : Point N T => ∀ b i (ξ : N.Head → ℝ), (∀ (j : T) (w : Fin N.dIn → ℝ),
      ∑ x, ξ x * ((w ᵥ* mE p.1 ᵥ* centering (Fin N.d) * p.2 0 (some j)) ᵥ* mWQ p.1 b i) x ^ 2
        = 0) → ξ = 0 := by
  refine .all fun b => .all fun i => ?_
  have hI := hN.two_le_dIn
  -- a coordinate `a₀` of another head
  obtain ⟨i', hi'⟩ := exists_other hN.two_le_H i
  let a₀ : Fin N.d := slot N (i', (⟨0, hN.p_pos⟩, 0))
  obtain ⟨ψ, hψ, hψ₀⟩ := exists_place hT a₀
  let w : Fin N.dIn → ℝ := fun a => if a = ⟨0, by omega⟩ then 1 else 0
  -- the row `𝟏 - d e_{a₀}` has the sum zero
  let r : Fin N.d → ℝ := fun a => 1 - N.d * if a = a₀ then 1 else 0
  have hr : ∑ a, r a = 0 := by
    simp [r, Finset.sum_sub_distrib]
  refine (generically_matrix (A := fun p : Point N T => Matrix.of fun (j : T) x =>
    ((w ᵥ* mE p.1 ᵥ* centering (Fin N.d) * p.2 0 (some j)) ᵥ* mWQ p.1 b i) x ^ 2)
    (fun j x => ?_) (fun e => match e with
      | .E _ a => r a
      | .WQ _ i a x => block N i a x
      | _ => 0, fun _ j a => if ψ a = j then 1 else 0) fun ξ hξ => ?_).mono
        fun p hp ξ hξ => hp ξ (funext fun j => (Finset.sum_congr rfl fun x _ =>
          mul_comm _ _).trans (hξ j w))
  · simp only [mE, mWQ, Matrix.of_apply, Matrix.vecMul, dotProduct, Pi.mul_apply]
    fun_prop
  · funext x
    -- the coordinate `x` of the head `i` belongs to a timestep `j`
    have hx : slot N (i, x) ≠ a₀ := fun h => hi' (slot_eq.1 h).1
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 fun h => hx (hψ (h.trans hψ₀.symm))
    have h1 : (w ᵥ* Matrix.of fun (_ : Fin N.dIn) a => r a) = r := by
      funext a
      show ∑ x, w x * r a = _
      simp [w]
    have h2 : ∀ x', ((w ᵥ* (Matrix.of fun (_ : Fin N.dIn) a => r a) ᵥ* centering (Fin N.d)
        * fun a => if ψ a = some j then 1 else 0) ᵥ* block N i) x' = if x' = x then 1 else 0 := by
      intro x'
      have hx' : slot N (i, x') ≠ a₀ := fun h => hi' (slot_eq.1 h).1
      rw [vecMul_block, h1, vecMul_centering_eq hr]
      simp [r, hx', ← hj, hψ.eq_iff]
    have h3 : ∑ x', ((w ᵥ* (Matrix.of fun (_ : Fin N.dIn) a => r a) ᵥ* centering (Fin N.d)
        * fun a => if ψ a = some j then 1 else 0) ᵥ* block N i) x' ^ 2 * ξ x' = 0 := congrFun hξ j
    simp only [h2] at h3
    simpa using h3

/-- `read_out`: a row `w E P ⊙ s_j` that is not orthogonal to `1/s_0`. -/
theorem read_out (hN : N.InScope) : Generically fun p : Point N T => ∀ j : T,
    ∃ w : Fin N.dIn → ℝ,
      (w ᵥ* mE p.1 ᵥ* centering (Fin N.d) * p.2 0 (some j)) ⬝ᵥ (p.2 0 none)⁻¹ ≠ 0 := by
  refine .all fun j => ?_
  have hI := hN.two_le_dIn
  obtain ⟨a₀, a₁, a₂, x₀, o₀, o₁, h₀₁, -⟩ := exists_indices hN
  let w : Fin N.dIn → ℝ := fun a => if a = ⟨0, by omega⟩ then 1 else 0
  -- the scalar product times all entries of `s_0`
  refine (mod_ne.and (generically_ne_zero (G := fun p : Point N T =>
    ∑ a, (w ᵥ* mE p.1 ᵥ* centering (Fin N.d) * p.2 0 (some j)) a
      * ∏ a' ∈ Finset.univ.erase a, p.2 0 none a') ?_
    (x₀ := (fun e => match e with
      | .E _ a => diff a₀ a₁ a
      | _ => 0, fun _ j a => j.elim 1 fun _ => if a = a₀ then 1 else 0)) ?_)).mono
        fun p hp => ⟨w, fun h => hp.2 ?_⟩
  · simp only [mE, Matrix.of_apply, Matrix.vecMul, dotProduct, Pi.mul_apply]
    fun_prop
  · have h1 : (w ᵥ* Matrix.of fun (_ : Fin N.dIn) a => diff a₀ a₁ a) = diff a₀ a₁ := by
      funext a
      show ∑ x, w x * diff a₀ a₁ a = _
      simp [w]
    show ∑ a, (w ᵥ* (Matrix.of fun (_ : Fin N.dIn) a => diff a₀ a₁ a) ᵥ* centering (Fin N.d)) a
      * (if a = a₀ then 1 else 0) * ∏ a' ∈ Finset.univ.erase a, (1 : ℝ) ≠ 0
    rw [h1, vecMul_centering_eq (sum_diff _ _)]
    simp [diff, h₀₁]
  · -- `∏_{a' ≠ a} s_{a'} = (∏ s) / s_a`
    have h1 : ∀ a, ∏ a' ∈ Finset.univ.erase a, p.2 0 none a'
        = (p.2 0 none)⁻¹ a * ∏ a', p.2 0 none a' := fun a => by
      rw [← Finset.mul_prod_erase Finset.univ (p.2 0 none) (Finset.mem_univ a), Pi.inv_apply,
        inv_mul_cancel_left₀ (hp.1 0 none a)]
    simp only [h1, ← mul_assoc, ← Finset.sum_mul]
    exact mul_eq_zero_of_left h _

end Read

/-! ### The states that the first layer reaches -/

section Fill

/-- `fill_image`: a target token that attends to a text token takes all states. -/
theorem fill_image (hN : N.InScope) : Generically fun p : Point N T => ∀ b (j : T)
    (y : Fin N.d → ℝ), ∃ (w : Fin N.dIn → ℝ) (z : Fin N.d → ℝ), y = w ᵥ* mE p.1
      + (z ᵥ* centering (Fin N.d) * p.2 0 none) ᵥ* ∑ i, headGate p.1 b i (p.2 1 (some j)) := by
  have hI := hN.two_le_dIn
  refine .all fun b => .all fun j => (generically_matrix (A := fun p : Point N T =>
    Matrix.fromRows (mE p.1) (centering (Fin N.d) * diagonal (p.2 0 none)
      * ∑ i, headGate p.1 b i (p.2 1 (some j)))) (fun a x => ?_)
    (fun e => match e with
      | .E _ _ => 1
      | .WV _ i a x => block N i a x
      | .WO _ i x a => block N i a x
      | _ => 0, fun _ _ _ => 1) fun v hv => ?_).mono fun p hp y => ?_
  · rcases a with a | a
    · simp only [Matrix.fromRows_apply_inl, mE, Matrix.of_apply]
      fun_prop
    · simp only [Matrix.fromRows_apply_inr, headGate, Matrix.mul_apply, Matrix.sum_apply, mWV, mWO,
        Matrix.of_apply]
      fun_prop
  · -- `P v = 0` and `𝟏^⊤ v = 0`
    rw [Matrix.fromRows_mulVec] at hv
    have h1 : ∑ x, v x = 0 := by
      have h2 : ∑ x, (1 : ℝ) * v x = 0 := congrFun hv (Sum.inl ⟨0, by omega⟩)
      simpa using h2
    have h2 : (centering (Fin N.d) * diagonal (fun _ : Fin N.d => (1 : ℝ))
        * ∑ i, block N i * (block N i)ᵀ * diagonal (fun _ : Fin N.d => (1 : ℝ))) *ᵥ v = 0 :=
      funext fun a => congrFun hv (Sum.inr a)
    simp only [Matrix.diagonal_one, Matrix.mul_one, sum_block] at h2
    rwa [centering_mulVec_eq h1] at h2
  · -- a left inverse gives the two rows
    obtain ⟨B, hB⟩ := exists_left_inverse hp
    refine ⟨(y ᵥ* B) ∘ Sum.inl, (y ᵥ* B) ∘ Sum.inr, ?_⟩
    have h1 : ∀ z : Fin N.d → ℝ, z ᵥ* centering (Fin N.d) * p.2 0 none
        = z ᵥ* centering (Fin N.d) ᵥ* diagonal (p.2 0 none) := fun z => by
      funext a
      rw [Matrix.vecMul_diagonal, Pi.mul_apply]
    rw [h1, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc (centering _),
      ← Matrix.vecMul_fromRows, Matrix.vecMul_vecMul, hB, Matrix.vecMul_one]

/-- `fill_text`: a text token that attends to itself takes all states near zero. -/
theorem fill_text : Generically fun p : Point N T => ∀ b, IsUnit (1 + (Real.sqrt N.ε)⁻¹
    • (centering (Fin N.d) * diagonal (p.2 0 none) * ∑ i, headGate p.1 b i (p.2 1 none))) := by
  refine .all fun b => (generically_ne_zero (G := fun p : Point N T => (1 + (Real.sqrt N.ε)⁻¹
    • (centering (Fin N.d) * diagonal (p.2 0 none)
      * ∑ i, headGate p.1 b i (p.2 1 none))).det) ?_ (x₀ := 0) ?_).mono fun p hp =>
        (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hp)
  · simp only [Matrix.det_apply', Matrix.add_apply, Matrix.smul_apply, headGate, Matrix.mul_apply,
      Matrix.sum_apply, mWV, mWO, Matrix.of_apply, smul_eq_mul]
    fun_prop
  · -- at the point zero the matrix is the identity
    have h1 : ∀ i, headGate (0 : N.Wts) b i ((0 : Fin 5 → Option T → Fin N.d → ℝ) 1 none) = 0 :=
      fun i => by
        have h2 : mWV (0 : N.Wts) b i = 0 := rfl
        rw [headGate, h2, Matrix.zero_mul, Matrix.zero_mul]
    show (1 + (Real.sqrt N.ε)⁻¹ • (centering (Fin N.d)
      * diagonal ((0 : Fin 5 → Option T → Fin N.d → ℝ) 0 none)
      * ∑ i, headGate (0 : N.Wts) b i ((0 : Fin 5 → Option T → Fin N.d → ℝ) 1 none))).det ≠ 0
    simp only [h1, Finset.sum_const_zero, Matrix.mul_zero, smul_zero, add_zero, Matrix.det_one]
    exact one_ne_zero

end Fill

/-! ### The hidden units -/

/-- `value_indep`: the rows `1/s'` of two timesteps and a value column are independent. -/
theorem value_indep [DecidableEq T] (hN : N.InScope) : Generically fun p : Point N T =>
    ∀ b (j₁ j₂ : T), j₁ ≠ j₂ → ∀ a, LinearIndependent ℝ
      ![(p.2 2 (some j₁))⁻¹, (p.2 2 (some j₂))⁻¹, (mValue p.1 b)ᵀ a] := by
  refine .all fun b => .all fun j₁ => .all fun j₂ => generically_imp fun hj => .all fun a => ?_
  obtain ⟨a₀, a₁, a₂, x₀, o₀, o₁, h₀₁, h₀₂, h₁₂, -⟩ := exists_indices hN
  -- the three rows times the entries of both scales
  refine (mod_ne.and (generically_li (f := fun p : Point N T =>
    ![p.2 2 (some j₂), p.2 2 (some j₁),
      (mValue p.1 b)ᵀ a * p.2 2 (some j₁) * p.2 2 (some j₂)]) (fun k x => ?_)
    (fun e => match e with
      | .value _ x _ => if x = a₀ then 1 else 0
      | _ => 0, fun _ j x => if x = a₀ then 1 else if x = a₁ then (if j = some j₁ then 1 else 0)
        else if j = some j₂ then 1 else 0)
    ?_)).mono fun p hp => ?_
  · fin_cases k <;>
    · simp only [mValue, Matrix.of_apply, Pi.mul_apply, Matrix.transpose_apply, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
      fun_prop
  · refine li_three a₂ a₁ a₀ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [mValue, h₀₁.symm, h₀₂.symm, h₁₂.symm, hj]
  -- a relation of the rows `1/s'` is one of these rows
  refine Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hp.2 g ?_
  rw [Fin.sum_univ_three] at hg ⊢
  funext x
  have h1 : g 0 * (p.2 2 (some j₁) x)⁻¹ + g 1 * (p.2 2 (some j₂) x)⁻¹
      + g 2 * (mValue p.1 b)ᵀ a x = 0 := congrFun hg x
  have h2 := hp.1 2 (some j₁) x
  have h3 := hp.1 2 (some j₂) x
  show g 0 * p.2 2 (some j₂) x + g 1 * p.2 2 (some j₁) x
    + g 2 * ((mValue p.1 b)ᵀ a x * p.2 2 (some j₁) x * p.2 2 (some j₂) x) = 0
  field_simp at h1
  linear_combination h1

end Diffusion.Qwen21.Design.GenericFields
