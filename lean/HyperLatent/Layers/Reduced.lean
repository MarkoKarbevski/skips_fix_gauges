import HyperLatent.PaperForms
import HyperLatent.Layers.Inside
import HyperLatent.Latent.NormalForm
import SkipsLean.Lossless.ExplicitGated

/-!
# The reduction inside a layer: which entries it fixes

Paper, Proposition 1 (the normal form) for MLA, and, for the other layers, "the reductions of
Karbevski and Mijoski (2026, Appendix B) inside the other layers": the first `d_h` rows of `W_Q,i`
and of `W_V,i` of an attention head become the identity, or with rotary embeddings the first row of
`W_Q,i` becomes `(1, 0, …, 1, 0)` and the first `d_h` rows of `W_V,i` the identity; the first entry
of `e_j` becomes `1` for every hidden unit of a gated layer; and nothing is fixed in `tanh` and GELU
layers.

The entries are described as in `HyperLatent/Manifold/Reduction.lean`: a type of places, the number
at a place, and for every place the number at which it is fixed, if it is. The coordinates of a
rotary part of width `2p` are the pairs `(c, j)`, in the order `(0, 0), (0, 1), (1, 0), …`.

* `PaperLayer.Entry`, `PaperLayer.entry`: the places, and the numbers at them;
  `PaperLayer.entry_injective`: the weights are given by these numbers;
* `PaperLayer.fixed`: the places that the reduction fixes, with their values;
  `PaperLayer.card_fixed`: their number is that of the layer symmetries;
* `PaperLayer.Reduced`: the weights have these values.
* `fixedReadout`, `ReducedReadout`: the same for the readout, which the change of basis (2) reduces
  (`ae_exists_reducedReadout`).
* `PaperLayer.ae_exists_reduced`: in the basis in which the readout is reduced, the symmetries
  inside a layer lead to weights with all fixed entries, for almost all weights.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-- The number of the coordinate `(c, j)` of a rotary part: `2c + j`. -/
def rotIdx {p : ℕ} (k : Fin p × Fin 2) : ℕ := 2 * (k.1 : ℕ) + k.2

/-- The entry of an identity matrix, for the first rows: `1` if both numbers agree and `0`
otherwise. -/
def idEntry (a b : ℕ) : ℝ := if a = b then 1 else 0

/-- **The fixed entries of the top block** of a matrix that writes a latent of width `m`: the
entries of the first `m` rows are those of the identity without normalization of the latent, and
with RMSNorm those above the diagonal are `0`. -/
def fixedTop (ν : Normalization) (m a b : ℕ) : Option ℝ :=
  match ν with
  | .none => if a < m then some (idEntry a b) else none
  | .rms _ => if a < b then some 0 else none

/-! ### Counting places -/

/-- The number that a place adds to the count of the fixed places: `1` if it is fixed. -/
private def countPlace_red (o : Option ℝ) : ℕ := if o.isSome then 1 else 0

/-- A place that is fixed exactly under the condition `c` counts `1` under `c`. -/
private theorem countPlace_ite_red (c : Prop) [Decidable c] (x : ℝ) :
    countPlace_red (if c then some x else none) = if c then 1 else 0 := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-- `m` of the numbers `0, …, n - 1` are smaller than `m ≤ n`. -/
private theorem sum_lt_red {m n : ℕ} (h : m ≤ n) :
    ∑ a : Fin n, (if (a : ℕ) < m then 1 else 0 : ℕ) = m := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if a < m then 1 else 0) n, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul, mul_one]
  have h1 : (Finset.range n).filter (· < m) = Finset.range m := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h1, Finset.card_range]

/-- The entries of the first `m` rows of a matrix with `n ≥ m` rows. -/
private theorem sum_rows_red {m n : ℕ} (h : m ≤ n) (k : Type) [Fintype k] :
    ∑ e : Fin n × k, (if (e.1 : ℕ) < m then 1 else 0 : ℕ) = m * Fintype.card k := by
  rw [Fintype.sum_prod_type_right]
  simp only [sum_lt_red h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact mul_comm _ _

/-- The entries of the first row. -/
private theorem sum_row_zero_red {n : ℕ} (h : 1 ≤ n) (k : Type) [Fintype k] :
    ∑ e : Fin n × k, (if (e.1 : ℕ) = 0 then 1 else 0 : ℕ) = Fintype.card k := by
  simpa only [Nat.lt_one_iff, one_mul] using sum_rows_red h k

/-- The entries above the diagonal of a matrix with `n` rows and `m ≤ n` columns: `m (m - 1)/2`. -/
private theorem sum_above_red {m n : ℕ} (h : m ≤ n) :
    ∑ e : Fin n × Fin m, (if (e.1 : ℕ) < e.2 then 1 else 0 : ℕ) = m * (m - 1) / 2 := by
  -- column `b` has `b` entries above the diagonal
  rw [Fintype.sum_prod_type_right]
  have h1 : ∀ b : Fin m, ∑ a : Fin n, (if (a : ℕ) < b then 1 else 0 : ℕ) = b :=
    fun b => sum_lt_red (b.isLt.le.trans h)
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun b => b) m, Finset.sum_range_id]

/-- **The number of the fixed entries of a top block** is that of Proposition 1. -/
private theorem sum_fixedTop_red (ν : Normalization) {m n : ℕ} (h : m ≤ n) :
    ∑ e : Fin n × Fin m, countPlace_red (fixedTop ν m e.1 e.2) = ν.dim m := by
  cases ν with
  | none =>
    simp only [fixedTop, countPlace_ite_red, sum_rows_red h, Fintype.card_fin]
    exact (pow_two m).symm
  | rms ε =>
    simp only [fixedTop, countPlace_ite_red]
    exact sum_above_red h

/-- The sum over the places of a family of `H` matrices. -/
private theorem sum_heads_red (H : ℕ) (n k : Type) [Fintype n] [Fintype k] (f : n × k → ℕ) :
    ∑ e : Fin H × n × k, f e.2 = H * ∑ e, f e := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### The places and the fixed entries of a layer -/

namespace PaperLayer

variable {T : ℕ}

/-- **The places of the entries of the weights** of a layer in a network of width `d`. -/
def Entry (d : ℕ) : PaperLayer → Type
  | attention H dh => ((Fin H × Fin d × Fin dh) ⊕ (Fin H × Fin d × Fin dh)
      ⊕ (Fin H × Fin d × Fin dh)) ⊕ ((Fin H × Fin dh) × Fin d)
  | rotary H p _ϑ => ((Fin H × Fin d × (Fin p × Fin 2)) ⊕ (Fin H × Fin d × (Fin p × Fin 2))
      ⊕ (Fin H × Fin d × (Fin p × Fin 2))) ⊕ ((Fin H × (Fin p × Fin 2)) × Fin d)
  | tanh m => (Fin d × Fin m) ⊕ (Fin m × Fin d)
  | gelu m => (Fin d × Fin m) ⊕ (Fin m × Fin d)
  | swiglu m => ((Fin d × Fin m) ⊕ (Fin d × Fin m)) ⊕ (Fin m × Fin d)
  | geglu m => ((Fin d × Fin m) ⊕ (Fin d × Fin m)) ⊕ (Fin m × Fin d)
  | mla H dh dc dc' p _ϑ _ν _ν' =>
      MlaPlace (Fin d) (Fin H) (Fin dh) (Fin dc) (Fin dc') (Fin p × Fin 2)
        ⊕ ((Fin H × Fin dh) × Fin d)
  | mlaDirect H dh dc p _ϑ _ν =>
      DirectPlace (Fin d) (Fin H) (Fin dh) (Fin dc) (Fin p × Fin 2) ⊕ ((Fin H × Fin dh) × Fin d)

instance (d : ℕ) : (κ : PaperLayer) → Fintype (κ.Entry d)
  | attention H dh => inferInstanceAs (Fintype (((Fin H × Fin d × Fin dh) ⊕ (Fin H × Fin d × Fin dh)
      ⊕ (Fin H × Fin d × Fin dh)) ⊕ ((Fin H × Fin dh) × Fin d)))
  | rotary H p _ϑ => inferInstanceAs (Fintype (((Fin H × Fin d × (Fin p × Fin 2))
      ⊕ (Fin H × Fin d × (Fin p × Fin 2)) ⊕ (Fin H × Fin d × (Fin p × Fin 2)))
      ⊕ ((Fin H × (Fin p × Fin 2)) × Fin d)))
  | tanh m => inferInstanceAs (Fintype ((Fin d × Fin m) ⊕ (Fin m × Fin d)))
  | gelu m => inferInstanceAs (Fintype ((Fin d × Fin m) ⊕ (Fin m × Fin d)))
  | swiglu m => inferInstanceAs (Fintype (((Fin d × Fin m) ⊕ (Fin d × Fin m)) ⊕ (Fin m × Fin d)))
  | geglu m => inferInstanceAs (Fintype (((Fin d × Fin m) ⊕ (Fin d × Fin m)) ⊕ (Fin m × Fin d)))
  | mla H dh dc dc' p _ϑ _ν _ν' => inferInstanceAs (Fintype
      (MlaPlace (Fin d) (Fin H) (Fin dh) (Fin dc) (Fin dc') (Fin p × Fin 2)
        ⊕ ((Fin H × Fin dh) × Fin d)))
  | mlaDirect H dh dc p _ϑ _ν => inferInstanceAs (Fintype
      (DirectPlace (Fin d) (Fin H) (Fin dh) (Fin dc) (Fin p × Fin 2) ⊕ ((Fin H × Fin dh) × Fin d)))

/-- **The number at a place** of the weights of the layer: for attention the matrices `W_Q,i`,
`W_K,i`, `W_V,i` and the write, for MLP layers the columns `g_j` (and `e_j`) and the write, and for
MLA the places of `HyperLatent/Latent/NormalForm.lean` and the write. -/
def entry (d : ℕ) (sees : Fin T → Fin T → Prop) [DecidableRel sees] :
    (κ : PaperLayer) → ((κ.kind sees).spec (Fin d)).Wt → κ.Entry d → ℝ
  | attention _H _dh => fun q e => match e with
      | .inl (.inl (i, a, b)) => q.1.1 i a b
      | .inl (.inr (.inl (i, a, b))) => q.1.2.1 i a b
      | .inl (.inr (.inr (i, a, b))) => q.1.2.2 i a b
      | .inr (p, a) => q.2 p a
  | rotary _H _p _ϑ => fun q e => match e with
      | .inl (.inl (i, a, b)) => q.1.1 i a b
      | .inl (.inr (.inl (i, a, b))) => q.1.2.1 i a b
      | .inl (.inr (.inr (i, a, b))) => q.1.2.2 i a b
      | .inr (p, a) => q.2 p a
  | tanh m => fun (q : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ) e => match e with
      | .inl (a, j) => q.1 a j
      | .inr (j, a) => q.2 j a
  | gelu m => fun (q : Matrix (Fin d) (Fin m) ℝ × Matrix (Fin m) (Fin d) ℝ) e => match e with
      | .inl (a, j) => q.1 a j
      | .inr (j, a) => q.2 j a
  | swiglu _m => fun q e => match e with
      | .inl (.inl (a, j)) => q.1.1 a j
      | .inl (.inr (a, j)) => q.1.2 a j
      | .inr (j, a) => q.2 j a
  | geglu _m => fun q e => match e with
      | .inl (.inl (a, j)) => q.1.1 a j
      | .inl (.inr (a, j)) => q.1.2 a j
      | .inr (j, a) => q.2 j a
  | mla _H _dh _dc _dc' _p _ϑ _ν _ν' => fun q e => match e with
      | .inl e => mlaEntry q.1 e
      | .inr (p, a) => q.2 p a
  | mlaDirect _H _dh _dc _p _ϑ _ν => fun q e => match e with
      | .inl e => directEntry q.1 e
      | .inr (p, a) => q.2 p a

/-- **The places that the reduction fixes, with their values.** -/
def fixed (d : ℕ) : (κ : PaperLayer) → κ.Entry d → Option ℝ
  | attention _H dh => fun e => match e with
      | .inl (.inl (_, a, b)) => if (a : ℕ) < dh then some (idEntry a b) else none
      | .inl (.inr (.inl _)) => none
      | .inl (.inr (.inr (_, a, b))) => if (a : ℕ) < dh then some (idEntry a b) else none
      | .inr _ => none
  | rotary _H p _ϑ => fun e => match e with
      | .inl (.inl (_, a, b)) => if (a : ℕ) = 0 then some (if b.2 = 0 then 1 else 0) else none
      | .inl (.inr (.inl _)) => none
      | .inl (.inr (.inr (_, a, b))) =>
          if (a : ℕ) < 2 * p then some (idEntry a (rotIdx b)) else none
      | .inr _ => none
  | tanh _m => fun _ => none
  | gelu _m => fun _ => none
  | swiglu _m => fun e => match e with
      | .inl (.inr (a, _)) => if (a : ℕ) = 0 then some 1 else none
      | _ => none
  | geglu _m => fun e => match e with
      | .inl (.inr (a, _)) => if (a : ℕ) = 0 then some 1 else none
      | _ => none
  | mla _H dh dc dc' _p _ϑ ν ν' => fun e => match e with
      | .inl (.inl (a, b)) => fixedTop ν dc a b
      | .inl (.inr (.inl (a, b))) => fixedTop ν' dc' a b
      | .inl (.inr (.inr (.inl (a, b)))) =>
          if (a : ℕ) = 0 then some (if b.2 = 0 then 1 else 0) else none
      | .inl (.inr (.inr (.inr (.inl (_, a, b))))) =>
          if (a : ℕ) < dh then some (idEntry a b) else none
      | .inl (.inr (.inr (.inr (.inr (.inr (.inl (_, a, b))))))) =>
          if (a : ℕ) < dh then some (idEntry a b) else none
      | _ => none
  | mlaDirect _H dh dc _p _ϑ ν => fun e => match e with
      | .inl (.inl (a, b)) => fixedTop ν dc a b
      | .inl (.inr (.inl (a, b))) => if (a : ℕ) = 0 then some (if b.2 = 0 then 1 else 0) else none
      | .inl (.inr (.inr (.inl (_, a, b)))) => if (a : ℕ) < dh then some (idEntry a b) else none
      | .inl (.inr (.inr (.inr (.inr (.inl (_, a, b)))))) =>
          if (a : ℕ) < dh then some (idEntry a b) else none
      | _ => none

/-- **The weights `q` have the fixed entries of the reduction.** -/
def Reduced (d : ℕ) (sees : Fin T → Fin T → Prop) [DecidableRel sees] (κ : PaperLayer)
    (q : ((κ.kind sees).spec (Fin d)).Wt) : Prop :=
  ∀ e c, κ.fixed d e = some c → κ.entry d sees q e = c

variable {d : ℕ} {sees : Fin T → Fin T → Prop} [DecidableRel sees] {t : Fin T}

/-- The weights of a layer are given by the numbers at its places. -/
theorem entry_injective (κ : PaperLayer) : Function.Injective (κ.entry d sees) := by
  intro q q' h
  have h' : ∀ e, κ.entry d sees q e = κ.entry d sees q' e := congrFun h
  cases κ with
  | attention H dh =>
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · exact funext fun i => funext fun a => funext fun b => h' (.inl (.inl (i, a, b)))
    · exact funext fun i => funext fun a => funext fun b => h' (.inl (.inr (.inl (i, a, b))))
    · exact funext fun i => funext fun a => funext fun b => h' (.inl (.inr (.inr (i, a, b))))
    · exact funext fun p => funext fun a => h' (.inr (p, a))
  | rotary H p ϑ =>
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · exact funext fun i => funext fun a => funext fun b => h' (.inl (.inl (i, a, b)))
    · exact funext fun i => funext fun a => funext fun b => h' (.inl (.inr (.inl (i, a, b))))
    · exact funext fun i => funext fun a => funext fun b => h' (.inl (.inr (.inr (i, a, b))))
    · exact funext fun p => funext fun a => h' (.inr (p, a))
  | tanh m =>
    exact Prod.ext (funext fun a => funext fun j => h' (.inl (a, j)))
      (funext fun j => funext fun a => h' (.inr (j, a)))
  | gelu m =>
    exact Prod.ext (funext fun a => funext fun j => h' (.inl (a, j)))
      (funext fun j => funext fun a => h' (.inr (j, a)))
  | swiglu m =>
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact funext fun a => funext fun j => h' (.inl (.inl (a, j)))
    · exact funext fun a => funext fun j => h' (.inl (.inr (a, j)))
    · exact funext fun j => funext fun a => h' (.inr (j, a))
  | geglu m =>
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact funext fun a => funext fun j => h' (.inl (.inl (a, j)))
    · exact funext fun a => funext fun j => h' (.inl (.inr (a, j)))
    · exact funext fun j => funext fun a => h' (.inr (j, a))
  | mla H dh dc dc' p ϑ ν ν' =>
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_
      (Prod.ext ?_ ?_)))))) ?_
    · exact funext fun a => funext fun b => h' (.inl (.inl (a, b)))
    · exact funext fun a => funext fun b => h' (.inl (.inr (.inl (a, b))))
    · exact funext fun a => funext fun b => h' (.inl (.inr (.inr (.inl (a, b)))))
    · exact funext fun i => funext fun a => funext fun b =>
        h' (.inl (.inr (.inr (.inr (.inl (i, a, b))))))
    · exact funext fun i => funext fun a => funext fun b =>
        h' (.inl (.inr (.inr (.inr (.inr (.inl (i, a, b)))))))
    · exact funext fun i => funext fun a => funext fun b =>
        h' (.inl (.inr (.inr (.inr (.inr (.inr (.inl (i, a, b))))))))
    · exact funext fun i => funext fun a => funext fun b =>
        h' (.inl (.inr (.inr (.inr (.inr (.inr (.inr (i, a, b))))))))
    · exact funext fun p => funext fun a => h' (.inr (p, a))
  | mlaDirect H dh dc p ϑ ν =>
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))) ?_
    · exact funext fun a => funext fun b => h' (.inl (.inl (a, b)))
    · exact funext fun a => funext fun b => h' (.inl (.inr (.inl (a, b))))
    · exact funext fun i => funext fun a => funext fun b =>
        h' (.inl (.inr (.inr (.inl (i, a, b)))))
    · exact funext fun i => funext fun a => funext fun b =>
        h' (.inl (.inr (.inr (.inr (.inl (i, a, b))))))
    · exact funext fun i => funext fun a => funext fun b =>
        h' (.inl (.inr (.inr (.inr (.inr (.inl (i, a, b)))))))
    · exact funext fun i => funext fun a => funext fun b =>
        h' (.inl (.inr (.inr (.inr (.inr (.inr (i, a, b)))))))
    · exact funext fun p => funext fun a => h' (.inr (p, a))

/-- The number of the elements of a type that is the type `B` by definition. -/
private theorem card_eq_red {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) {n : ℕ}
    (h : Fintype.card B = n) : Fintype.card A = n := (Fintype.card_congr e).trans h

/-- The number of the places is the number of parameters of the layer. -/
theorem card_entry (κ : PaperLayer) : Fintype.card (κ.Entry d) = κ.params d := by
  cases κ with
  | attention H dh =>
    refine card_eq_red (B := ((Fin H × Fin d × Fin dh) ⊕ (Fin H × Fin d × Fin dh)
      ⊕ (Fin H × Fin d × Fin dh)) ⊕ ((Fin H × Fin dh) × Fin d)) (Equiv.refl _) ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, params]
    ring
  | rotary H p ϑ =>
    refine card_eq_red (B := ((Fin H × Fin d × (Fin p × Fin 2)) ⊕ (Fin H × Fin d × (Fin p × Fin 2))
      ⊕ (Fin H × Fin d × (Fin p × Fin 2))) ⊕ ((Fin H × (Fin p × Fin 2)) × Fin d)) (Equiv.refl _) ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, params]
    ring
  | tanh m =>
    refine card_eq_red (B := (Fin d × Fin m) ⊕ (Fin m × Fin d)) (Equiv.refl _) ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, params]
    ring
  | gelu m =>
    refine card_eq_red (B := (Fin d × Fin m) ⊕ (Fin m × Fin d)) (Equiv.refl _) ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, params]
    ring
  | swiglu m =>
    refine card_eq_red (B := ((Fin d × Fin m) ⊕ (Fin d × Fin m)) ⊕ (Fin m × Fin d))
      (Equiv.refl _) ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, params]
    ring
  | geglu m =>
    refine card_eq_red (B := ((Fin d × Fin m) ⊕ (Fin d × Fin m)) ⊕ (Fin m × Fin d))
      (Equiv.refl _) ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, params]
    ring
  | mla H dh dc dc' p ϑ ν ν' =>
    refine card_eq_red (B := MlaPlace (Fin d) (Fin H) (Fin dh) (Fin dc) (Fin dc') (Fin p × Fin 2)
      ⊕ ((Fin H × Fin dh) × Fin d)) (Equiv.refl _) ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, params]
    ring
  | mlaDirect H dh dc p ϑ ν =>
    refine card_eq_red (B := DirectPlace (Fin d) (Fin H) (Fin dh) (Fin dc) (Fin p × Fin 2)
      ⊕ ((Fin H × Fin dh) × Fin d)) (Equiv.refl _) ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, params]
    ring

omit [DecidableRel sees] in
/-- **The reduction fixes as many entries as the layer has layer symmetries.** -/
theorem card_fixed {κ : PaperLayer} (h : κ.InScope d sees t) (hd : 1 ≤ d) :
    (Finset.univ.filter fun e => (κ.fixed d e).isSome).card = κ.sym := by
  rw [Finset.card_filter]
  change ∑ e : κ.Entry d, countPlace_red (κ.fixed d e) = _
  have hnone : countPlace_red none = 0 := rfl
  cases κ with
  | attention H dh =>
    change ∑ e : ((Fin H × Fin d × Fin dh) ⊕ (Fin H × Fin d × Fin dh)
      ⊕ (Fin H × Fin d × Fin dh)) ⊕ ((Fin H × Fin dh) × Fin d), _ = _
    -- the first `d_h` rows of `W_Q,i` and of `W_V,i`
    have h1 := sum_heads_red H (Fin d) (Fin dh) fun e => if (e.1 : ℕ) < dh then 1 else 0
    rw [sum_rows_red h.1, Fintype.card_fin] at h1
    simp only [Fintype.sum_sum_type, fixed, countPlace_ite_red, h1, hnone, Finset.sum_const_zero,
      sym]
    ring
  | rotary H p ϑ =>
    change ∑ e : ((Fin H × Fin d × (Fin p × Fin 2)) ⊕ (Fin H × Fin d × (Fin p × Fin 2))
      ⊕ (Fin H × Fin d × (Fin p × Fin 2))) ⊕ ((Fin H × (Fin p × Fin 2)) × Fin d), _ = _
    -- the first row of `W_Q,i` and the first `d_h` rows of `W_V,i`
    have h1 := sum_heads_red H (Fin d) (Fin p × Fin 2) fun e => if (e.1 : ℕ) < 2 * p then 1 else 0
    have h2 := sum_heads_red H (Fin d) (Fin p × Fin 2) fun e => if (e.1 : ℕ) = 0 then 1 else 0
    rw [sum_rows_red h.1] at h1
    rw [sum_row_zero_red hd] at h2
    simp only [Fintype.sum_sum_type, fixed, countPlace_ite_red, h1, h2, hnone,
      Finset.sum_const_zero, sym, Fintype.card_prod, Fintype.card_fin]
    ring
  | tanh m => exact Finset.sum_const_zero
  | gelu m => exact Finset.sum_const_zero
  | swiglu m =>
    change ∑ e : ((Fin d × Fin m) ⊕ (Fin d × Fin m)) ⊕ (Fin m × Fin d), _ = _
    simp only [Fintype.sum_sum_type, fixed, countPlace_ite_red, sum_row_zero_red hd, hnone,
      Finset.sum_const_zero, sym, Fintype.card_fin, zero_add, add_zero]
  | geglu m =>
    change ∑ e : ((Fin d × Fin m) ⊕ (Fin d × Fin m)) ⊕ (Fin m × Fin d), _ = _
    simp only [Fintype.sum_sum_type, fixed, countPlace_ite_red, sum_row_zero_red hd, hnone,
      Finset.sum_const_zero, sym, Fintype.card_fin, zero_add, add_zero]
  | mla H dh dc dc' p ϑ ν ν' =>
    obtain ⟨-, -, h2, -, -, h5, h6, -⟩ := h
    change ∑ e : MlaPlace (Fin d) (Fin H) (Fin dh) (Fin dc) (Fin dc') (Fin p × Fin 2)
      ⊕ ((Fin H × Fin dh) × Fin d), _ = _
    have h1 := sum_heads_red H (Fin dc') (Fin dh) fun e => if (e.1 : ℕ) < dh then 1 else 0
    have h3 := sum_heads_red H (Fin dc) (Fin dh) fun e => if (e.1 : ℕ) < dh then 1 else 0
    rw [sum_rows_red (h2.trans (min_le_right _ _)), Fintype.card_fin] at h1
    rw [sum_rows_red (h2.trans (min_le_left _ _)), Fintype.card_fin] at h3
    simp only [Fintype.sum_sum_type, fixed, countPlace_ite_red, h1, h3, sum_row_zero_red hd, hnone,
      sum_fixedTop_red ν (show dc ≤ d by omega), sum_fixedTop_red ν' h5,
      Finset.sum_const_zero, sym, Fintype.card_prod, Fintype.card_fin]
    ring
  | mlaDirect H dh dc p ϑ ν =>
    obtain ⟨h1, -, h2, -, h6, -⟩ := h
    change ∑ e : DirectPlace (Fin d) (Fin H) (Fin dh) (Fin dc) (Fin p × Fin 2)
      ⊕ ((Fin H × Fin dh) × Fin d), _ = _
    have h4 := sum_heads_red H (Fin d) (Fin dh) fun e => if (e.1 : ℕ) < dh then 1 else 0
    have h3 := sum_heads_red H (Fin dc) (Fin dh) fun e => if (e.1 : ℕ) < dh then 1 else 0
    rw [sum_rows_red h1, Fintype.card_fin] at h4
    rw [sum_rows_red h2, Fintype.card_fin] at h3
    simp only [Fintype.sum_sum_type, fixed, countPlace_ite_red, h3, h4, sum_row_zero_red hd, hnone,
      sum_fixedTop_red ν (show dc ≤ d by omega),
      Finset.sum_const_zero, sym, Fintype.card_prod, Fintype.card_fin]
    ring

end PaperLayer

/-! ### The readout -/

/-- **The entries of the readout `D` that the change of basis (2) fixes:** its first `d` columns
become the identity without normalization, "or […] a triangular matrix under pre-RMSNorm" (Appendix
E). -/
def fixedReadout {d dOut L : ℕ} (χ : HiddenNorm L) (a : Fin d) (b : Fin dOut) : Option ℝ :=
  match χ with
  | .none => if (b : ℕ) < d then some (idEntry a b) else none
  | .rms _ => if (a : ℕ) < b ∧ (b : ℕ) < d then some 0 else none

/-- The readout has the entries that the change of basis fixes. -/
def ReducedReadout {d dOut L : ℕ} (χ : HiddenNorm L) (D : Matrix (Fin d) (Fin dOut) ℝ) : Prop :=
  ∀ a b c, fixedReadout χ a b = some c → D a b = c

/-- Their number is `d²` without normalization and `d (d - 1)/2` under pre-RMSNorm. -/
theorem card_fixedReadout {d dOut L : ℕ} (χ : HiddenNorm L) (hOut : d ≤ dOut) :
    (Finset.univ.filter fun e : Fin d × Fin dOut => (fixedReadout χ e.1 e.2).isSome).card
      = χ.dim d := by
  rw [Finset.card_filter]
  change ∑ e : Fin d × Fin dOut, countPlace_red (fixedReadout χ e.1 e.2) = _
  rw [Fintype.sum_prod_type]
  cases χ with
  | none =>
    -- the first `d` columns
    simp only [fixedReadout, countPlace_ite_red, sum_lt_red hOut, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact (pow_two d).symm
  | rms ε =>
    simp only [fixedReadout, countPlace_ite_red]
    rw [Finset.sum_comm]
    -- column `b < d` has `b` entries above the diagonal
    have h1 : ∀ b : Fin dOut, ∑ a : Fin d, (if (a : ℕ) < b ∧ (b : ℕ) < d then 1 else 0 : ℕ)
        = if (b : ℕ) < d then (b : ℕ) else 0 := by
      intro b
      by_cases hb : (b : ℕ) < d
      · simp only [hb, and_true, ite_true, sum_lt_red hb.le]
      · simp only [hb, and_false, ite_false, Finset.sum_const_zero]
    simp only [h1]
    rw [Fin.sum_univ_eq_sum_range (fun b => if b < d then b else 0) dOut, ← Finset.sum_filter]
    have h2 : (Finset.range dOut).filter (· < d) = Finset.range d := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [h2, Finset.sum_range_id]
    rfl

/-! ### Almost all weights -/

section AlmostAll

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F]

/-- An analytic function that is not zero at one point is not zero at almost every point. The
measurability instance and the measure are explicit, because the topology of the product of spaces
of matrices, where the lemma is used, is found along two ways. -/
private theorem ae_ne_zero_red (hB : BorelSpace F) (μ : Measure F) (hμ : μ.IsAddHaarMeasure)
    {g : F → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ) (x₀ : F) (h : g x₀ ≠ 0) : ∀ᵐ x ∂μ, g x ≠ 0 := by
  rw [ae_iff]
  simpa only [ne_eq, not_not] using Skips.measure_zeroSet_of_analytic μ hg ⟨x₀, h⟩

omit [MeasurableSpace F] in
/-- The entries of a matrix that is linear in the weights are analytic. -/
private theorem entriesAnalytic_linear_red {m n : Type} [Fintype m] [Fintype n]
    (W : F →ₗ[ℝ] Matrix m n ℝ) : Skips.EntriesAnalytic fun x => W x := fun i j =>
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j ∘ₗ W)).analyticOnNhd _

end AlmostAll

/-! ### The change of basis of the readout

For the readouts `D` whose first `d` columns `D₁` are invertible, every change of basis `G` that
reduces `D` satisfies `G⁻¹ = diag(δ) N` with numbers `δ_i ≠ 0` and a matrix `N` whose entries are
polynomials in `D₁`: the adjugate of `D₁` without normalization, and under pre-RMSNorm the matrix
`orthoRows` of the authors' library (Gram–Schmidt without division), applied to the columns of `D₁`
in the reverse order. -/

section Readout

/-- The reverse order of the numbers `0, …, d - 1`. -/
private abbrev revOrder_red (d : ℕ) : LinearOrder (Fin d) := inferInstanceAs (LinearOrder (Fin d)ᵒᵈ)

/-- The polynomial matrix `N` with `G⁻¹ = diag(δ) N`. -/
private noncomputable def readoutPoly_red {d L : ℕ} (χ : HiddenNorm L)
    (D₁ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  match χ with
  | .none => D₁.adjugate
  | .rms _ => @Skips.orthoRows (Fin d) _ (revOrder_red d) D₁ᵀ

/-- It is the identity for `D₁ = I`. -/
private theorem readoutPoly_one_red {d L : ℕ} (χ : HiddenNorm L) :
    readoutPoly_red χ (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  cases χ with
  | none => exact Matrix.adjugate_one
  | rms ε =>
    show @Skips.orthoRows (Fin d) _ (revOrder_red d) (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1
    rw [Matrix.transpose_one]
    exact @Skips.orthoRows_one (Fin d) _ (revOrder_red d)

/-- Its entries are polynomials, so they stay analytic. -/
private theorem analytic_readoutPoly_red {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {d L : ℕ} (χ : HiddenNorm L) {D₁ : P → Matrix (Fin d) (Fin d) ℝ}
    (hD : Skips.EntriesAnalytic D₁) : Skips.EntriesAnalytic fun x => readoutPoly_red χ (D₁ x) := by
  cases χ with
  | none => exact hD.adjugate
  | rms ε => exact @Skips.EntriesAnalytic.orthoRows (Fin d) _ (revOrder_red d) P _ _ _ hD.transpose

/-- If `L` and `L K` are lower triangular and `L` is invertible, then `K` is lower triangular. -/
private theorem lower_of_mul_red {m : Type} [Fintype m] [LinearOrder m] {A K : Matrix m m ℝ}
    (hA : IsUnit A.det) (h1 : ∀ i j, i < j → A i j = 0) (h2 : ∀ i j, i < j → (A * K) i j = 0) :
    ∀ i j, i < j → K i j = 0 := by
  have h1' : A.BlockTriangular OrderDual.toDual := fun i j hij => h1 i j hij
  have h2' : (A * K).BlockTriangular OrderDual.toDual := fun i j hij => h2 i j hij
  let _ := Matrix.invertibleOfIsUnitDet A hA
  have h3 := (Matrix.blockTriangular_inv_of_blockTriangular h1').mul h2'
  rw [Matrix.nonsing_inv_mul_cancel_left A K hA] at h3
  exact fun i j hij => h3 hij

/-- **The orthogonal matrix of the LQ factorization is unique up to signs:** if `M G` is lower
triangular with an orthogonal `G`, then `G⁻¹ = diag(δ) orthoRows M`. -/
private theorem exists_diagonal_orthoRows_red {m : Type} [Fintype m] [LinearOrder m]
    {M G : Matrix m m ℝ} (hM : IsUnit M.det) (hN : (Skips.orthoRows M).det ≠ 0)
    (hG : G ∈ Matrix.orthogonalGroup m ℝ) (h : ∀ i j, i < j → (M * G) i j = 0) :
    ∃ δ : m → ℝ, (∀ i, δ i ≠ 0) ∧ G⁻¹ = Matrix.diagonal δ * Skips.orthoRows M := by
  -- one such matrix is `Q`, with `Q⁻¹ = diag(δ) orthoRows M`
  obtain ⟨Q, δ, hδ, hQ, hinv, hl⟩ := Skips.exists_orthogonal_of_orthoRows M hN
  have hGG := (Matrix.mem_orthogonalGroup_iff' m ℝ).1 hG
  have hGG' := (Matrix.mem_orthogonalGroup_iff m ℝ).1 hG
  have hQQ := (Matrix.mem_orthogonalGroup_iff m ℝ).1 hQ
  have hQQ' := (Matrix.mem_orthogonalGroup_iff' m ℝ).1 hQ
  set R : Matrix m m ℝ := (Q : Matrix m m ℝ) with hR
  have hRinv : (↑Q⁻¹ : Matrix m m ℝ) = Rᵀ := by
    rw [Matrix.coe_units_inv]
    exact Matrix.inv_eq_left_inv hQQ'
  rw [hRinv] at hinv
  -- `K = Qᵀ G` is lower triangular, and so is `Kᵀ = Gᵀ Q`
  have hK : ∀ i j, i < j → (Rᵀ * G) i j = 0 := by
    refine lower_of_mul_red (A := M * R) ?_ hl fun i j hij => ?_
    · rw [Matrix.det_mul]
      exact hM.mul (Matrix.isUnit_det_of_left_inverse hQQ')
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hQQ, Matrix.one_mul]
      exact h i j hij
  have hK' : ∀ i j, i < j → (Gᵀ * R) i j = 0 := by
    refine lower_of_mul_red (A := M * G) ?_ h fun i j hij => ?_
    · rw [Matrix.det_mul]
      exact hM.mul (Matrix.isUnit_det_of_left_inverse hGG)
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, hGG', Matrix.one_mul]
      exact hl i j hij
  -- so `Gᵀ Q` is diagonal
  have hdiag : Gᵀ * R = Matrix.diagonal fun i => (Gᵀ * R) i i := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hK' i j hij, Matrix.diagonal_apply_ne _ hij.ne]
    · rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hij.ne']
      have h1 := hK j i hij
      rwa [← Matrix.transpose_apply (Rᵀ * G), Matrix.transpose_mul, Matrix.transpose_transpose]
        at h1
  have hne : ∀ i, (Gᵀ * R) i i ≠ 0 := by
    have h1 : IsUnit (Gᵀ * R).det := by
      rw [Matrix.det_mul]
      exact (Matrix.isUnit_det_of_right_inverse hGG).mul (Matrix.isUnit_det_of_left_inverse hQQ')
    rw [hdiag, Matrix.det_diagonal] at h1
    exact fun i => Finset.prod_ne_zero_iff.1 (isUnit_iff_ne_zero.1 h1) i (Finset.mem_univ i)
  refine ⟨fun i => (Gᵀ * R) i i * δ i, fun i => mul_ne_zero (hne i) (hδ i), ?_⟩
  -- `G⁻¹ = Gᵀ = (Gᵀ Q) Qᵀ`
  rw [← Matrix.diagonal_mul_diagonal, Matrix.mul_assoc, ← hinv, ← hdiag, Matrix.mul_assoc, hQQ,
    Matrix.mul_one]
  exact Matrix.inv_eq_left_inv hGG

/-- **The change of basis that reduces the readout,** up to numbers in front of the rows of its
inverse, is a polynomial in the first `d` columns of `D`. -/
private theorem exists_diagonal_readout_red {d dOut L : ℕ} (χ : HiddenNorm L) (hOut : d ≤ dOut)
    {D : Matrix (Fin d) (Fin dOut) ℝ} (h1 : (D.submatrix id (Fin.castLE hOut)).det ≠ 0)
    (h2 : (readoutPoly_red χ (D.submatrix id (Fin.castLE hOut))).det ≠ 0)
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : χ.Passes G) (hr : ReducedReadout χ (G⁻¹ * D)) :
    ∃ δ : Fin d → ℝ, (∀ i, δ i ≠ 0)
      ∧ G⁻¹ = Matrix.diagonal δ * readoutPoly_red χ (D.submatrix id (Fin.castLE hOut)) := by
  set D₁ := D.submatrix id (Fin.castLE hOut) with hD
  have hu : IsUnit D₁.det := isUnit_iff_ne_zero.2 h1
  -- the first `d` columns of `G⁻¹ D` are `G⁻¹ D₁`
  have hcol : ∀ a b, (G⁻¹ * D₁) a b = (G⁻¹ * D) a (Fin.castLE hOut b) := fun _ _ => rfl
  cases χ with
  | none =>
    have h3 : G⁻¹ * D₁ = 1 := by
      ext a b
      rw [hcol, hr a (Fin.castLE hOut b) (idEntry a b) (ite_eq_left b.isLt), Matrix.one_apply]
      exact ite_congr (propext Fin.ext_iff.symm) (fun _ => rfl) fun _ => rfl
    refine ⟨fun _ => D₁.det⁻¹, fun _ => inv_ne_zero h1, ?_⟩
    show G⁻¹ = Matrix.diagonal (fun _ => D₁.det⁻¹) * D₁.adjugate
    rw [← Matrix.inv_eq_left_inv h3, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_eq_diagonal_mul]
  | rms ε =>
    have hinv : G⁻¹ = Gᵀ := Matrix.inv_eq_left_inv ((Matrix.mem_orthogonalGroup_iff' _ ℝ).1 hG)
    refine @exists_diagonal_orthoRows_red (Fin d) _ (revOrder_red d) D₁ᵀ G ?_ h2 hG ?_
    · rw [Matrix.det_transpose]
      exact hu
    · -- `(D₁ᵀ G)_{ij} = (G⁻¹ D₁)_{ji} = 0` for `j < i`
      intro i j hij
      have hij' : j < i := hij
      have h3 : (D₁ᵀ * G) i j = (G⁻¹ * D₁) j i := by
        rw [hinv, ← Matrix.transpose_apply (Gᵀ * D₁), Matrix.transpose_mul,
          Matrix.transpose_transpose]
      rw [h3, hcol]
      exact hr j (Fin.castLE hOut i) 0 (ite_eq_left ⟨hij', i.isLt⟩)

/-- The first `d` columns of the readout, as a linear map. -/
private def firstCols_red {d dOut : ℕ} (hOut : d ≤ dOut) :
    Matrix (Fin d) (Fin dOut) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun D := D.submatrix id (Fin.castLE hOut)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A readout whose first `d` columns are the identity. -/
private theorem exists_firstCols_red {d dOut : ℕ} (hOut : d ≤ dOut) :
    ∃ D : Matrix (Fin d) (Fin dOut) ℝ, firstCols_red hOut D = 1 := by
  refine ⟨Matrix.of fun a b => idEntry a b, ?_⟩
  ext a b
  rw [Matrix.one_apply]
  exact ite_congr (propext Fin.ext_iff.symm) (fun _ => rfl) fun _ => rfl

end Readout

/-- **A change of basis (2) reduces the readout,** for almost all readouts. -/
theorem ae_exists_reducedReadout {d dOut L : ℕ} (χ : HiddenNorm L) (hOut : d ≤ dOut)
    (μ : Measure (Matrix (Fin d) (Fin dOut) ℝ)) [μ.IsAddHaarMeasure] :
    ∀ᵐ D ∂μ, ∃ G : Matrix (Fin d) (Fin d) ℝ, χ.Passes G ∧ ReducedReadout χ (G⁻¹ * D) := by
  cases χ with
  | none =>
    -- `G = D₁`, the first `d` columns, which are invertible for almost all `D`
    obtain ⟨D₀, hD₀⟩ := exists_firstCols_red hOut
    have h := ae_ne_zero_red (inferInstanceAs (BorelSpace (Fin d → Fin dOut → ℝ))) μ ‹_›
      (entriesAnalytic_linear_red (firstCols_red hOut)).det D₀
      (by rw [hD₀, Matrix.det_one]; exact one_ne_zero)
    filter_upwards [h] with D hD
    have hu : IsUnit (firstCols_red hOut D).det := isUnit_iff_ne_zero.2 hD
    refine ⟨firstCols_red hOut D, hu, fun a b c hc => ?_⟩
    simp only [fixedReadout] at hc
    split_ifs at hc with hb
    rw [← Option.some.inj hc]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul _ hu) a) ⟨b, hb⟩
    rw [Matrix.one_apply] at h1
    exact h1.trans (ite_congr (propext Fin.ext_iff) (fun _ => rfl) fun _ => rfl)
  | rms ε =>
    -- the QL factorization of `D₁`: the QR factorization in the reverse order
    refine ae_of_all _ fun D => ?_
    obtain ⟨G, hG, h⟩ := @Skips.exists_orthogonal_transpose_mul_upperTriangular (Fin d) _
      (instDecidableEqFin d) (revOrder_red d) (firstCols_red hOut D)
    refine ⟨G, hG, fun a b c hc => ?_⟩
    simp only [fixedReadout] at hc
    split_ifs at hc with hb
    rw [← Option.some.inj hc, Matrix.inv_eq_left_inv ((Matrix.mem_orthogonalGroup_iff' _ ℝ).1 hG)]
    exact @h a ⟨b, hb.2⟩ hb.1

/-! ### The reduction of a layer, after the readout

After the change of basis the reads of a layer are `G⁻¹ W = diag(δ) N W`, where `N` is a polynomial
in the readout. The maps inside the layer exist if some square blocks of these matrices are
invertible and some entries are not zero. The factors `δ_i ≠ 0` do not matter for this, so the
conditions are that polynomials in the weights and the readout are not zero. All of them hold where
these blocks are identity matrices. -/

section Rotation

variable {pl : Type} [Fintype pl] [DecidableEq pl]

/-- The block diagonal matrix with the blocks `(α_c, -β_c; β_c, α_c)`, one for every plane. -/
private def blk_red (α β : pl → ℝ) : Matrix (pl × Fin 2) (pl × Fin 2) ℝ :=
  Matrix.of fun x y =>
    if x.1 = y.1 then (if x.2 = y.2 then α x.1 else if x.2 = 0 then -β x.1 else β x.1) else 0

/-- These matrices multiply like the complex numbers `α_c + i β_c`. -/
private theorem blk_mul_red (α β γ δ : pl → ℝ) :
    blk_red α β * blk_red γ δ = blk_red (α * γ - β * δ) (α * δ + β * γ) := by
  ext ⟨c, i⟩ ⟨c', j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  -- only the plane of the row contributes
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [blk_red, Ne.symm hb]) (by simp)]
  by_cases hc : c = c'
  · subst hc
    fin_cases i <;> fin_cases j <;> simp [blk_red, Fin.sum_univ_two] <;> ring
  · simp [blk_red, hc]

omit [Fintype pl] in
/-- The block diagonal matrix with `α = 1`, `β = 0` is the identity. -/
private theorem blk_one_red : blk_red (1 : pl → ℝ) 0 = 1 := by
  ext ⟨c, i⟩ ⟨c', j⟩
  by_cases hc : c = c'
  · subst hc
    fin_cases i <;> fin_cases j <;> simp [blk_red]
  · simp [blk_red, hc]

/-- **The map (iii) of the normal form:** `Z` commutes with `𝓡` and "takes a nonzero pair of entries
of the first row of `W_KR` to `(1, 0)`", for every plane. -/
private theorem exists_rotary_red (ϑ : pl → ℝ) (r : pl × Fin 2 → ℝ) (hr : ∀ c, r (c, 0) ≠ 0) :
    ∃ Z : Matrix (pl × Fin 2) (pl × Fin 2) ℝ, IsUnit Z.det
      ∧ Z * Skips.rotaryPow ϑ 1 = Skips.rotaryPow ϑ 1 * Z
      ∧ ∀ c, (r ᵥ* Z) (c, 0) = 1 ∧ (r ᵥ* Z) (c, 1) = 0 := by
  -- the pair is `(p, q)`; the blocks are the matrices of `(p + i q) / (p² + q²)`
  set p : pl → ℝ := fun c => r (c, 0) with hp
  set q : pl → ℝ := fun c => r (c, 1) with hq
  have hs : ∀ c, p c ^ 2 + q c ^ 2 ≠ 0 := fun c =>
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hr c)) (sq_nonneg _))
  set α : pl → ℝ := fun c => p c / (p c ^ 2 + q c ^ 2) with hα
  set β : pl → ℝ := fun c => q c / (p c ^ 2 + q c ^ 2) with hβ
  refine ⟨blk_red α β, ?_, ?_, fun c => ?_⟩
  · -- the inverse has the blocks of `p - i q`
    refine Matrix.isUnit_det_of_right_inverse (B := blk_red p (-q)) ?_
    rw [blk_mul_red, ← blk_one_red]
    congr 1 <;> funext c <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply,
        Pi.zero_apply, hα, hβ]
    · have := hs c
      field_simp
      ring
    · ring
  · -- `𝓡` has the blocks of `cos ϑ_c + i sin ϑ_c`, and complex numbers commute
    have hR : Skips.rotaryPow ϑ 1 = blk_red (fun c => Real.cos (((1 : ℤ) : ℝ) * ϑ c))
      (fun c => Real.sin (((1 : ℤ) : ℝ) * ϑ c)) := rfl
    rw [hR, blk_mul_red, blk_mul_red]
    congr 1 <;> ring
  · -- the row `(p, q)` times its block
    have h : ∀ j, (r ᵥ* blk_red α β) (c, j)
        = r (c, 0) * blk_red α β (c, 0) (c, j) + r (c, 1) * blk_red α β (c, 1) (c, j) := by
      intro j
      rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
        Finset.sum_eq_single c (fun b _ hb => by simp [blk_red, hb]) (by simp), Fin.sum_univ_two]
    have h' := hs c
    rw [h, h]
    constructor
    · simp only [blk_red, Matrix.of_apply, hα, hβ, ite_true, one_ne_zero, ite_false]
      show p c * _ + q c * _ = 1
      field_simp
    · simp only [blk_red, Matrix.of_apply, hα, hβ, ite_true, zero_ne_one, ite_false]
      show p c * _ + q c * _ = 0
      ring

end Rotation

section Blocks

variable {n k l : Type}

/-- The chosen rows `f` of a matrix can form the identity. -/
private theorem exists_rows_eq_one_red [DecidableEq k] {f : k → n} (hf : Function.Injective f) :
    ∃ W : Matrix n k ℝ, W.submatrix f id = 1 := by
  classical
  refine ⟨Matrix.of fun j i => if j = f i then 1 else 0, ?_⟩
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply, id, hf.eq_iff, Matrix.one_apply]

/-- **The conditions do not see the factors of the rows:** the chosen rows of `G⁻¹ W`, with
`G⁻¹ = diag(δ) N`, form an invertible matrix if those of `N W` do. -/
private theorem isUnit_rows_red [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (f : k → n) {δ : n → ℝ} (hδ : ∀ i, δ i ≠ 0) {G' N : Matrix n n ℝ}
    (hG : G' = Matrix.diagonal δ * N) {W : Matrix n k ℝ}
    (h : ((N * W).submatrix f id).det ≠ 0) : IsUnit ((G' * W).submatrix f id).det := by
  have h1 : (G' * W).submatrix f id
      = Matrix.diagonal (fun i => δ (f i)) * (N * W).submatrix f id := by
    ext i j
    rw [hG, Matrix.mul_assoc, Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.diagonal_mul,
      Matrix.submatrix_apply]
  rw [h1, Matrix.det_mul, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.2 (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hδ _) h)

/-- An entry of `G⁻¹ W` is not zero if that of `N W` is not zero. -/
private theorem entry_ne_zero_red [Fintype n] [DecidableEq n] {δ : n → ℝ} (hδ : ∀ i, δ i ≠ 0)
    {G' N : Matrix n n ℝ} (hG : G' = Matrix.diagonal δ * N) {W : Matrix n k ℝ} {i : n} {j : k}
    (h : (N * W) i j ≠ 0) : (G' * W) i j ≠ 0 := by
  rw [hG, Matrix.mul_assoc, Matrix.diagonal_mul]
  exact mul_ne_zero (hδ i) h

/-- With the inverse of the chosen rows on the right, these rows become the identity. -/
private theorem rows_mul_inv_red [Fintype k] [DecidableEq k] (f : k → n) {W : Matrix n k ℝ}
    (h : IsUnit (W.submatrix f id).det) : (W * (W.submatrix f id)⁻¹).submatrix f id = 1 :=
  Matrix.mul_nonsing_inv _ h

/-! ### One latent -/

variable {m : Type} [Fintype m] [LinearOrder m]

/-- The matrix `N'` with `G⁻¹ = diag(δ') N'` for the change of basis `G` of a latent whose matrix
has the top block `X`: `G = X⁻¹` without normalization, and `X G` is lower triangular for
RMSNorm. -/
private noncomputable def latentPoly_red (ν : Normalization) (X : Matrix m m ℝ) : Matrix m m ℝ :=
  match ν with
  | .none => X
  | .rms _ => Skips.orthoRows X

/-- It is the identity for `X = I`. -/
private theorem latentPoly_one_red (ν : Normalization) :
    latentPoly_red ν (1 : Matrix m m ℝ) = 1 := by
  cases ν with
  | none => rfl
  | rms ε => exact Skips.orthoRows_one

/-- Its entries are polynomials, so they stay analytic. -/
private theorem analytic_latentPoly_red {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ν : Normalization) {X : P → Matrix m m ℝ} (hX : Skips.EntriesAnalytic X) :
    Skips.EntriesAnalytic fun x => latentPoly_red ν (X x) := by
  cases ν with
  | none => exact hX
  | rms ε => exact hX.orthoRows

/-- **The change of basis of one latent:** it turns the top block `diag(δ) X` into the identity or
into a lower triangular matrix. -/
private theorem exists_latent_red (ν : Normalization) {X : Matrix m m ℝ}
    (h : (latentPoly_red ν X).det ≠ 0) {δ : m → ℝ} (hδ : ∀ i, δ i ≠ 0) :
    ∃ (G : Matrix m m ℝ) (δ' : m → ℝ), (∀ i, δ' i ≠ 0) ∧ ν.Passes G
      ∧ TopBlock ν (Matrix.diagonal δ * X * G) ∧ G⁻¹ = Matrix.diagonal δ' * latentPoly_red ν X := by
  cases ν with
  | none =>
    -- `G = (diag(δ) X)⁻¹`
    have hu : IsUnit (Matrix.diagonal δ * X).det := by
      rw [Matrix.det_mul, Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.2 (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hδ i) h)
    exact ⟨_, δ, hδ, Matrix.isUnit_nonsing_inv_det _ hu, Matrix.mul_nonsing_inv _ hu,
      Matrix.nonsing_inv_nonsing_inv _ hu⟩
  | rms ε =>
    -- the LQ factorization of `X`; the factors `δ` keep the triangle
    obtain ⟨Q, δ', hδ', hQ, hinv, hl⟩ := Skips.exists_orthogonal_of_orthoRows X h
    refine ⟨Q, δ', hδ', hQ, fun i j hij => ?_, ?_⟩
    · rw [Matrix.mul_assoc, Matrix.diagonal_mul, hl i j hij, mul_zero]
    · rw [← Matrix.coe_units_inv]
      exact hinv

end Blocks

/-- **One latent of width `m ≤ d` in the new basis of the hidden states:** `W` writes the latent and
the matrices `U i` read it. -/
private theorem exists_latent_basis_red {d m : ℕ} {H k : Type} [Fintype k] [DecidableEq k]
    (ν : Normalization) (hm : m ≤ d) {δ : Fin d → ℝ} (hδ : ∀ i, δ i ≠ 0)
    {G' N : Matrix (Fin d) (Fin d) ℝ} (hG : G' = Matrix.diagonal δ * N)
    {W : Matrix (Fin d) (Fin m) ℝ} {U : H → Matrix (Fin m) k ℝ} {g : k → Fin m}
    (h : (latentPoly_red ν ((N * W).submatrix (Fin.castLE hm) id)).det ≠ 0
      ∧ ∀ i, ((latentPoly_red ν ((N * W).submatrix (Fin.castLE hm) id) * U i).submatrix g id).det
        ≠ 0) :
    ∃ G : Matrix (Fin m) (Fin m) ℝ, ν.Passes G
      ∧ TopBlock ν ((G' * W * G).submatrix (Fin.castLE hm) id)
      ∧ ∀ i, IsUnit ((G⁻¹ * U i).submatrix g id).det := by
  obtain ⟨G, δ', hδ', hGν, hGt, hinv⟩ := exists_latent_red ν h.1 fun i => hδ (Fin.castLE hm i)
  refine ⟨G, hGν, ?_, fun i => isUnit_rows_red g hδ' hinv (h.2 i)⟩
  have h1 : (G' * W * G).submatrix (Fin.castLE hm) id
      = Matrix.diagonal (fun i => δ (Fin.castLE hm i)) * (N * W).submatrix (Fin.castLE hm) id
        * G := by
    show (G' * W).submatrix (Fin.castLE hm) id * G = _
    congr 1
    ext i j
    rw [hG, Matrix.mul_assoc, Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.diagonal_mul,
      Matrix.submatrix_apply]
  rw [h1]
  exact hGt

/-! ### The conditions for almost all weights -/

section Conditions

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F]

/-- **An invertible block:** if `N` is analytic and `W` linear in the weights, and at some weights
`N = I` and the chosen rows of `W` are the identity, then the chosen rows of `N W` form an
invertible matrix for almost all weights. -/
private theorem ae_rows_red (hB : BorelSpace F) (μ : Measure F) (hμ : μ.IsAddHaarMeasure)
    {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] {N : F → Matrix n n ℝ}
    (hN : Skips.EntriesAnalytic N) (f : k → n) (W : F →ₗ[ℝ] Matrix n k ℝ) (x₀ : F) (h1 : N x₀ = 1)
    (h2 : (W x₀).submatrix f id = 1) : ∀ᵐ x ∂μ, ((N x * W x).submatrix f id).det ≠ 0 := by
  have hA : Skips.EntriesAnalytic fun x => (N x * W x).submatrix f id := fun i j =>
    (hN.mul (entriesAnalytic_linear_red W)) (f i) j
  refine ae_ne_zero_red hB μ hμ hA.det x₀ ?_
  rw [h1, Matrix.one_mul, h2, Matrix.det_one]
  exact one_ne_zero

/-- **An entry that is not zero,** in the same way. -/
private theorem ae_entry_red (hB : BorelSpace F) (μ : Measure F) (hμ : μ.IsAddHaarMeasure)
    {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] {N : F → Matrix n n ℝ}
    (hN : Skips.EntriesAnalytic N) (W : F →ₗ[ℝ] Matrix n k ℝ) (i : n) (j : k) (x₀ : F)
    (h1 : N x₀ = 1) (h2 : W x₀ i j ≠ 0) : ∀ᵐ x ∂μ, (N x * W x) i j ≠ 0 := by
  refine ae_ne_zero_red hB μ hμ ((hN.mul (entriesAnalytic_linear_red W)) i j) x₀ ?_
  rw [h1, Matrix.one_mul]
  exact h2

/-- **The conditions of one latent.** -/
private theorem ae_latent_red (hB : BorelSpace F) (μ : Measure F) (hμ : μ.IsAddHaarMeasure)
    {d m : ℕ} {H k : Type} [Countable H] [Fintype k] [DecidableEq k] (ν : Normalization)
    (hm : m ≤ d) {N : F → Matrix (Fin d) (Fin d) ℝ} (hN : Skips.EntriesAnalytic N) (g : k → Fin m)
    (W : F →ₗ[ℝ] Matrix (Fin d) (Fin m) ℝ) (U : H → F →ₗ[ℝ] Matrix (Fin m) k ℝ) (x₀ : F)
    (h1 : N x₀ = 1) (h2 : (W x₀).submatrix (Fin.castLE hm) id = 1)
    (h3 : ∀ i, (U i x₀).submatrix g id = 1) :
    ∀ᵐ x ∂μ, (latentPoly_red ν ((N x * W x).submatrix (Fin.castLE hm) id)).det ≠ 0
      ∧ ∀ i, ((latentPoly_red ν ((N x * W x).submatrix (Fin.castLE hm) id)
        * U i x).submatrix g id).det ≠ 0 := by
  have hX : Skips.EntriesAnalytic fun x => (N x * W x).submatrix (Fin.castLE hm) id := fun i j =>
    (hN.mul (entriesAnalytic_linear_red W)) (Fin.castLE hm i) j
  have hA := analytic_latentPoly_red ν hX
  have h4 : latentPoly_red ν ((N x₀ * W x₀).submatrix (Fin.castLE hm) id) = 1 := by
    rw [h1, Matrix.one_mul, h2]
    exact latentPoly_one_red ν
  refine Filter.Eventually.and ?_ (ae_all_iff.2 fun i =>
    ae_rows_red hB μ hμ hA g (U i) x₀ h4 (h3 i))
  refine ae_ne_zero_red hB μ hμ hA.det x₀ ?_
  rw [h4, Matrix.det_one]
  exact one_ne_zero

end Conditions

/-! ### The fixed entries, block by block -/

section Fixed

variable {m n p : ℕ}

/-- The first `m` rows are the identity. -/
private theorem fixed_rows_red (h : m ≤ n) {W : Matrix (Fin n) (Fin m) ℝ}
    (hW : W.submatrix (Fin.castLE h) id = 1) {a : Fin n} {b : Fin m} {c : ℝ}
    (hc : (if (a : ℕ) < m then some (idEntry a b) else none) = some c) : W a b = c := by
  split_ifs at hc with ha
  rw [← Option.some.inj hc]
  refine (congrFun (congrFun hW ⟨a, ha⟩) b).trans (Matrix.one_apply.trans ?_)
  exact ite_congr (propext Fin.ext_iff) (fun _ => rfl) fun _ => rfl

/-- The row of the coordinate `(c, j)` of a rotary part: `2c + j`. -/
private def rotRow_red (h : 2 * p ≤ n) (k : Fin p × Fin 2) : Fin n :=
  ⟨rotIdx k, by unfold rotIdx; omega⟩

/-- Different coordinates of a rotary part have different numbers. -/
private theorem rotIdx_injective_red : Function.Injective (rotIdx (p := p)) := by
  rintro ⟨c, i⟩ ⟨c', j⟩ h
  simp only [rotIdx] at h
  exact Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))

/-- Different coordinates of a rotary part have different rows. -/
private theorem rotRow_injective_red (h : 2 * p ≤ n) : Function.Injective (rotRow_red h) :=
  fun _ _ hk => rotIdx_injective_red (congrArg Fin.val hk)

/-- The first `2p` rows are the identity, for a head with rotary embeddings. -/
private theorem fixed_rot_rows_red (h : 2 * p ≤ n) {W : Matrix (Fin n) (Fin p × Fin 2) ℝ}
    (hW : W.submatrix (rotRow_red h) id = 1) {a : Fin n} {b : Fin p × Fin 2} {c : ℝ}
    (hc : (if (a : ℕ) < 2 * p then some (idEntry a (rotIdx b)) else none) = some c) :
    W a b = c := by
  split_ifs at hc with ha
  rw [← Option.some.inj hc]
  -- the row `a` belongs to the coordinate `(a / 2, a % 2)`
  obtain ⟨k, hk⟩ : ∃ k : Fin p × Fin 2, rotIdx k = a :=
    ⟨(⟨(a : ℕ) / 2, by omega⟩, ⟨(a : ℕ) % 2, by omega⟩), by simp only [rotIdx]; omega⟩
  obtain rfl : rotRow_red h k = a := Fin.ext hk
  refine (congrFun (congrFun hW k) b).trans (Matrix.one_apply.trans ?_)
  exact ite_congr (propext rotIdx_injective_red.eq_iff.symm) (fun _ => rfl) fun _ => rfl

/-- The first row is `(1, 0, …, 1, 0)`. -/
private theorem fixed_pair_red (hn : 0 < n) {W : Matrix (Fin n) (Fin p × Fin 2) ℝ}
    (hW : ∀ c, W ⟨0, hn⟩ (c, 0) = 1 ∧ W ⟨0, hn⟩ (c, 1) = 0) {a : Fin n} {b : Fin p × Fin 2} {c : ℝ}
    (hc : (if (a : ℕ) = 0 then some (if b.2 = 0 then 1 else 0) else none) = some c) :
    W a b = c := by
  split_ifs at hc with ha hb
  all_goals
    obtain rfl : a = ⟨0, hn⟩ := Fin.ext ha
    rw [← Option.some.inj hc]
    obtain ⟨b₁, b₂⟩ := b
  · obtain rfl : b₂ = 0 := hb
    exact (hW b₁).1
  · obtain rfl : b₂ = 1 := by
      have hb' : b₂ ≠ 0 := hb
      omega
    exact (hW b₁).2

/-- The first row is `(1, …, 1)`: every column is divided by its first entry. -/
private theorem fixed_row_red {k : Type} (hn : 0 < n) {W : Matrix (Fin n) k ℝ}
    (hW : ∀ j, W ⟨0, hn⟩ j ≠ 0) {a : Fin n} {j : k} {c : ℝ}
    (hc : (if (a : ℕ) = 0 then some (1 : ℝ) else none) = some c) :
    W a j * (W ⟨0, hn⟩ j)⁻¹ = c := by
  split_ifs at hc with ha
  obtain rfl : a = ⟨0, hn⟩ := Fin.ext ha
  rw [← Option.some.inj hc]
  exact mul_inv_cancel₀ (hW j)

/-- The top block of a matrix that writes a latent. -/
private theorem fixed_top_red (ν : Normalization) (h : m ≤ n) {W : Matrix (Fin n) (Fin m) ℝ}
    (hW : TopBlock ν (W.submatrix (Fin.castLE h) id)) {a : Fin n} {b : Fin m} {c : ℝ}
    (hc : fixedTop ν m a b = some c) : W a b = c := by
  cases ν with
  | none => exact fixed_rows_red h hW hc
  | rms ε =>
    simp only [fixedTop] at hc
    split_ifs at hc with hab
    rw [← Option.some.inj hc]
    exact hW ⟨a, hab.trans b.isLt⟩ b hab

end Fixed

/-! ### The eight kinds of layers -/

/-- **The symmetries inside a layer reduce its weights in the basis in which the readout is
reduced:** for almost all weights `q` of the layer and readouts `D`, if the change of basis with `G`
reduces `D`, then a symmetry inside the layer leads from the weights in the new basis to weights
with all fixed entries. -/
theorem PaperLayer.ae_exists_reduced {T d dOut L : ℕ} {sees : Fin T → Fin T → Prop}
    [DecidableRel sees] {t : Fin T} {κ : PaperLayer} (h : κ.InScope d sees t) (hd : 2 ≤ d)
    (hOut : d ≤ dOut) (χ : HiddenNorm L)
    [MeasurableSpace (((κ.kind sees).spec (Fin d)).Wt × Matrix (Fin d) (Fin dOut) ℝ)]
    [BorelSpace (((κ.kind sees).spec (Fin d)).Wt × Matrix (Fin d) (Fin dOut) ℝ)]
    (μ : Measure (((κ.kind sees).spec (Fin d)).Wt × Matrix (Fin d) (Fin dOut) ℝ))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ G : Matrix (Fin d) (Fin d) ℝ, χ.Passes G → ReducedReadout χ (G⁻¹ * p.2) →
      ∃ q', (κ.kind sees).Inside ((κ.kind sees).changeBasis G p.1) q' ∧ κ.Reduced d sees q' := by
  have hd0 : 0 < d := by omega
  have hno : ∀ {c : ℝ}, (none : Option ℝ) = some c → False := nofun
  have hB : BorelSpace (((κ.kind sees).spec (Fin d)).Wt × Matrix (Fin d) (Fin dOut) ℝ) := ‹_›
  have hμ : μ.IsAddHaarMeasure := ‹_›
  -- the matrix `N` as a function of the weights and the readout
  let D₁ : ((κ.kind sees).spec (Fin d)).Wt × Matrix (Fin d) (Fin dOut) ℝ →ₗ[ℝ]
      Matrix (Fin d) (Fin d) ℝ := firstCols_red hOut ∘ₗ LinearMap.snd ℝ _ _
  let N : ((κ.kind sees).spec (Fin d)).Wt × Matrix (Fin d) (Fin dOut) ℝ →
      Matrix (Fin d) (Fin d) ℝ := fun p => readoutPoly_red χ (D₁ p)
  have hN : Skips.EntriesAnalytic N := analytic_readoutPoly_red χ (entriesAnalytic_linear_red D₁)
  obtain ⟨D₀, hD₀⟩ := exists_firstCols_red hOut
  have hN₀ : ∀ q, N (q, D₀) = 1 := fun q => by
    show readoutPoly_red χ (firstCols_red hOut D₀) = 1
    rw [hD₀]
    exact readoutPoly_one_red χ
  -- `D₁` and `N` are invertible for almost all readouts, so `G⁻¹ = diag(δ) N`
  have hD : ∀ᵐ p ∂μ, ∀ G : Matrix (Fin d) (Fin d) ℝ, χ.Passes G → ReducedReadout χ (G⁻¹ * p.2) →
      ∃ δ : Fin d → ℝ, (∀ i, δ i ≠ 0) ∧ G⁻¹ = Matrix.diagonal δ * N p := by
    have h1 := ae_ne_zero_red hB μ hμ (entriesAnalytic_linear_red D₁).det (0, D₀) (by
      rw [show D₁ (0, D₀) = 1 from hD₀, Matrix.det_one]; exact one_ne_zero)
    have h2 := ae_ne_zero_red hB μ hμ hN.det (0, D₀) (by
      rw [hN₀, Matrix.det_one]; exact one_ne_zero)
    filter_upwards [h1, h2] with p hp1 hp2 G hG hr
    exact exists_diagonal_readout_red χ hOut hp1 hp2 hG hr
  clear_value N
  -- matrices whose first rows are the identity
  have hI : ∀ {m : ℕ} (hm : m ≤ d), ∃ W : Matrix (Fin d) (Fin m) ℝ,
      W.submatrix (Fin.castLE hm) id = 1 := fun hm =>
    exists_rows_eq_one_red (Fin.castLE_injective hm)
  cases κ with
  | attention H dh =>
    obtain ⟨W₀, hW₀⟩ := hI h.1
    have hQ : ∀ᵐ p ∂μ, ∀ i, ((N p * p.1.1.1 i).submatrix (Fin.castLE h.1) id).det ≠ 0 :=
      ae_all_iff.2 fun i => ae_rows_red hB μ hμ hN _
        { toFun := fun p => p.1.1.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        (((fun _ => W₀, 0, 0), 0), D₀) (hN₀ _) hW₀
    have hV : ∀ᵐ p ∂μ, ∀ i, ((N p * p.1.1.2.2 i).submatrix (Fin.castLE h.1) id).det ≠ 0 :=
      ae_all_iff.2 fun i => ae_rows_red hB μ hμ hN _
        { toFun := fun p => p.1.1.2.2 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        (((0, 0, fun _ => W₀), 0), D₀) (hN₀ _) hW₀
    filter_upwards [hD, hQ, hV] with p hDp hQp hVp G hG hr
    obtain ⟨δ, hδ, hinv⟩ := hDp G hG hr
    -- `P_i⁻¹` and `P'_i⁻¹` are the first `d_h` rows of `G⁻¹ W_Q,i` and of `G⁻¹ W_V,i`
    have hQ' := fun i => isUnit_rows_red _ hδ hinv (hQp i)
    have hV' := fun i => isUnit_rows_red _ hδ hinv (hVp i)
    refine ⟨_, ⟨fun i => ((G⁻¹ * p.1.1.1 i).submatrix (Fin.castLE h.1) id)⁻¹,
      fun i => ((G⁻¹ * p.1.1.2.2 i).submatrix (Fin.castLE h.1) id)⁻¹, fun i =>
        ⟨Matrix.isUnit_nonsing_inv_det _ (hQ' i),
          (Matrix.mul_one _).trans (Matrix.one_mul _).symm,
          Matrix.isUnit_nonsing_inv_det _ (hV' i)⟩, rfl⟩, ?_⟩
    rintro ((⟨i, a, b⟩ | ⟨i, a, b⟩ | ⟨i, a, b⟩) | ⟨k, a⟩) c hc
    · exact fixed_rows_red h.1 (rows_mul_inv_red _ (hQ' i)) hc
    · exact (hno hc).elim
    · exact fixed_rows_red h.1 (rows_mul_inv_red _ (hV' i)) hc
    · exact (hno hc).elim
  | rotary H p ϑ =>
    obtain ⟨W₀, hW₀⟩ := exists_rows_eq_one_red (rotRow_injective_red h.1)
    have hQ : ∀ᵐ x ∂μ, ∀ i c, (N x * x.1.1.1 i) ⟨0, hd0⟩ (c, 0) ≠ 0 :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun c => ae_entry_red hB μ hμ hN
        { toFun := fun x => x.1.1.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        _ _ (((fun _ => Matrix.of fun _ _ => 1, 0, 0), 0), D₀) (hN₀ _) one_ne_zero
    have hV : ∀ᵐ x ∂μ, ∀ i, ((N x * x.1.1.2.2 i).submatrix (rotRow_red h.1) id).det ≠ 0 :=
      ae_all_iff.2 fun i => ae_rows_red hB μ hμ hN _
        { toFun := fun x => x.1.1.2.2 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        (((0, 0, fun _ => W₀), 0), D₀) (hN₀ _) hW₀
    filter_upwards [hD, hQ, hV] with x hDx hQx hVx G hG hr
    obtain ⟨δ, hδ, hinv⟩ := hDx G hG hr
    -- `P_i` commutes with `𝓡` and turns the first row of `G⁻¹ W_Q,i` into `(1, 0, …, 1, 0)`
    choose P hP hPc hPr using fun i => exists_rotary_red ϑ ((G⁻¹ * x.1.1.1 i) ⟨0, hd0⟩) fun c =>
      entry_ne_zero_red hδ hinv (hQx i c)
    have hV' := fun i => isUnit_rows_red _ hδ hinv (hVx i)
    refine ⟨_, ⟨P, fun i => ((G⁻¹ * x.1.1.2.2 i).submatrix (rotRow_red h.1) id)⁻¹, fun i =>
      ⟨hP i, hPc i, Matrix.isUnit_nonsing_inv_det _ (hV' i)⟩, rfl⟩, ?_⟩
    rintro ((⟨i, a, b⟩ | ⟨i, a, b⟩ | ⟨i, a, b⟩) | ⟨k, a⟩) c hc
    · exact fixed_pair_red (W := G⁻¹ * x.1.1.1 i * P i) hd0 (hPr i) hc
    · exact (hno hc).elim
    · exact fixed_rot_rows_red h.1 (rows_mul_inv_red _ (hV' i)) hc
    · exact (hno hc).elim
  | tanh m => exact ae_of_all _ fun p G _ _ => ⟨_, rfl, fun e c hc => (hno hc).elim⟩
  | gelu m => exact ae_of_all _ fun p G _ _ => ⟨_, rfl, fun e c hc => (hno hc).elim⟩
  | swiglu m =>
    have hE : ∀ᵐ p ∂μ, ∀ j, (N p * p.1.1.2) ⟨0, hd0⟩ j ≠ 0 :=
      ae_all_iff.2 fun j => ae_entry_red hB μ hμ hN
        { toFun := fun p => p.1.1.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        _ _ (((0, Matrix.of fun _ _ => 1), 0), D₀) (hN₀ _) one_ne_zero
    filter_upwards [hD, hE] with p hDp hEp G hG hr
    obtain ⟨δ, hδ, hinv⟩ := hDp G hG hr
    -- `c_j⁻¹` is the first entry of `e_j`
    have hE' := fun j => entry_ne_zero_red hδ hinv (hEp j)
    refine ⟨_, ⟨fun j => ((G⁻¹ * p.1.1.2) ⟨0, hd0⟩ j)⁻¹, fun j => inv_ne_zero (hE' j), rfl⟩, ?_⟩
    rintro ((⟨a, j⟩ | ⟨a, j⟩) | ⟨j, a⟩) c hc
    · exact (hno hc).elim
    · exact fixed_row_red hd0 hE' hc
    · exact (hno hc).elim
  | geglu m =>
    have hE : ∀ᵐ p ∂μ, ∀ j, (N p * p.1.1.2) ⟨0, hd0⟩ j ≠ 0 :=
      ae_all_iff.2 fun j => ae_entry_red hB μ hμ hN
        { toFun := fun p => p.1.1.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        _ _ (((0, Matrix.of fun _ _ => 1), 0), D₀) (hN₀ _) one_ne_zero
    filter_upwards [hD, hE] with p hDp hEp G hG hr
    obtain ⟨δ, hδ, hinv⟩ := hDp G hG hr
    have hE' := fun j => entry_ne_zero_red hδ hinv (hEp j)
    refine ⟨_, ⟨fun j => ((G⁻¹ * p.1.1.2) ⟨0, hd0⟩ j)⁻¹, fun j => inv_ne_zero (hE' j), rfl⟩, ?_⟩
    rintro ((⟨a, j⟩ | ⟨a, j⟩) | ⟨j, a⟩) c hc
    · exact (hno hc).elim
    · exact fixed_row_red hd0 hE' hc
    · exact (hno hc).elim
  | mla H dh dc dc' p ϑ ν ν' =>
    obtain ⟨-, -, h2, -, -, h5, h6, -⟩ := h
    have hdc : dc ≤ d := by omega
    have hV := h2.trans (min_le_left _ _)
    have hQ := h2.trans (min_le_right _ _)
    obtain ⟨W₀, hW₀⟩ := hI hdc
    obtain ⟨W₁, hW₁⟩ := hI h5
    obtain ⟨V₀, hV₀⟩ := exists_rows_eq_one_red (Fin.castLE_injective hV)
    obtain ⟨Q₀, hQ₀⟩ := exists_rows_eq_one_red (Fin.castLE_injective hQ)
    -- the latent of the keys and values
    have h1 := ae_latent_red hB μ hμ ν hdc hN (Fin.castLE hV)
      { toFun := fun x => x.1.1.DKV, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (fun i : Fin H =>
        { toFun := fun x => x.1.1.UV i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
      (((W₀, 0, 0, 0, 0, fun _ => V₀, 0), 0), D₀) (hN₀ _) hW₀ fun _ => hV₀
    -- the latent of the queries
    have h3 := ae_latent_red hB μ hμ ν' h5 hN (Fin.castLE hQ)
      { toFun := fun x => x.1.1.DQ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (fun i : Fin H =>
        { toFun := fun x => x.1.1.UQ i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
      (((0, W₁, 0, fun _ => Q₀, 0, 0, 0), 0), D₀) (hN₀ _) hW₁ fun _ => hQ₀
    have hKR : ∀ᵐ x ∂μ, ∀ c, (N x * x.1.1.KR) ⟨0, hd0⟩ (c, 0) ≠ 0 :=
      ae_all_iff.2 fun c => ae_entry_red hB μ hμ hN
        { toFun := fun x => x.1.1.KR, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        _ _ (((0, 0, Matrix.of fun _ _ => 1, 0, 0, 0, 0), 0), D₀) (hN₀ _) one_ne_zero
    filter_upwards [hD, h1, h3, hKR] with x hDx h1x h3x hKRx Gd hG hr
    obtain ⟨δ, hδ, hinv⟩ := hDx Gd hG hr
    -- the proof of Proposition 1, with these conditions
    obtain ⟨G, hGν, hGt, hUV⟩ := exists_latent_basis_red ν hdc hδ hinv h1x
    obtain ⟨G', hGν', hGt', hUQ⟩ := exists_latent_basis_red ν' h5 hδ hinv h3x
    obtain ⟨Z, hZ, hZc, hZr⟩ := exists_rotary_red ϑ ((Gd⁻¹ * x.1.1.KR) ⟨0, hd0⟩) fun c =>
      entry_ne_zero_red hδ hinv (hKRx c)
    refine ⟨_, ⟨⟨G, G', Z, fun i => ((G'⁻¹ * x.1.1.UQ i).submatrix (Fin.castLE hQ) id)⁻¹,
      fun i => ((G⁻¹ * x.1.1.UV i).submatrix (Fin.castLE hV) id)⁻¹⟩, ⟨hGν, hGν', hZ, hZc,
        fun i => Matrix.isUnit_nonsing_inv_det _ (hUQ i),
        fun i => Matrix.isUnit_nonsing_inv_det _ (hUV i)⟩, rfl⟩, ?_⟩
    rintro ((⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨i, a, b⟩ | ⟨i, a, b⟩ | ⟨i, a, b⟩ | ⟨i, a, b⟩) |
      ⟨k, a⟩) c hc
    · exact fixed_top_red ν hdc hGt hc
    · exact fixed_top_red ν' h5 hGt' hc
    · exact fixed_pair_red (W := Gd⁻¹ * x.1.1.KR * Z) hd0 hZr hc
    · exact fixed_rows_red hQ (rows_mul_inv_red _ (hUQ i)) hc
    · exact (hno hc).elim
    · exact fixed_rows_red hV (rows_mul_inv_red _ (hUV i)) hc
    · exact (hno hc).elim
    · exact (hno hc).elim
  | mlaDirect H dh dc p ϑ ν =>
    obtain ⟨hQ, -, hV, -, h6, -⟩ := h
    have hdc : dc ≤ d := by omega
    obtain ⟨W₀, hW₀⟩ := hI hdc
    obtain ⟨Q₀, hQ₀⟩ := hI hQ
    obtain ⟨V₀, hV₀⟩ := exists_rows_eq_one_red (Fin.castLE_injective hV)
    -- the latent
    have h1 := ae_latent_red hB μ hμ ν hdc hN (Fin.castLE hV)
      { toFun := fun x => x.1.1.DKV, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (fun i : Fin H =>
        { toFun := fun x => x.1.1.UV i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
      (((W₀, 0, 0, 0, fun _ => V₀, 0), 0), D₀) (hN₀ _) hW₀ fun _ => hV₀
    have h3 : ∀ᵐ x ∂μ, ∀ i, ((N x * x.1.1.Q i).submatrix (Fin.castLE hQ) id).det ≠ 0 :=
      ae_all_iff.2 fun i => ae_rows_red hB μ hμ hN _
        { toFun := fun x => x.1.1.Q i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        (((0, 0, fun _ => Q₀, 0, 0, 0), 0), D₀) (hN₀ _) hQ₀
    have hKR : ∀ᵐ x ∂μ, ∀ c, (N x * x.1.1.KR) ⟨0, hd0⟩ (c, 0) ≠ 0 :=
      ae_all_iff.2 fun c => ae_entry_red hB μ hμ hN
        { toFun := fun x => x.1.1.KR, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        _ _ (((0, Matrix.of fun _ _ => 1, 0, 0, 0, 0), 0), D₀) (hN₀ _) one_ne_zero
    filter_upwards [hD, h1, h3, hKR] with x hDx h1x h3x hKRx Gd hG hr
    obtain ⟨δ, hδ, hinv⟩ := hDx Gd hG hr
    obtain ⟨G, hGν, hGt, hUV⟩ := exists_latent_basis_red ν hdc hδ hinv h1x
    have hUQ := fun i => isUnit_rows_red _ hδ hinv (h3x i)
    obtain ⟨Z, hZ, hZc, hZr⟩ := exists_rotary_red ϑ ((Gd⁻¹ * x.1.1.KR) ⟨0, hd0⟩) fun c =>
      entry_ne_zero_red hδ hinv (hKRx c)
    refine ⟨_, ⟨⟨G, Z, fun i => ((Gd⁻¹ * x.1.1.Q i).submatrix (Fin.castLE hQ) id)⁻¹,
      fun i => ((G⁻¹ * x.1.1.UV i).submatrix (Fin.castLE hV) id)⁻¹⟩, ⟨hGν, hZ, hZc,
        fun i => Matrix.isUnit_nonsing_inv_det _ (hUQ i),
        fun i => Matrix.isUnit_nonsing_inv_det _ (hUV i)⟩, rfl⟩, ?_⟩
    rintro ((⟨a, b⟩ | ⟨a, b⟩ | ⟨i, a, b⟩ | ⟨i, a, b⟩ | ⟨i, a, b⟩ | ⟨i, a, b⟩) | ⟨k, a⟩) c hc
    · exact fixed_top_red ν hdc hGt hc
    · exact fixed_pair_red (W := Gd⁻¹ * x.1.1.KR * Z) hd0 hZr hc
    · exact fixed_rows_red hQ (rows_mul_inv_red _ (hUQ i)) hc
    · exact (hno hc).elim
    · exact fixed_rows_red hV (rows_mul_inv_red _ (hUV i)) hc
    · exact (hno hc).elim
    · exact (hno hc).elim

/-! ### Rescaled weights -/

section Rescale

variable {m n k : Type} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] {a : ℝ}

/-- The inverse of a multiple of an invertible matrix. -/
private theorem inv_smul_red (ha : a ≠ 0) {A : Matrix m m ℝ} (hA : IsUnit A.det) :
    (a • A)⁻¹ = a⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul,
    Matrix.mul_nonsing_inv A hA]

/-- A multiple of an invertible matrix is invertible. -/
private theorem isUnit_det_smul_red (ha : a ≠ 0) {A : Matrix m m ℝ} (hA : IsUnit A.det) :
    IsUnit (a • A).det := by
  rw [Matrix.det_smul]
  exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ ha)).mul hA

/-- The change of basis with `a⁻¹ I` multiplies the reads by `a`. -/
private theorem scaled_read_red (ha : a ≠ 0) (W : Matrix m n ℝ) :
    (a⁻¹ • (1 : Matrix m m ℝ))⁻¹ * W = a • W := by
  have h1 : IsUnit (1 : Matrix m m ℝ).det := by rw [Matrix.det_one]; exact isUnit_one
  rw [inv_smul_red (inv_ne_zero ha) h1, inv_inv, inv_one, Matrix.smul_mul, Matrix.one_mul]

omit [DecidableEq k] in
/-- A read times the matrix `s P` instead of `P`. -/
private theorem scaled_read_mul_red (ha : a ≠ 0) (s : ℝ) (W : Matrix m k ℝ) (P : Matrix k k ℝ) :
    (a⁻¹ • (1 : Matrix m m ℝ))⁻¹ * W * (s • P) = (a * s) • (W * P) := by
  rw [scaled_read_red ha, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

omit [DecidableEq k] in
/-- With `P / a` in the place of `P` nothing changes. -/
private theorem scaled_read_cancel_red (ha : a ≠ 0) (W : Matrix m k ℝ) (P : Matrix k k ℝ) :
    (a⁻¹ • (1 : Matrix m m ℝ))⁻¹ * W * (a⁻¹ • P) = W * P := by
  rw [scaled_read_mul_red ha, mul_inv_cancel₀ ha, one_smul]

omit [DecidableEq k] in
/-- The factors of `s G` and `s P` cancel in `G⁻¹ W P`. -/
private theorem scaled_inside_red {s : ℝ} (hs : s ≠ 0) {G : Matrix m m ℝ} (hG : IsUnit G.det)
    (W : Matrix m k ℝ) (P : Matrix k k ℝ) : (s • G)⁻¹ * W * (s • P) = G⁻¹ * W * P := by
  rw [inv_smul_red hs hG, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hs, one_smul]

/-- **The matrix `G` of a latent for rescaled reads:** some multiple `s G` passes the normalization
as `G` does, and the top block of `a W G s` has the fixed entries if that of `W G` has them. Without
normalization `s = a⁻¹`; for RMSNorm `s = 1`, as a triangular block stays triangular. -/
private theorem exists_scale_red (ν : Normalization) (m : Type) [Fintype m] [DecidableEq m]
    (ha : a ≠ 0) : ∃ s : ℝ, s ≠ 0 ∧ (∀ G : Matrix m m ℝ, ν.Passes G → ν.Passes (s • G))
      ∧ ∀ (w i j : ℕ) (c z : ℝ), fixedTop ν w i j = some c → z = c → a * s * z = c := by
  cases ν with
  | none =>
    refine ⟨a⁻¹, inv_ne_zero ha, fun G hG => isUnit_det_smul_red (inv_ne_zero ha) hG,
      fun w i j c z _ hz => ?_⟩
    rw [mul_inv_cancel₀ ha, one_mul, hz]
  | rms ε =>
    refine ⟨1, one_ne_zero, fun G hG => by rwa [one_smul], fun w i j c z hc hz => ?_⟩
    -- the fixed entries are `0`
    simp only [fixedTop] at hc
    split_ifs at hc with hij
    rw [hz, ← Option.some.inj hc, mul_zero]

end Rescale
/-- **Rescaled weights can be reduced as well,** when all reads are multiplied by `a ≠ 0` and the
write by `b`. -/
theorem PaperLayer.exists_reduced_rescale {T d : ℕ} {sees : Fin T → Fin T → Prop}
    [DecidableRel sees] {κ : PaperLayer} {q : ((κ.kind sees).spec (Fin d)).Wt}
    (h : ∃ q', (κ.kind sees).Inside q q' ∧ κ.Reduced d sees q') {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ q', (κ.kind sees).Inside ((κ.kind sees).rescale a b q) q' ∧ κ.Reduced d sees q' := by
  have ha' := inv_ne_zero ha
  have hno : ∀ {c : ℝ}, (none : Option ℝ) = some c → False := nofun
  obtain ⟨q', hq, hr⟩ := h
  cases κ with
  | attention H dh =>
    -- `P_i / a` and `P'_i / a`
    obtain ⟨P, P', hP, rfl⟩ := hq
    refine ⟨_, ⟨fun i => a⁻¹ • P i, fun i => a⁻¹ • P' i, fun i => ⟨isUnit_det_smul_red ha' (hP i).1,
      ?_, isUnit_det_smul_red ha' (hP i).2.2⟩, rfl⟩, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, (hP i).2.1]
    · rintro ((⟨i, x, y⟩ | ⟨i, x, y⟩ | ⟨i, x, y⟩) | ⟨p, x⟩) c hc
      · exact (congrFun (congrFun (scaled_read_cancel_red ha (q.1.1 i) (P i)) x) y).trans
          (hr (.inl (.inl (i, x, y))) c hc)
      · exact (hno hc).elim
      · exact (congrFun (congrFun (scaled_read_cancel_red ha (q.1.2.2 i) (P' i)) x) y).trans
          (hr (.inl (.inr (.inr (i, x, y)))) c hc)
      · exact (hno hc).elim
  | rotary H p ϑ =>
    obtain ⟨P, P', hP, rfl⟩ := hq
    refine ⟨_, ⟨fun i => a⁻¹ • P i, fun i => a⁻¹ • P' i, fun i => ⟨isUnit_det_smul_red ha' (hP i).1,
      ?_, isUnit_det_smul_red ha' (hP i).2.2⟩, rfl⟩, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, (hP i).2.1]
    · rintro ((⟨i, x, y⟩ | ⟨i, x, y⟩ | ⟨i, x, y⟩) | ⟨p, x⟩) c hc
      · exact (congrFun (congrFun (scaled_read_cancel_red ha (q.1.1 i) (P i)) x) y).trans
          (hr (.inl (.inl (i, x, y))) c hc)
      · exact (hno hc).elim
      · exact (congrFun (congrFun (scaled_read_cancel_red ha (q.1.2.2 i) (P' i)) x) y).trans
          (hr (.inl (.inr (.inr (i, x, y)))) c hc)
      · exact (hno hc).elim
  | tanh m => exact ⟨_, rfl, fun e c hc => (hno hc).elim⟩
  | gelu m => exact ⟨_, rfl, fun e c hc => (hno hc).elim⟩
  | swiglu m =>
    -- `c_j / a`
    obtain ⟨u, hu, rfl⟩ := hq
    refine ⟨_, ⟨fun j => a⁻¹ * u j, fun j => mul_ne_zero ha' (hu j), rfl⟩, ?_⟩
    rintro ((⟨x, j⟩ | ⟨x, j⟩) | ⟨j, x⟩) c hc
    · exact (hno hc).elim
    · refine Eq.trans ?_ (hr (.inl (.inr (x, j))) c hc)
      show ((a⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * q.1.2) x j * (a⁻¹ * u j) = q.1.2 x j * u j
      rw [scaled_read_red ha, Matrix.smul_apply, smul_eq_mul]
      field_simp
    · exact (hno hc).elim
  | geglu m =>
    obtain ⟨u, hu, rfl⟩ := hq
    refine ⟨_, ⟨fun j => a⁻¹ * u j, fun j => mul_ne_zero ha' (hu j), rfl⟩, ?_⟩
    rintro ((⟨x, j⟩ | ⟨x, j⟩) | ⟨j, x⟩) c hc
    · exact (hno hc).elim
    · refine Eq.trans ?_ (hr (.inl (.inr (x, j))) c hc)
      show ((a⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ * q.1.2) x j * (a⁻¹ * u j) = q.1.2 x j * u j
      rw [scaled_read_red ha, Matrix.smul_apply, smul_eq_mul]
      field_simp
    · exact (hno hc).elim
  | mla H dh dc dc' p ϑ ν ν' =>
    obtain ⟨σ, hσ, rfl⟩ := hq
    -- `s G`, `s' G'`, `Z / a`, `s' K_i`, `s K'_i`
    obtain ⟨s, hs, hsG, hsT⟩ := exists_scale_red ν (Fin dc) ha
    obtain ⟨s', hs', hsG', hsT'⟩ := exists_scale_red ν' (Fin dc') ha
    refine ⟨_, ⟨⟨s • σ.G, s' • σ.G', a⁻¹ • σ.Z, fun i => s' • σ.P i, fun i => s • σ.P' i⟩,
      ⟨hsG _ hσ.passes_G, hsG' _ hσ.passes_G', isUnit_det_smul_red ha' hσ.isUnit_Z, ?_,
        fun i => isUnit_det_smul_red hs' (hσ.isUnit_P i),
        fun i => isUnit_det_smul_red hs (hσ.isUnit_P' i)⟩, rfl⟩, ?_⟩
    · show a⁻¹ • σ.Z * _ = _ * (a⁻¹ • σ.Z)
      rw [Matrix.smul_mul, Matrix.mul_smul, hσ.commute_Z]
    rintro ((⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨i, x, y⟩ | ⟨i, x, y⟩ | ⟨i, x, y⟩ | ⟨i, x, y⟩) |
      ⟨p, x⟩) c hc
    · exact (congrFun (congrFun (scaled_read_mul_red ha s q.1.DKV σ.G) x) y).trans
        (hsT dc x y c _ hc (hr (.inl (.inl (x, y))) c hc))
    · exact (congrFun (congrFun (scaled_read_mul_red ha s' q.1.DQ σ.G') x) y).trans
        (hsT' dc' x y c _ hc (hr (.inl (.inr (.inl (x, y)))) c hc))
    · exact (congrFun (congrFun (scaled_read_cancel_red ha q.1.KR σ.Z) x) y).trans
        (hr (.inl (.inr (.inr (.inl (x, y))))) c hc)
    · exact (congrFun (congrFun (scaled_inside_red hs' hσ.passes_G'.isUnit_det (q.1.UQ i)
        (σ.P i)) x) y).trans (hr (.inl (.inr (.inr (.inr (.inl (i, x, y)))))) c hc)
    · exact (hno hc).elim
    · exact (congrFun (congrFun (scaled_inside_red hs hσ.passes_G.isUnit_det (q.1.UV i)
        (σ.P' i)) x) y).trans (hr (.inl (.inr (.inr (.inr (.inr (.inr (.inl (i, x, y)))))))) c hc)
    · exact (hno hc).elim
    · exact (hno hc).elim
  | mlaDirect H dh dc p ϑ ν =>
    obtain ⟨σ, hσ, rfl⟩ := hq
    -- `s G`, `Z / a`, `K_i / a`, `s K'_i`
    obtain ⟨s, hs, hsG, hsT⟩ := exists_scale_red ν (Fin dc) ha
    refine ⟨_, ⟨⟨s • σ.G, a⁻¹ • σ.Z, fun i => a⁻¹ • σ.P i, fun i => s • σ.P' i⟩,
      ⟨hsG _ hσ.passes_G, isUnit_det_smul_red ha' hσ.isUnit_Z, ?_,
        fun i => isUnit_det_smul_red ha' (hσ.isUnit_P i),
        fun i => isUnit_det_smul_red hs (hσ.isUnit_P' i)⟩, rfl⟩, ?_⟩
    · show a⁻¹ • σ.Z * _ = _ * (a⁻¹ • σ.Z)
      rw [Matrix.smul_mul, Matrix.mul_smul, hσ.commute_Z]
    rintro ((⟨x, y⟩ | ⟨x, y⟩ | ⟨i, x, y⟩ | ⟨i, x, y⟩ | ⟨i, x, y⟩ | ⟨i, x, y⟩) | ⟨p, x⟩) c hc
    · exact (congrFun (congrFun (scaled_read_mul_red ha s q.1.DKV σ.G) x) y).trans
        (hsT dc x y c _ hc (hr (.inl (.inl (x, y))) c hc))
    · exact (congrFun (congrFun (scaled_read_cancel_red ha q.1.KR σ.Z) x) y).trans
        (hr (.inl (.inr (.inl (x, y)))) c hc)
    · exact (congrFun (congrFun (scaled_read_cancel_red ha (q.1.Q i) (σ.P i)) x) y).trans
        (hr (.inl (.inr (.inr (.inl (i, x, y))))) c hc)
    · exact (hno hc).elim
    · exact (congrFun (congrFun (scaled_inside_red hs hσ.passes_G.isUnit_det (q.1.UV i)
        (σ.P' i)) x) y).trans (hr (.inl (.inr (.inr (.inr (.inr (.inl (i, x, y))))))) c hc)
    · exact (hno hc).elim
    · exact (hno hc).elim

end HyperLatent
