import Mathlib.Data.Fin.Basic

/-!
# Two networks, layer by layer

A network with `m` layers after the first one is `Fin.foldl m f x`: layer `l` takes the state `s` to
`f s l`, and `x` is the state after the first layer.

* `foldl_rel`: if a relation holds between the first states of two networks, and every layer keeps
  it, then it holds between their last states.
-/

namespace GraphNets

/-- **Induction over the layers of two networks.** `R l` is the relation between the states after
`l` of the layers. -/
theorem foldl_rel {m : ℕ} {α β : Type*} {f : α → Fin m → α} {g : β → Fin m → β} {x : α} {y : β}
    (R : Fin (m + 1) → α → β → Prop) (h0 : R 0 x y)
    (h : ∀ l a b, R l.castSucc a b → R l.succ (f a l) (g b l)) :
    R (Fin.last m) (Fin.foldl m f x) (Fin.foldl m g y) := by
  induction m with
  | zero =>
    rw [Fin.foldl_zero, Fin.foldl_zero]
    exact h0
  | succ m ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, ← Fin.succ_last]
    exact h _ _ _ (ih (fun l => R l.castSucc) h0 fun l a b hab => h l.castSucc a b hab)

end GraphNets
