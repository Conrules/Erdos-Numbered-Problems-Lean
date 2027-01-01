import ErdosGraph3.SplitGameBank

/-!
# Funding every attachment to a lower-credit copy

An old edge with a credit sum is sufficient for every lower
root credit. For the edge just traversed, the crossing can
subtract one because the next expenditure is immediate.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

theorem Below.credit_le (p : Below x y) : credit x ≤ credit y := by
  cases p with
  | root h _ => exact h

theorem Below.bank (p : Below x y) : Below (Game.bank x) (Game.bank y) := by
  induction p using Below.rec (motive_2 := fun l m _ =>
      ∀ a b, a ≤ b → Fits (fund a l) (fund b m)) with
  | root h _ ih => exact .root h (ih _ _ h)
  | empty => exact .empty _
  | add p _ w _ ih j a b e =>
    exact .add (p.fund b) (Nat.add_le_add e w.credit_le) ih (j a b e)

def Reserve (c : Nat) (l m : Kids) :=
  ∀ d x, Has l d x → ∃ e, Has m e (bank x) ∧ ∀ i, i < c → i+credit x ≤ e

theorem enough (c : Nat) (l : Kids) : Reserve c l (fund c l) :=
  fun _ _ p => ⟨_,p.fund c,fun _ j => Nat.add_le_add_right (Nat.le_of_lt j) _⟩

theorem Reserve.more (h : Reserve c l m) (d : Nat) (x : Tree) :
    Reserve c (cons d x l) (cons (c-1+credit x) (bank x) m) := by
  rintro _ _ ⟨_,p⟩
  cases p with
  | first =>
    exact ⟨_,Has.head _ _ _,fun i j => Nat.add_le_add_right (by omega) _⟩
  | next _ _ t =>
    obtain ⟨e,k,z⟩ := h _ _ ⟨_,t⟩
    exact ⟨e,k.tail _ _,z⟩

#print axioms Below.bank
#print axioms Reserve.more
end Bounds562.Game
