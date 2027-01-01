import Std

/-!
# Finite rooted trees with credits and edge budgets

We formalize the termination assertion in Section 12.6 of
Hexagon 2612.02598v2. The ordered representation permits
choosing any incident branch. No uniform bound is put on
the number of copies at an action or on fresh edge budgets.
-/

namespace Bounds562.Game

mutual
  inductive Tree where
    | node : Nat → Kids → Tree
  inductive Kids where
    | nil
    | cons : Nat → Tree → Kids → Kids
end

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

def Kids.count : Kids → Nat
  | nil => 0
  | cons _ _ l => l.count + 1

inductive Pick (d : Nat) (x : Tree) : Kids → Kids → Prop where
  | first (l : Kids) : Pick d x (cons d x l) l
  | next {l r : Kids} (e : Nat) (y : Tree) (h : Pick d x l r) :
      Pick d x (cons e y l) (cons e y r)

theorem Pick.less (h : Pick d x l r) : r.count < l.count := by
  induction h with
  | first => exact Nat.lt_succ_self _
  | next _ _ _ ih => exact Nat.succ_lt_succ ih

def Has (l : Kids) (d : Nat) (x : Tree) := ∃ r, Pick d x l r

theorem Has.head (d : Nat) (x : Tree) (l : Kids) : Has (cons d x l) d x := ⟨l,.first l⟩

theorem Has.tail (e : Nat) (y : Tree) (h : Has l d x) : Has (cons e y l) d x := by
  obtain ⟨r,t⟩ := h
  exact ⟨_,.next e y t⟩

theorem Has.empty (h : Has nil d x) : False := by
  obtain ⟨_,t⟩ := h
  cases t

#print axioms Pick.less
#print axioms Has.empty
end Bounds562.Game
