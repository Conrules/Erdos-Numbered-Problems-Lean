import ErdosGraph3.SplitGameTree

/-!
# The two primitive moves

A crossing strictly reduces the traversed budget and reattaches
the remainder at the destination. A paid operation creates a
finite tree of strictly lower root credits. Each child can be a
fresh vertex with the same freedom, or an entire old branch
with its edge. The same old branch can be used any finite number
of times. Lowering and pruning are treated separately.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

inductive Grow (c : Nat) (l : Kids) : Tree → Prop where
  | root {a : Nat} {m : Kids} (h : a < c)
      (sub : ∀ d x, Has m d x → ¬Has l d x → Grow c l x) : Grow c l (node a m)

inductive Move : Tree → Tree → Prop where
  | cross {c a d e : Nat} {l r m : Kids} (p : Pick d (node a m) l r) (h : e < d) :
      Move (node a (cons e (node c r) m)) (node c l)
  | spend {c : Nat} {l : Kids} {x : Tree} (g : Grow c l x) : Move x (node c l)

def Safe (x : Tree) : Prop := Acc Move x

theorem Safe.after (h : Safe x) (s : Move y x) : Safe y := Acc.inv h s

theorem safe_of_moves (h : ∀ y, Move y x → Safe y) : Safe x := Acc.intro _ h

theorem safe_zero : Safe (node 0 nil) := by
  apply safe_of_moves
  intro y h
  cases h with
  | cross p _ => cases p
  | spend g =>
    cases g with
    | root p _ => exact False.elim (Nat.not_lt_zero _ p)

#print axioms Safe.after
#print axioms safe_zero
end Bounds562.Game
