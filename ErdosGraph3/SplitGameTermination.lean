import ErdosGraph3.SplitGameClosure

/-!
# Termination for arbitrary finite replacements

A singleton can only spend credit. Its replacements are trees
of smaller-credit vertices, which can be joined using the
attachment theorem. Structural induction finishes the proof
for every finite initial tree under the primitive moves.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

theorem assemble (u : Safe (node c nil)) (l : Kids)
    (h : ∀ d x, Has l d x → Safe x) : Safe (node c l) := by
  induction l using Kids.rec (motive_1 := fun _ => True) with
  | node => trivial
  | nil => exact u
  | cons d x l _ ih =>
    exact graft (h d x (Has.head d x l)) (ih fun e y t => h e y (t.tail d x)) d

theorem grown (h : ∀ d, d < c → Safe (node d nil)) (g : Grow c nil x) : Safe x := by
  induction g with
  | root v _ ih =>
    exact assemble (h _ v) _ (fun d y t => ih d y t Has.empty)

theorem singleton (c : Nat) : Safe (node c nil) := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    apply safe_of_moves
    intro y u
    cases u with
    | cross p _ => cases p
    | spend g => exact grown ih g

theorem move_wf : WellFounded Move := by
  constructor
  intro x
  change Safe x
  induction x using Tree.rec (motive_2 := fun l => ∀ c, Safe (node c l)) with
  | node a l ih => exact ih a
  | nil => exact singleton _
  | cons d y l u v c => exact graft u (v c) d

#print axioms singleton
#print axioms move_wf
end Bounds562.Game
