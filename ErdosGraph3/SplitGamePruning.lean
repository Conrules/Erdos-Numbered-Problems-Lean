import ErdosGraph3.SplitGameTermination

/-!
# Arbitrary pruning, decreases and permutations

The left tree is obtained from the right by pruning while
keeping the root component, decreasing labels, and reordering
siblings anywhere. The matched branch on the right can be
chosen at any position. Different branches must use different
occurrences, even if their data agree.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

theorem Pick.swap (h : Pick d x l m) (t : Pick e y m r) :
    ∃ n, Pick e y l n ∧ Pick d x n r := by
  induction h generalizing r with
  | first => exact ⟨_,.next _ _ t,.first _⟩
  | next b z p ih =>
    cases t with
    | first => exact ⟨_,.first _,p⟩
    | next _ _ q =>
      obtain ⟨_,j,k⟩ := ih q
      exact ⟨_,.next b z j,.next b z k⟩

mutual
  inductive Below : Tree → Tree → Prop where
    | root {a b : Nat} {l m : Kids} (h : a ≤ b) (k : Fits l m) :
        Below (node a l) (node b m)
  inductive Fits : Kids → Kids → Prop where
    | empty (m : Kids) : Fits nil m
    | add {d e : Nat} {x y : Tree} {l m r : Kids} (p : Pick e y m r)
        (v : d ≤ e) (w : Below x y) (t : Fits l r) : Fits (cons d x l) m
end

theorem Below.refl (x : Tree) : Below x x := by
  induction x using Tree.rec (motive_2 := fun l => Fits l l) with
  | node _ _ ih => exact .root (Nat.le_refl _) ih
  | nil => exact .empty _
  | cons _ _ _ u t => exact .add (.first _) (Nat.le_refl _) u t

theorem Below.out (h : Below (node a l) y) :
    ∃ b m, y = node b m ∧ a ≤ b ∧ Fits l m := by
  cases h with
  | root u v => exact ⟨_,_,rfl,u,v⟩

#print axioms Pick.swap
#print axioms Below.refl
end Bounds562.Game
