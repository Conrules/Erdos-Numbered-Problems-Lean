import ErdosGraph3.SplitGameMove

/-!
# Aligning two trees

Matched credits and edge budgets obey R. The larger tree can
have extra branches satisfying Q. This one relation will serve
both for attaching safe trees and for simulating pruning.
-/

namespace Bounds562.Game

open Tree Kids

mutual
  inductive Link (R : Nat → Nat → Prop) (Q : Nat → Tree → Prop) : Tree → Tree → Prop where
    | root {a b : Nat} {l m : Kids} (h : R a b) (t : Track R Q l m) :
        Link R Q (node a l) (node b m)
  inductive Track (R : Nat → Nat → Prop) (Q : Nat → Tree → Prop) : Kids → Kids → Prop where
    | nil : Track R Q Kids.nil Kids.nil
    | pair {d e : Nat} {x y : Tree} {l m : Kids}
        (h : R d e) (k : Link R Q x y) (s : Track R Q l m) :
        Track R Q (cons d x l) (cons e y m)
    | extra {d : Nat} {x : Tree} {l m : Kids}
        (h : Q d x) (s : Track R Q l m) : Track R Q l (cons d x m)
end

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

variable {R : Nat → Nat → Prop} {Q : Nat → Tree → Prop}

theorem Link.ident (u : ∀ n, R n n) (x : Tree) : Link R Q x x := by
  induction x using Tree.rec (motive_2 := fun l => Track R Q l l) with
  | node a l ih => exact .root (u a) ih
  | nil => exact .nil
  | cons d x l ih j => exact .pair (u d) ih j

theorem Track.ident (u : ∀ n, R n n) (l : Kids) : Track R Q l l := by
  have t : Link R Q (node 0 l) (node 0 l) := Link.ident u _
  cases t with
  | root _ j => exact j

theorem Link.out (t : Link R Q x (node b m)) :
    ∃ a l, x = node a l ∧ R a b ∧ Track R Q l m := by
  cases t with
  | root h j => exact ⟨_,_,rfl,h,j⟩

#print axioms Link.ident
#print axioms Track.ident
end Bounds562.Game
