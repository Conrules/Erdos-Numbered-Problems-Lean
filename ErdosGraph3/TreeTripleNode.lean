import ErdosGraph3.TreeTripleCell

/-!
# Colouring by both branching nodes

At each prefix and on each side, the crossing triple may depend
arbitrarily on the branching node of the closer pair, including
its prefix. Only the points below the two indicated nodes are
invisible to this rule.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

namespace Cube
variable {n h k : ℕ}

variable {x y w q : Word n} {i j : Fin n} {b : Bool} {c : Finset (Word n) → Bool}

def LocalRule (c : Finset (Word n) → Bool) : Prop :=
  ∀ (w : Word n) (i : Fin n) (b : Bool), ∃ f : Node n → Bool,
    Cross node c f (child w i b) (child w i (!b))

lemma LocalRule.split (g : LocalRule c) (w : Word n) (i : Fin n) :
    Fork node c (child w i false) (child w i true) := by
  refine ⟨?_,⟨(i.val,mask w i.val),?_⟩,g w i false,g w i true⟩
  · apply disjoint_left.mpr
    intro x u v
    exact Bool.false_ne_true ((mem_child.mp u).2.symm.trans (mem_child.mp v).2)
  intro x u y v
  exact ⟨label u v,label v u⟩

theorem LocalRule.on_cell (g : LocalRule c) (w : Word n) (p : h ≤ n) :
    Tree node c h (cell w h) := by
  induction h generalizing w with
  | zero =>
    rw [cell_zero]
    exact .leaf _
  | succ h ih =>
    let i : Fin n := ⟨h,p⟩
    have a : h ≤ n := by omega
    rw [partition w i]
    exact .join (g.split w i) (ih _ a) (ih _ a)

theorem LocalRule.tree (g : LocalRule c) : Tree node c n univ := by
  rw [←full (fun _ : Fin n => false)]
  exact g.on_cell _ le_rfl

theorem LocalRule.product (g : LocalRule c) (p : 0 < n) :
    2*(n+1) ≤ cap c false univ * cap c true univ := g.tree.product p

theorem LocalRule.witness (g : LocalRule c) (p : 0 < n) (l : (k-1)^2 < 2*(n+1)) :
    ∃ X : Finset (Word n), #X = k ∧ ∃ z, MonoOn 3 c X z := by
  obtain ⟨S,_,i,h⟩ := g.tree.witness p l
  exact ⟨S,i,h⟩
end Cube

#print axioms Cube.LocalRule.tree
#print axioms Cube.LocalRule.product
#print axioms Cube.LocalRule.witness
end Bounds564
