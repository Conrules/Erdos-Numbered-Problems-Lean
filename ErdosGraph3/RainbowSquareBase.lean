import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Erdős 810. Rainbow squares and partial Latin rectangles

The palette is arbitrary. In the graph version adjacent
edges are allowed to repeat a colour unless they lie on a
four-cycle. In the rectangle version we impose properness.
A later argument will remove the cost of this restriction.

See Burr, Erdős, Graham and Sós, Maximal antiramsey graphs
and the strong chromatic number (1989), p. 273.
https://www.erdosproblems.com/810
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {V K : Type*} {G : SimpleGraph V} {c : V → V → K}
  {a b d x y z w : V} {i j : K} {n : ℕ}

def Separate {T : Type*} (a b c d : T) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def Square (G : SimpleGraph V) (x y z w : V) : Prop :=
  Separate x y z w ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ G.Adj w x

def Rainbow (G : SimpleGraph V) (c : V → V → K) : Prop :=
  (∀ x y, G.Adj x y → c x y = c y x) ∧
    ∀ x y z w, Square G x y z w → Separate (c x y) (c y z) (c z w) (c w x)

def Proper (G : SimpleGraph V) (c : V → V → K) : Prop :=
  ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → c x y = c x z → y = z

structure Latin {X Y : Type*} (R : X → Y → Prop) (c : X → Y → K) : Prop where
  row : ∀ ⦃x y v⦄, R x y → R x v → c x y = c x v → y = v
  col : ∀ ⦃x u y⦄, R x y → R u y → c x y = c u y → x = u
  opp : ∀ ⦃x u y v⦄, R x y → R u v → R x v → R u y → c x y = c u v → x = u

lemma Latin.swap {X Y : Type*} {R : X → Y → Prop} {c : X → Y → K}
    (t : Latin R c) : Latin (flip R) (flip c) where
  row := fun _ _ _ a b h => t.col a b h
  col := fun _ _ _ a b h => t.row a b h
  opp := by
    intro y v x u p q r s e
    have a := t.opp p q s r e
    subst u
    exact t.row p q e

lemma square_of (p : G.Adj x y) (q : G.Adj y z) (r : G.Adj z w) (s : G.Adj w x)
    (h : x ≠ z) (g : y ≠ w) : Square G x y z w :=
  ⟨⟨p.ne,h,s.ne.symm,q.ne,g,r.ne⟩,p,q,r,s⟩

lemma Rainbow.latin (r : Rainbow G c) (p : Proper G c) : Latin G.Adj c where
  row := p
  col := fun x u y h k e =>
    p h.symm k.symm (((r.1 _ _ h).symm.trans e).trans (r.1 _ _ k))
  opp := by
    intro x u y v a b h k e
    by_contra g
    have l : y ≠ v := by
      rintro rfl
      exact g (p a.symm b.symm (((r.1 _ _ a).symm.trans e).trans (r.1 _ _ b)))
    exact (r.2 _ _ _ _ (square_of a k.symm b h.symm g l)).2.1 e

lemma Rainbow.unique (r : Rainbow G c) (a : G.Adj x y) (b : G.Adj x z)
    (e : c x y = c x z) (yz : y ≠ z) (p : G.Adj w y) (q : G.Adj w z) : x = w := by
  by_contra h
  exact (r.2 _ _ _ _ (square_of a p.symm q b.symm h yz)).2.2.1 (e.trans (r.1 _ _ b))

#print axioms Latin.swap
#print axioms Rainbow.latin
#print axioms Rainbow.unique
end Bounds810
