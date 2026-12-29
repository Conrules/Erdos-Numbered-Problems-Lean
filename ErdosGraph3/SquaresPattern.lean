import ErdosGraph3.ForcingMin
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Two squares sharing an edge. The pattern for Erdős 766 at (6,7)

B₂ is the Cartesian product of K₂ and a two-leaf star.
The two length-three paths run between 0 and 1 and use
disjoint pairs of internal vertices. Copies need not be induced.
For comparison see https://arxiv.org/abs/2604.11366 .
-/

noncomputable section
namespace Bounds766.Squares
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v w a b c d : V}

def book : SimpleGraph (Fin 6) :=
  edge 0 1 ⊔ edge 0 2 ⊔ edge 2 3 ⊔ edge 3 1 ⊔ edge 0 4 ⊔ edge 4 5 ⊔ edge 5 1

lemma book_size : book.edgeSet.ncard = 7 := by
  let E : Finset (Sym2 (Fin 6)) :=
    {s(0,1),s(0,2),s(2,3),s(3,1),s(0,4),s(4,5),s(5,1)}
  have h : book.edgeSet = (E : Set (Sym2 (Fin 6))) := by
    simp only [book,edgeSet_sup]
    repeat rw [edgeSet_edge_of_ne (by decide)]
    ext e
    simp only [Set.mem_union,Set.mem_singleton_iff,mem_coe,E,mem_insert,mem_singleton]
    tauto
  rw [h,Set.ncard_coe_finset]
  decide

/-- Internal vertices a,b of a path x,a,b,y. -/
structure Arm (G : SimpleGraph V) (x y a b : V) : Prop where
  left : G.Adj x a
  middle : G.Adj a b
  right : G.Adj b y
  ay : a ≠ y
  bx : b ≠ x

def Intersects (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y a b c d⦄, G.Adj x y → Arm G x y a b → Arm G x y c d →
    a = c ∨ a = d ∨ b = c ∨ b = d

theorem book_copy (xy : G.Adj x y) (p : Arm G x y a b) (q : Arm G x y c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) : book ⊑ G := by
  let f : Fin 6 → V := ![x,y,a,b,c,d]
  have inj : Function.Injective f := by
    have n := xy.ne
    have xa := p.left.ne
    have ab := p.middle.ne
    have by' := p.right.ne
    have ay := p.ay
    have bx := p.bx
    have xc := q.left.ne
    have cd := q.middle.ne
    have dy := q.right.ne
    have cy := q.ay
    have dx := q.bx
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  refine isContained_iff_exists_le_comap.mpr ⟨⟨f,inj⟩,?_⟩
  simp only [book,sup_le_iff,edge_le_iff]
  exact ⟨⟨⟨⟨⟨⟨.inr xy,.inr p.left⟩,.inr p.middle⟩,.inr p.right⟩,
    .inr q.left⟩,.inr q.middle⟩,.inr q.right⟩

theorem intersects (no : ¬ book ⊑ G) : Intersects G := by
  intro x y a b c d xy p q
  by_contra! r
  exact no (book_copy xy p q r.1 r.2.1 r.2.2.1 r.2.2.2)

#print axioms book_size
#print axioms intersects
end Bounds766.Squares
