import ErdosGraph3.InducedCyclesBase

/-!
# A minimal edge set with prescribed excess

Remove unnecessary edges. If a vertex of degree one remained,
deleting its edge would preserve the edge excess.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

/-- At least r more edges than incident vertices. -/
def Dense (E : Finset (Finset V)) (r : ℕ) := E.Nonempty ∧ #(nodes E)+r ≤ #E

structure Tight (F : Finset (Finset V)) (r : ℕ) : Prop where
  active : F.Nonempty
  size : #F = #(nodes F)+r
  low : ∀ x ∈ nodes F, 2 ≤ inc F x

lemma min_nodes (h : Pairs F) (e : F.Nonempty) : 2 ≤ #(nodes F) := by
  obtain ⟨a,i⟩ := e
  exact (h a i).ge.trans (card_le_card (in_nodes i))

lemma Dense.two_le (h : Dense F r) (p : Pairs F) : 2+r ≤ #F :=
  (Nat.add_le_add_right (min_nodes p h.1) r).trans h.2

lemma loss (i : e ∈ F) (d : inc F x = 1) (j : x ∈ e) :
    nodes (F.erase e) ⊆ (nodes F).erase x := by
  intro y l
  refine mem_erase.mpr ⟨?_,nodes_sub (erase_subset _ _) l⟩
  rintro rfl
  obtain ⟨a,u,b⟩ := mem_nodes.mp l
  have v := (card_le_one.mp (show #(F.filter (y ∈ ·)) ≤ 1 from d.le))
    a (mem_filter.mpr ⟨(mem_erase.mp u).2,b⟩) e (mem_filter.mpr ⟨i,j⟩)
  exact (mem_erase.mp u).1 v

theorem select_tight (p : Pairs E) (d : Dense E r) :
    ∃ F ⊆ E, Tight F r := by
  let K := E.powerset.filter fun F => Dense F r
  have e : E ∈ K := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),d⟩
  obtain ⟨F,i,v⟩ := exists_min_image K card ⟨_,e⟩
  obtain ⟨u,q⟩ := mem_filter.mp i
  have j := mem_powerset.mp u
  have a := q.two_le (p.sub j)
  have l (f) (h : f ∈ F) : #(nodes (F.erase f))+r ≥ #F := by
    have t := card_erase_add_one h
    by_contra! w
    have y : F.erase f ∈ K := mem_filter.mpr ⟨mem_powerset.mpr
      ((erase_subset f _).trans j),card_pos.mp (by omega),by omega⟩
    have := v _ y
    omega
  have g : #F = #(nodes F)+r := by
    obtain ⟨f,h⟩ := q.1
    have := card_le_card (nodes_sub (erase_subset f F))
    have := l f h
    have := q.2
    omega
  refine ⟨F,j,q.1,g,?_⟩
  intro x t
  obtain ⟨f,h,y⟩ := mem_nodes.mp t
  have o := pos.mpr t
  by_contra! z
  have m := card_le_card (loss h (by omega : inc F x = 1) y)
  have := card_erase_add_one t
  have := l f h
  omega

#print axioms min_nodes
#print axioms select_tight
end Bounds614.Cycles
