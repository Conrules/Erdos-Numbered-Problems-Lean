import ErdosGraph3.InducedSubdivisionPath

/-!
# Recovering a path from any of its edges

Positive subdivision ensures that every edge contains an internal vertex.
Its coordinates identify which path the edge belongs to.
-/

noncomputable section
namespace Bounds614.Subdivision
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (edges edge_rep edge_subset star_card pair_mem to_pair)
open Sum (inl inr)
open Assembly (Supported Exterior Witness)
variable {B E : Type} {A : Finset B} {P Q : Finset E}
  {S T Y : Finset (B ⊕ E × ℕ)} {e f : E} {x y z : B}
  {k n m d p q r t i j : ℕ}

variable (D : Network B E)

lemma arc_internal (h : i < D.span e) :
    ∃ j, 0 < j ∧ j < D.span e ∧ inr (e,j) ∈ arc D e i := by
  have := D.large e
  by_cases v : i = 0
  · subst i
    refine ⟨1,by omega,by omega,?_⟩
    rw [←inside D (by omega : 0 < 1) (by omega : 1 < D.span e)]
    simp [arc]
  refine ⟨i,by omega,h,?_⟩
  rw [←inside D (by omega : 0 < i) h]
  exact mem_insert_self _ _

lemma which_arc (v : inr (e,i) ∈ arc D f j) : f = e ∧ (j = i ∨ j+1 = i) := by
  simp only [arc,mem_insert,mem_singleton] at v
  rcases v with w|w
  · exact (coord D w.symm).imp_right Or.inl
  exact (coord D w.symm).imp_right Or.inr

lemma arc_injective (e : E) : Function.Injective (arc D e) := by
  intro i j v
  have b : point D e i ∈ arc D e j := v ▸ mem_insert_self _ _
  have c : point D e j ∈ arc D e i := v.symm ▸ mem_insert_self _ _
  simp only [arc,mem_insert,mem_singleton,(distinct D e).eq_iff] at b c
  omega

lemma arc_path (h : i < D.span e) (v : arc D e i = arc D f j) : f = e := by
  obtain ⟨l,_,_,b⟩ := arc_internal D h
  rw [v] at b
  exact (which_arc D b).1

#print axioms arc_internal
#print axioms which_arc
#print axioms arc_injective
#print axioms arc_path
end Bounds614.Subdivision
