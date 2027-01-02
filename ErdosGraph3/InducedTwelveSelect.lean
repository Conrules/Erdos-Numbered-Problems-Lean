import ErdosGraph3.InducedWideInterval

/-!
# Reducing the subdivision test to even subsets

A set of paths whose endpoints lie in at most as many vertices
contains a nonempty even subfamily. The latter uses no more edges
than the specified number of vertices.
-/

noncomputable section
namespace Bounds614.Twelve
open Finset SimpleGraph Real
open scoped Classical

open Cycles

variable {B E : Type} [DecidableEq B] {P : Finset E} {A : Finset B} {f : E → Finset B}

/-- Pass to the edge indices of a circuit. This permits testing a
small set of even subsets instead of every set of path indices. -/
theorem select (i : Function.Injective f) (p : ∀ j, #(f j) = 2)
    (h : ∀ j ∈ P, f j ⊆ A) (e : P.Nonempty) (b : #A ≤ #P) :
    ∃ J ⊆ P, J.Nonempty ∧ #J ≤ #A ∧ Euler (J.image f) := by
  have l : nodes (P.image f) ⊆ A := by
    intro x j
    obtain ⟨_,m,v⟩ := mem_nodes.mp j
    obtain ⟨y,u,rfl⟩ := mem_image.mp m
    exact h y u v
  have r : Pairs (P.image f) := by
    intro _ j
    obtain ⟨y,_,rfl⟩ := mem_image.mp j
    exact p y
  have d : Dense (P.image f) 0 :=
    ⟨e.image _,by rw [Nat.add_zero,card_image_of_injective _ i]; exact (card_le_card l).trans b⟩
  obtain ⟨F,u,c⟩ := d.circuit r
  let J := P.filter fun j => f j ∈ F
  have z : J.image f = F := by
    ext w
    constructor
    · intro m
      obtain ⟨_,a,rfl⟩ := mem_image.mp m
      exact (mem_filter.mp a).2
    intro m
    obtain ⟨j,a,rfl⟩ := mem_image.mp (u m)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨a,m⟩,rfl⟩
  have v : #J = #F := by rw [←z,card_image_of_injective _ i]
  refine ⟨J,filter_subset _ _,?_,?_,by rw [z]; exact c.euler⟩
  · exact card_pos.mp (by rw [v]; exact card_pos.mpr c.1)
  rw [v,c.size (r.sub u)]
  exact card_le_card ((nodes_sub u).trans l)

lemma parity [DecidableEq E] {x : B} {D : Finset E} [Fintype E] (i : Function.Injective f)
    (u : Euler (P.image f)) (e : univ.filter (fun j => x ∈ f j) = D) :
    Even (#(D.filter (· ∈ P))) := by
  have r : (P.image f).filter (x ∈ ·) = (D.filter (· ∈ P)).image f := by
    rw [←e,filter_image]
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and,and_comm]
  rw [←card_image_of_injective _ i,←r]
  have v : #((P.image f).filter (x ∈ ·)) = inc (P.image f) x := by
    unfold inc
    exact congrArg Finset.card (Finset.ext fun _ => by simp only [mem_filter])
  rw [v]
  exact u x

#print axioms select
#print axioms parity
end Bounds614.Twelve
