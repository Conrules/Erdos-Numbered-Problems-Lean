import ErdosGraph3.InducedCyclesExterior

/-!
# At most two central contacts for a circuit

Select one actual contact for each exterior vertex that
uses a root edge. Both ends of each such contact are retained.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Bounds544.Shearer (deg)
open RamseyGaps.Trace (near mem_near)

def hits (F : Finset (Finset V)) (z : V) :=
  ((nodes F).erase z).filter fun x => {x,z} ∈ F

lemma hits_le (F : Finset (Finset V)) (z : V) : #(hits F z) ≤ inc F z := by
  apply card_le_card_of_injOn (fun x => ({x,z} : Finset V))
  · intro x i
    exact mem_filter.mpr ⟨(mem_filter.mp i).2,by simp⟩
  intro x i y _ h
  change ({x,z} : Finset V) = {y,z} at h
  have b : x ∈ ({y,z} : Finset V) := by rw [←h];simp
  have l := (mem_erase.mp (mem_filter.mp i).1).1
  simpa [l] using b

lemma Circuit.le_two (h : Circuit F) (z : V) : inc F z ≤ 2 := by
  by_cases i : z ∈ nodes F
  · exact (h.2 _ i).le
  rw [off i]
  decide

theorem anchors (h : F ⊆ edges (contract G A z) S) (d : Circuit F) :
    ∃ X ⊆ A, #X ≤ 2 ∧ (∀ a ∈ X, 1 ≤ deg G ((nodes F).erase z) a) ∧
      ∀ x ∈ hits F z, 1 ≤ deg G X x := by
  have p (x) (i : x ∈ hits F z) : ∃ a ∈ A, G.Adj x a := by
    obtain ⟨v,e⟩ := mem_filter.mp i
    have j := (mem_erase.mp v).1
    have u := ((pair_mem j).mp (h e)).2.2
    obtain ⟨a,t⟩ := card_pos.mp ((to_root G A j).mp u)
    exact ⟨a,mem_near.mp t⟩
  letI : Nonempty V := ⟨z⟩
  choose! f w e using p
  refine ⟨(hits F z).image f,?_,card_image_le.trans ((hits_le F z).trans (d.le_two z)),?_,?_⟩
  · intro y t
    obtain ⟨x,i,rfl⟩ := mem_image.mp t
    exact w x i
  · intro y t
    obtain ⟨x,i,rfl⟩ := mem_image.mp t
    exact card_pos.mpr ⟨x,mem_near.mpr ⟨(mem_filter.mp i).1,(e x i).symm⟩⟩
  intro x i
  exact card_pos.mpr ⟨f x,mem_near.mpr ⟨mem_image_of_mem f i,e x i⟩⟩

#print axioms hits_le
#print axioms anchors
end Bounds614.Cycles
