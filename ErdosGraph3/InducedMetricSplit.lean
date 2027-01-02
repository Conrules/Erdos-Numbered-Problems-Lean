import ErdosGraph3.InducedMetricSpokes

/-!
# Separating the edges at one vertex

Represent the incident edges by a set of endpoints distinct from the vertex.
-/

noncomputable section
namespace Bounds614.Metric
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

lemma incident_pair (p : Pairs F) (i : e ∈ F) (h : x ∈ e) :
    ∃ y, e = ({x,y} : Finset V) := by
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (p _ i)
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact ⟨_,rfl⟩
  exact ⟨_,pair_comm _ _⟩

lemma size_at (x : V) (b : x ∉ nodes H) (S : Finset V) : inc (H ∪ spokes x S) x = #S := by
  have v : (H ∪ spokes x S).filter (x ∈ ·) = spokes x S := by
    ext e
    rw [mem_filter,mem_union]
    exact ⟨fun j => j.1.resolve_left (fun i => b (in_nodes i j.2)),
      fun i => ⟨Or.inr i,contact i⟩⟩
  rw [inc,v,spoke_card]

theorem star_split (p : Pairs F) (x : V) :
    ∃ H S, F = H ∪ spokes x S ∧ x ∉ nodes H ∧ x ∉ S ∧ #S = inc F x := by
  let S := (nodes F).filter fun y => ({x,y} : Finset V) ∈ F
  let H := F.filter (x ∉ ·)
  have b : x ∉ nodes H := by
    intro i
    obtain ⟨e,j,h⟩ := mem_nodes.mp i
    exact (mem_filter.mp j).2 h
  have v : F = H ∪ spokes x S := by
    ext e
    constructor
    · intro i
      by_cases g : x ∈ e
      · obtain ⟨y,rfl⟩ := incident_pair p i g
        exact mem_union_right _ (spoke_mem (mem_filter.mpr ⟨in_nodes i (by simp),i⟩) _)
      exact mem_union_left _ (mem_filter.mpr ⟨i,g⟩)
    intro i
    rcases mem_union.mp i with j|j
    · exact (mem_filter.mp j).1
    obtain ⟨y,u,rfl⟩ := mem_image.mp j
    exact (mem_filter.mp u).2
  have d : x ∉ S := by
    intro i
    have := p _ (mem_filter.mp i).2
    simp at this
  exact ⟨H,S,v,b,d,by rw [v,size_at x b]⟩

#print axioms incident_pair
#print axioms size_at
#print axioms star_split
end Bounds614.Metric
