import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Two-step supports for edges at distance less than three

We use extended vertex distance, including infinity between
components, as in google-deepmind/formal-conjectures,
FormalConjectures/ErdosProblems/934.lean. For a distance of
one we switch the first endpoint and traverse its edge. For a
distance of zero we take a two-step excursion.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {x u y v : V}

def HasFarEdges (G : SimpleGraph V) (t : ℕ) :=
  ∃ x u y v, G.Adj x u ∧ G.Adj y v ∧
    ∀ i ∈ ({x,u} : Set V), ∀ j ∈ ({y,v} : Set V), (t : ℕ∞) ≤ G.edist i j

def joint (G : SimpleGraph V) (x y : V) := ∃ z, G.Adj x z ∧ G.Adj y z

theorem short (edge : G.Adj x u) (h : G.edist x y < (3:ℕ∞)) :
    joint G x y ∨ joint G u y := by
  have two : G.edist x y ≤ 2 :=
    (ENat.lt_add_one_iff (by simp : (2:ℕ∞) ≠ ⊤)).mp (by rw [show (2:ℕ∞)+1 = 3 by rfl]; exact h)
  rcases two.eq_or_lt with eq|lt
  · obtain ⟨z,hz⟩ := (edist_eq_two_iff.mp eq).2.2
    exact Or.inl ⟨z,G.mem_commonNeighbors.mp hz⟩
  have one : G.edist x y ≤ 1 :=
    by simpa using lt
  rcases edist_le_one_iff_adj_or_eq.mp one with adj|rfl
  · exact Or.inr ⟨x,edge.symm,adj.symm⟩
  exact Or.inl ⟨u,edge,edge⟩

def Near (G : SimpleGraph V) :=
  ∀ x u y v, G.Adj x u → G.Adj y v →
    joint G x y ∨ joint G x v ∨ joint G u y ∨ joint G u v

theorem near_of_not_far (h : ¬HasFarEdges G 3) : Near G := by
  intro x u y v hx hy
  by_contra bad
  apply h
  refine ⟨x,u,y,v,hx,hy,?_⟩
  intro i hi j hj
  change (3:ℕ∞) ≤ G.edist i j
  by_contra! lt
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact bad ((short hx lt).imp_right (fun q => Or.inr (Or.inl q)))
  · exact bad (Or.inr ((short hx lt).imp_right (fun q => Or.inr q)))
  · rcases short hx.symm lt with a|a
    · exact bad (Or.inr (Or.inr (Or.inl a)))
    exact bad (Or.inl a)
  rcases short hx.symm lt with a|a
  · exact bad (Or.inr (Or.inr (Or.inr a)))
  exact bad (Or.inr (Or.inl a))

#print axioms short
#print axioms near_of_not_far
end Bounds934
