import ErdosGraph3.InducedCyclesCircuit
import ErdosGraph3.InducedCyclesWeight

/-!
# Pulling a circuit back through the contraction

An exterior vertex has two neighbours on the exterior or has
one there and uses its edge to the root. The argument tracks
which root edges belong to the chosen circuit.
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

lemma incident (i : e ∈ edges G S) (j : x ∈ e) :
    ∃ y, G.Adj x y ∧ e = {x,y} := by
  obtain ⟨a,_,b,_,u,rfl⟩ := edge_rep i
  simp only [mem_insert,mem_singleton] at j
  rcases j with rfl|rfl
  · exact ⟨_,u,rfl⟩
  exact ⟨_,u.symm,pair_comm _ _⟩

lemma at_exterior (h : F ⊆ edges (contract G A z) S) (u : x ∈ (nodes F).erase z)
    (i : e ∈ F) (j : x ∈ e) : e = {x,z} ∨ e ∈ edges G ((nodes F).erase z) := by
  obtain ⟨y,t,rfl⟩ := incident (h i) j
  by_cases v : y = z
  · exact .inl (by rw [v])
  have b := in_nodes i (show y ∈ ({x,y} : Finset V) by simp)
  exact .inr (Bounds667.to_pair u (mem_erase.mpr ⟨v,b⟩) ((same G A (mem_erase.mp u).1 v).mp t))

lemma exterior_degree (h : F ⊆ edges (contract G A z) S)
    (u : x ∈ (nodes F).erase z) (w : inc F x = 2) :
    2 ≤ deg G ((nodes F).erase z) x ∨
      (1 ≤ deg G ((nodes F).erase z) x ∧ {x,z} ∈ F) := by
  let J := (edges G ((nodes F).erase z)).filter (x ∈ ·)
  have t : #J = deg G ((nodes F).erase z) x := Bounds667.star_card G u
  let T := F.filter (x ∈ ·)
  have b (e) (i : e ∈ T) : e = {x,z} ∨ e ∈ J := by
    obtain ⟨j,k⟩ := mem_filter.mp i
    exact (at_exterior h u j k).imp_right fun l => mem_filter.mpr ⟨l,k⟩
  change #T = 2 at w
  by_cases v : ({x,z} : Finset V) ∈ F
  · have q := card_le_card (show T ⊆ insert {x,z} J from fun _ i => mem_insert.mpr (b _ i))
    have := card_insert_le ({x,z} : Finset V) J
    exact .inr ⟨by omega,v⟩
  have r : T ⊆ J := fun _ i => (b _ i).resolve_left (fun l => v (l ▸ (mem_filter.mp i).1))
  have := card_le_card r
  exact .inl (by omega)

#print axioms incident
#print axioms exterior_degree
end Bounds614.Cycles
