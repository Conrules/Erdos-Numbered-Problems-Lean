import ErdosGraph3.InducedBoundaryDraw

/-!
# The neighbours of any vertex are independent

A triangle would already constitute a dense set of three edges.
-/

noncomputable section
namespace Bounds614.Boundary
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {α β γ : Tag V} {I J' K' : Finset (Tag V)}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667.Growth (edge_mono)
open Bounds667 (to_pair handshake)

lemma small (h : Free (edges G S)) (i : T ⊆ S) (v : #T = 3) :
    #(edges G T) < 3 := by
  by_contra! b
  have l := card_le_card (graph_nodes G T)
  have u := h (edge_mono G i) ⟨card_pos.mp (by omega),by omega⟩
  have q := capacity G T
  rw [v,show Nat.choose 3 2 = 3 by decide] at q
  omega

theorem independent (h : Free (edges G S)) (i : x ∈ S) :
    #(edges G (near G S x)) = 0 := by
  by_contra! v
  obtain ⟨a,b⟩ := card_pos.mp (Nat.pos_of_ne_zero v)
  obtain ⟨y,c,z,d,j,rfl⟩ := edge_rep b
  obtain ⟨u,f⟩ := mem_near.mp c
  obtain ⟨w,g⟩ := mem_near.mp d
  let T : Finset V := {y,z}
  have q : x ∉ T := by simp [T,f.ne,g.ne]
  have p : #T = 2 := by simp [T,j.ne]
  have l : T ⊆ S := insert_subset u (singleton_subset_iff.mpr w)
  have m := small h (insert_subset i l) (by rw [card_insert_of_notMem q,p])
  have t : #T ≤ deg G (insert x T) x := by
    apply contained (subset_insert _ _)
    intro a e
    simp only [T,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl
    · exact f
    exact g
  have e : 0 < #(edges G T) :=
    card_pos.mpr ⟨_,to_pair (by simp [T] : y ∈ T) (by simp [T] : z ∈ T) j⟩
  have r := Bounds667.remove G (mem_insert_self x T)
  rw [erase_insert q] at r
  omega

#print axioms small
#print axioms independent
end Bounds614.Boundary
