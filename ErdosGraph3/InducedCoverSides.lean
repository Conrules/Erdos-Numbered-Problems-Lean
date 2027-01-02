import ErdosGraph3.InducedCoverRest

/-!
# Contacts of the two degree-three vertices

When those vertices are adjacent, their two neighbourhoods in
the remaining four vertices partition that set into two pairs.
-/

noncomputable section
namespace Bounds614.Packing
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (star_card handshake to_pair)
open Bounds667.Growth (Floor)

open Bounds614.Metric

variable {U W R' : Finset V} {u v : V}

open Six

open Squares (Face Link List4)

lemma Rest.disj (r : Rest G B T u v) : Disjoint ({u,v} : Finset V) T := by
  simp [r.left,r.right]

lemma Rest.sub (r : Rest G B T u v) : T ⊆ B := by rw [r.shape]; exact subset_union_right

lemma Rest.left_mem (r : Rest G B T u v) : u ∈ B := by rw [r.shape];simp

lemma Rest.right_mem (r : Rest G B T u v) : v ∈ B := by rw [r.shape];simp

lemma Rest.eqn (r : Rest G B T u v) (x : V) :
    deg G B x = deg G T x + (if G.Adj u x then 1 else 0) +
      (if G.Adj v x then 1 else 0) := by
  rw [r.shape,apart G r.disj]
  have h : deg G {u,v} x = (if G.Adj x u then 1 else 0) + (if G.Adj x v then 1 else 0) := by
    rw [deg,near,card_filter,sum_pair r.ne]
  rw [h]
  simp only [G.adj_comm x u,G.adj_comm x v]
  omega

lemma Rest.contacts (r : Rest G B T u v) :
    #(near G T u) = (if G.Adj u v then 2 else 3) ∧
    #(near G T v) = (if G.Adj u v then 2 else 3) := by
  have a := r.eqn u
  have b := r.eqn v
  rw [r.at_left] at a
  rw [r.at_right] at b
  change deg G T u = _ ∧ deg G T v = _
  by_cases y : G.Adj u v
  · simp [y,y.symm] at a b ⊢; omega
  have z : ¬G.Adj v u := fun h => y h.symm
  simp [y,z] at a b ⊢
  omega

lemma split_contact (g : Ten G S) (b : B ⊆ S) (r : Rest G B T u v)
    (e : G.Adj u v) :
    Disjoint (near G T u) (near G T v) ∧ near G T u ∪ near G T v = T := by
  have d : Disjoint (near G T u) (near G T v) := by
    apply Finset.disjoint_left.mpr
    intro x i j
    obtain ⟨h,p⟩ := mem_near.mp i
    exact g.non_triangle (b r.left_mem) (b r.right_mem) (b (r.sub h)) e p (mem_near.mp j).2
  refine ⟨d,eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _)) ?_⟩
  rw [card_union_of_disjoint d,r.contacts.1,r.contacts.2,if_pos e,r.size]

lemma empty_inside (g : Ten G S) (j : T ⊆ S) (i : x ∈ S) (v : y ∈ near G T x) :
    deg G (near G T x) y = 0 := by
  have b : near G (near G T x) y = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro z t
    obtain ⟨l,e⟩ := mem_near.mp t
    exact g.non_triangle i (j (mem_near.mp v).1) (j (mem_near.mp l).1)
      (mem_near.mp v).2 (mem_near.mp l).2 e
  rw [deg,b,card_empty]

#print axioms Bounds614.Packing.Rest.eqn
#print axioms Bounds614.Packing.Rest.contacts
#print axioms split_contact
#print axioms empty_inside
end Bounds614.Packing
