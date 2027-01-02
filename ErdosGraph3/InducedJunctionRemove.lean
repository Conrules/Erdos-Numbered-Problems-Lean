import ErdosGraph3.InducedJunctionVertex

/-!
# Recovering a set on the exterior side

With at least two contacts the common vertex can be included.
With at most one contact a degree sum already guarantees a cycle.
-/

noncomputable section
namespace Bounds614.Junction
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

variable {F : SimpleGraph U} {P Q R : Finset U} {a' b' : U}

open Assembly (Witness link left_deg right_deg full_deg full_edges edge_count extend)
variable {o : U}

lemma off (h : Floor (joinAt G S z o) (Y.disjSum P) 2) (v : o ∉ P) :
    Floor G Y 2 := by
  intro x i
  have b := h _ (inl_mem_disjSum.mpr i)
  rw [joinAt,left_deg,if_neg (fun u => v u.2),add_zero] at b
  exact b

lemma sees (h : Floor (joinAt G S z o) (Y.disjSum P) 2) (v : z ∉ Y) :
    Sees G Y (insert z Y) := by
  intro x i
  have b := h _ (inl_mem_disjSum.mpr i)
  rw [joinAt,left_deg] at b
  rw [neighbors G z v]
  by_cases q : G.Adj z x
  · rw [if_pos q]
    split at b <;> omega
  rw [if_neg q]
  rw [if_neg (fun u => q (mem_near.mp u.1).2)] at b
  omega

lemma supported (h : Floor (joinAt G S z o) (Y.disjSum P) 2) (v : z ∉ Y)
    (d : 2 ≤ deg G Y z) : Floor G (insert z Y) 2 := by
  intro x i
  rcases mem_insert.mp i with rfl|j
  · exact d.trans (mono _ (subset_insert _ _) _)
  exact sees h v x j

lemma sparse_contact (h : Floor (joinAt G S z o) (Y.disjSum P) 2) (v : z ∉ Y)
    (d : deg G Y z < 2) : #Y ≤ #(edges G Y) := by
  have a := sum_le_sum (sees h v)
  simp_rw [neighbors G z v] at a
  rw [sum_const,smul_eq_mul,sum_add_distrib,handshake] at a
  rw [deg,near,card_filter] at d
  omega

#print axioms off
#print axioms sees
#print axioms supported
#print axioms sparse_contact
end Bounds614.Junction
