import ErdosGraph3.InducedFansPaths

/-!
# Three edges for each internal pair

The edge between the hubs contributes one additional edge
when they are distinct.
-/

noncomputable section
namespace Bounds614.Fans
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Sum (inl inr)
variable {P Q : Finset U} {i' : U}

lemma at_hub (x y : V) (P Q : Finset U) (S : Finset V) (v : V) :
    deg (paths U x y) ((P.disjSum Q).disjSum S) (inr v) =
      (if v = x then #P else 0) + (if v = y then #Q else 0) + deg (⊤ : SimpleGraph V) S v := by
  have h : near (paths U x y) ((P.disjSum Q).disjSum S) (inr v) =
      ((if v = x then P else ∅).disjSum (if v = y then Q else ∅)).disjSum
        (near (⊤ : SimpleGraph V) S v) := by
    ext ((a|a)|u)
    · split_ifs <;> simp_all [mem_near,paths]
    · split_ifs <;> simp_all [mem_near,paths]
    simp [mem_near,paths]
  rw [deg,h,card_disjSum,card_disjSum]
  split_ifs <;> simp [deg]

theorem count (i : x ∈ S) (j : y ∈ S) (P : Finset U) :
    #(edges (paths U x y) ((P.disjSum P).disjSum S)) = 3*#P + (#S).choose 2 := by
  have h := handshake (paths U x y) ((P.disjSum P).disjSum S)
  rw [sum_disjSum,sum_disjSum] at h
  simp_rw [left,right,at_hub,sum_add_distrib] at h
  rw [handshake,Assembly.full_edges] at h
  simp [i,j] at h
  omega

#print axioms at_hub
#print axioms count
end Bounds614.Fans
