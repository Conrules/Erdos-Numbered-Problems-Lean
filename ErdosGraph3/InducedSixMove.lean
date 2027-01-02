import ErdosGraph3.InducedSixMinimum

/-!
# Moving two edges to a fresh vertex

Split a vertex of degree at least four. Two of its edges are
moved to the new vertex, and an extra edge joins the two centers.
-/

noncomputable section
namespace Bounds614.Six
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

lemma inc_union (d : Disjoint F H) (x : V) : inc (F ∪ H) x = inc F x + inc H x := by
  rw [inc,filter_union,card_union_of_disjoint (d.mono (filter_subset _ _) (filter_subset _ _))]
  rfl

lemma inc_spokes (x : V) (T : Finset V) (z : V) :
    inc (spokes x T) z = if z = x then #T else if z ∈ T then 1 else 0 := by
  rw [inc,spokes,filter_image,card_image_of_injective _ (spoke_inj x)]
  by_cases b : z = x
  · subst z
    simp
  simp only [mem_insert,mem_singleton,b,false_or,if_false]
  have v : T.filter (z = ·) = if z ∈ T then {z} else ∅ := by
    ext a
    by_cases i : z ∈ T <;> simp [i] <;> grind
  rw [v]
  split <;> simp

lemma spokes_mono (x : V) (h : S ⊆ T) : spokes x S ⊆ spokes x T := image_mono _ h

lemma split_two (p : Pairs F) (b : 4 ≤ inc F x) :
    ∃ H T, F = H ∪ spokes x T ∧ Disjoint H (spokes x T) ∧
      x ∉ T ∧ #T = 2 ∧ x ∈ nodes H := by
  obtain ⟨L,S,rfl,_,q,v⟩ := star_split p x
  obtain ⟨T,r,c⟩ := exists_subset_card_eq (show 2 ≤ #S by omega)
  have j : spokes x T ⊆ L ∪ spokes x S := (spokes_mono x r).trans subset_union_right
  let H := (L ∪ spokes x S) \ spokes x T
  have d : Disjoint H (spokes x T) :=
    Finset.disjoint_left.mpr fun _ i => (mem_sdiff.mp i).2
  have a : L ∪ spokes x S = H ∪ spokes x T := (sdiff_union_of_subset j).symm
  refine ⟨H,T,a,d,fun i => q (r i),c,Cycles.pos.mp ?_⟩
  rw [a,inc_union d,inc_spokes,if_pos rfl] at b
  omega

lemma moved_degrees (d : Disjoint H (spokes x T)) (q : x ∉ T) (c : #T = 2)
    (p : 4 ≤ inc (H ∪ spokes x T) x) (l : ∀ z ∈ nodes (H ∪ spokes x T),
      3 ≤ inc (H ∪ spokes x T) z) (b : y ∉ nodes H) :
    ∀ z ∈ nodes (H ∪ spokes y (insert x T)), 3 ≤ inc (H ∪ spokes y (insert x T)) z := by
  have f := apart_spokes (insert x T) b
  intro z i
  have a : 0 < inc (H ∪ spokes y (insert x T)) z := Cycles.pos.mpr i
  rw [inc_union f,inc_spokes,card_insert_of_notMem q,c] at a ⊢
  by_cases h : z = y
  · rw [if_pos h]
    omega
  rw [if_neg h] at a ⊢
  by_cases g : z = x
  · subst z
    rw [inc_union d,inc_spokes,if_pos rfl,c] at p
    rw [if_pos (mem_insert_self _ _)]
    omega
  have v := inc_union d z
  rw [inc_spokes,if_neg g] at v
  simp only [mem_insert,g,false_or] at a ⊢
  rw [←v] at a ⊢
  exact l _ (Cycles.pos.mp a)

#print axioms inc_union
#print axioms inc_spokes
#print axioms split_two
#print axioms moved_degrees
end Bounds614.Six
