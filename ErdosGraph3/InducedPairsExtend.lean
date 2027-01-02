import ErdosGraph3.InducedPairsSupport

/-!
# Extending after all exceptional pairs have been protected

Temporarily make the protected set a clique. Any unprotected
vertex of degree two then has only strong neighbours.
-/

noncomputable section
namespace Bounds614.Series
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds667.Growth (branch branch_head branch_sub branch_tail branch_step assemble fan_size)
variable {o : V} {W R : Finset V}
open Bounds614.Balls (region zone reaches zone_sub full_degree advance route
  fill unchanged join_back users use_iff light)

lemma boost (p : Y ⊆ D) (u : 4 ≤ #Y) (s : Separated G D Y) (g : Floor G D 2) :
    Floor (Balls.fill G Y) D 2 ∧ Separated (Balls.fill G Y) D ∅ := by
  have a : ∀ x ∈ Y, 3 ≤ deg (Balls.fill G Y) D x := by
    intro x i
    have w := card_erase_add_one i
    apply le_trans (show 3 ≤ #(Y.erase x) by omega)
    exact contained ((erase_subset _ _).trans p) fun y j =>
      .inr ⟨i,(mem_erase.mp j).2,(mem_erase.mp j).1.symm⟩
  have b : Floor (Balls.fill G Y) D 2 := by
    intro x j
    by_cases i : x ∈ Y
    · exact le_trans (by decide : 2 ≤ 3) (a _ i)
    rw [unchanged i]
    exact g x j
  refine ⟨b,?_⟩
  intro x i _ y j _ e
  by_cases h : x ∈ Y
  · exact Nat.add_le_add (a _ h) (b _ j)
  by_cases t : y ∈ Y
  · exact Nat.add_le_add (b _ i) (a _ t)
  rw [unchanged h,unchanged t]
  exact s _ i h _ j t (Or.resolve_right e fun c => h c.1)

theorem extend (g : Floor G D 2) (p : Y ⊆ D) (u : 4 ≤ #Y) (s : Separated G D Y)
    (f : Sees G Y Y) (n : #D < 2^r) (h : #Y < #D) :
    ∃ T ⊆ D, Y ⊆ T ∧ #Y < #T ∧ #T ≤ #Y+(12*r+1) ∧ Sees G T T := by
  obtain ⟨z,a,b⟩ := not_subset.mp (show ¬D ⊆ Y from fun j => h.not_ge (card_le_card j))
  obtain ⟨k,v⟩ := boost p u s g
  obtain ⟨X,i,j,w,q⟩ := support k v n a
  simp only [card_empty,add_zero] at w
  have m := card_insert_of_notMem b
  have e := card_le_card (insert_subset (mem_union_right Y j) subset_union_left)
  have t := card_union_le Y X
  exact ⟨Y ∪ X,union_subset p i,subset_union_left,by omega,by omega,join_back f q⟩

#print axioms boost
#print axioms extend
end Bounds614.Series
