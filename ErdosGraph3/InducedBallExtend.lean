import ErdosGraph3.InducedBallSupport

/-!
# Extending an existing two-core

Add missing edges on the old set temporarily. If every vertex
outside has at least three neighbours, a small extension exists.
Undoing the operation cannot spoil the new vertices.
-/

noncomputable section
namespace Bounds614.Balls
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

def fill (G : SimpleGraph V) (Y : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ∈ Y ∧ y ∈ Y ∧ x ≠ y)
  symm := ⟨by
    rintro x y (h | ⟨a,b,e⟩)
    · exact .inl h.symm
    exact .inr ⟨b,a,e.symm⟩⟩
  loopless := ⟨by simp⟩

lemma unchanged (h : x ∉ Y) (G : SimpleGraph V) (B : Finset V) :
    deg (fill G Y) B x = deg G B x := by simp [deg,near,fill,h]

lemma boost (p : Y ⊆ D) (u : 4 ≤ #Y) (s : StrongOff G D Y) :
    Floor (fill G Y) D 3 := by
  intro x i
  by_cases h : x ∈ Y
  · have w := card_erase_add_one h
    apply le_trans (show 3 ≤ #(Y.erase x) by omega)
    exact contained ((erase_subset _ _).trans p) fun y j =>
      .inr ⟨h,(mem_erase.mp j).2,(mem_erase.mp j).1.symm⟩
  rw [unchanged h]
  exact s x i h

lemma join_back (f : Sees G Y Y) (q : Sees (fill G Y) X X) :
    Sees G (Y ∪ X) (Y ∪ X) := by
  intro x i
  by_cases h : x ∈ Y
  · exact (f _ h).trans (mono G subset_union_left x)
  have d := q _ ((mem_union.mp i).resolve_left h)
  rw [unchanged h] at d
  exact d.trans (mono G subset_union_right x)

theorem extend (p : Y ⊆ D) (u : 4 ≤ #Y) (s : StrongOff G D Y) (f : Sees G Y Y)
    (n : #D < 2^r) (h : #Y < #D) :
    ∃ T ⊆ D, Y ⊆ T ∧ #Y < #T ∧ #T ≤ #Y+(6*r+1) ∧ Sees G T T := by
  obtain ⟨z,a,b⟩ := not_subset.mp (show ¬D ⊆ Y from fun j => h.not_ge (card_le_card j))
  have g := boost p u s
  obtain ⟨X,i,j,w,q⟩ := support (G:=fill G Y) (W:=∅)
    (fun x l => le_trans (by decide : 2 ≤ 3) (g x l)) (fun x l _ => g x l) n a
  simp only [card_empty,add_zero] at w
  have m := card_insert_of_notMem b
  have e := card_le_card (insert_subset (mem_union_right Y j) subset_union_left)
  have t := card_union_le Y X
  exact ⟨Y ∪ X,union_subset p i,subset_union_left,by omega,by omega,join_back f q⟩

#print axioms boost
#print axioms extend
end Bounds614.Balls
