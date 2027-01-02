import ErdosGraph3.InducedWindowStructure

/-!
# Transfer at the expanded size threshold

Contract the identified central set, preserving all exterior edges.
The obstruction can again be applied for any prescribed excess.
-/

noncomputable section
namespace Bounds614.Window
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Cycles
variable {F H' : Finset (Finset V)}

lemma from_shape (a : Shape G A B k) (z : V)
    (e : #B + 1 + r ≤ #(edges (contract G A z) (insert z B))) :
    ∃ F, Pairs F ∧ Tight F r ∧ Long z F k ∧ weight z F ≤ 2*(#B+r) := by
  have q := Pairs.graph (contract G A z) (insert z B)
  have d := graph_nodes (contract G A z) (insert z B)
  have h := (card_le_card d).trans (card_insert_le z B)
  obtain ⟨F,i,t⟩ := select_tight (r:=r) q ⟨card_pos.mp (by omega),by omega⟩
  exact ⟨F,q.sub i,t,(long_contracted a z).sub i,t.cap ((nodes_sub i).trans d)⟩

theorem threshold (g : Avoids G S k) (p : 3000 ≤ k) (h : 2*#S ≤ 7*k)
    (e : target (#S) k + 1 + r ≤ #(edges G S)) :
    ∃ z : V, ∃ F, Pairs F ∧ Tight F r ∧ Long z F k ∧ weight z F ≤ 2*(#S-(k+1)+r) := by
  obtain ⟨A,B,u,a⟩ := structure_large g h p (by omega)
  subst S
  obtain ⟨z,j⟩ := card_pos.mp (show 0 < #A by rw [a.size]; omega)
  have b := (single a).count le_rfl a.disj (Finset.disjoint_left.mp a.disj j)
  have d := capacity G A
  rw [a.size] at d
  rw [target,card_union_of_disjoint a.disj,a.size,Nat.add_sub_cancel_left] at e
  rw [card_union_of_disjoint a.disj,a.size,Nat.add_sub_cancel_left]
  exact ⟨z,from_shape a z (by omega)⟩

#print axioms from_shape
#print axioms threshold
end Bounds614.Window
