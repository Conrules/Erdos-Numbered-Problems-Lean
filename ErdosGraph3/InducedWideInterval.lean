import ErdosGraph3.InducedWideStability

/-!
# Closing the entire interval before the fifth transition

Together with the nine-path construction this proves the fourth
formula right up to the new necessary threshold for five extra edges.
The obstruction to six extra edges extends further.
-/

noncomputable section
namespace Bounds614.Wide
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Window

open Cycles
open Squares (toll)

theorem threshold_of_shape (a : Shape G A B k)
    (e : target (#(A ∪ B)) k + 1 + r ≤ #(edges G (A ∪ B))) :
    ∃ z : V, ∃ F, Pairs F ∧ Tight F r ∧ Long z F k ∧ weight z F ≤ 2*(#(A ∪ B)-(k+1)+r) := by
  obtain ⟨z,j⟩ := card_pos.mp (show 0 < #A by rw [a.size]; omega)
  have b := (single a).count le_rfl a.disj (Finset.disjoint_left.mp a.disj j)
  have d := capacity G A
  rw [a.size] at d
  rw [target,card_union_of_disjoint a.disj,a.size,Nat.add_sub_cancel_left] at e
  rw [card_union_of_disjoint a.disj,a.size,Nat.add_sub_cancel_left]
  exact ⟨z,from_shape a z (by omega)⟩

theorem threshold (g : Avoids G S k) (p : 3000 ≤ k) (h : #S ≤ 5*k)
    (e : target (#S) k + 1 + r ≤ #(edges G S)) :
    ∃ z : V, ∃ F, Pairs F ∧ Tight F r ∧ Long z F k ∧ weight z F ≤ 2*(#S-(k+1)+r) := by
  obtain ⟨A,B,u,a⟩ := structure_large g h p (by omega)
  subst S
  exact threshold_of_shape a e

theorem fifth_barrier (g : Avoids G S k) (p : 3000 ≤ k) (h : #S+3 < k+toll k) :
    #(edges G S) ≤ target (#S) k + 4 := by
  by_contra! a
  have v : #S ≤ 5*k := by unfold toll at h; omega
  obtain ⟨z,F,d,t,l,b⟩ := threshold (r:=4) g p v (by omega)
  have := (Squares.transition_arithmetic (by omega : 10 ≤ k)).mp (Squares.fifth d t l (by omega) b)
  omega

theorem sixth_barrier (g : Avoids G S k) (p : 3000 ≤ k) (h : 7*#S+28 < 27*k) :
    #(edges G S) ≤ target (#S) k + 5 := by
  by_contra! a
  obtain ⟨z,F,d,t,l,b⟩ := threshold (r:=5) g p (by omega) (by omega)
  have := Squares.sixth_tight d t l (by omega)
  omega

theorem extended (p : 3000 ≤ k) (h : n+3 < k+toll k) :
    IsLeast (Orders n k) (Boundary.answer n k) := by
  by_cases v : 11*n+33 < 38*k
  · exact Boundary.through_fourth p v
  have y := Nine.jump.mpr (show 13*k ≤ 4*n+8 ∧ 4*n+8 ≠ 13*k+1 by omega)
  rw [Boundary.answer,if_pos y]
  apply Assembly.minimal (Nine.nine_witness (by omega) y)
  intro G a
  simpa using fifth_barrier a p (by simpa)

#print axioms threshold_of_shape
#print axioms threshold
#print axioms fifth_barrier
#print axioms sixth_barrier
#print axioms extended
end Bounds614.Wide
