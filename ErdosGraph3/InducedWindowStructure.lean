import ErdosGraph3.InducedWindowProtection

/-!
# A large central set for the next transition

The larger guaranteed radius suffices for the earlier volume bound.
The shape conclusion now holds throughout 2n ≤ 7k.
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

lemma volume (t : Remote G A B (2*r)) (p : 0 < r) (d : Disjoint A B)
    (i : A.Nonempty) (h : #B+37 ≤ 36*r) :
    #(edges G (A ∪ B)) ≤ #(edges G A)+#B+649 := by
  obtain ⟨z,j⟩ := i
  have x := Finset.disjoint_left.mp d j
  have w := excess_bound (t.sparse d x) (by rw [card_insert_of_notMem x]; omega)
  rw [card_insert_of_notMem x] at w
  rw [t.count (by omega) d x]
  omega

theorem structure_large (g : Avoids G S k) (h : 2*#S ≤ 7*k) (p : 3000 ≤ k)
    (e : target (#S) k ≤ #(edges G S)) :
    ∃ A B, A ∪ B = S ∧ Shape G A B k := by
  have t := e
  unfold target at t
  obtain ⟨A,i,a,b,f⟩ := guarantee g h p (by omega)
  have d : Disjoint A (S \ A) := Finset.disjoint_left.mpr fun _ j l => (mem_sdiff.mp l).2 j
  have j := card_le_card i
  have v : A ∪ (S \ A) = S := union_sdiff_of_subset i
  have c := card_sdiff_of_subset i
  have l := volume f (by omega) d (card_pos.mp (by omega)) (by omega)
  rw [v] at l
  have y := capacity G A
  have u := tight p a j (e.trans (by omega))
  have w := Bounds667.split G A
  rw [u] at w y
  obtain ⟨T,m,r,o⟩ := many_whole G A
  exact ⟨A,S \ A,v,d,by rwa [v],u,fun _ => f.at_most (by omega),T,m,by omega,o⟩

#print axioms volume
#print axioms structure_large
end Bounds614.Window
