import ErdosGraph3.InducedWideExcess

/-!
# Stability and a sharp central size

A variable power bound on the excess forces the center to have
exactly k+1 vertices. We apply the criterion for n ≤ 5k.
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

lemma volume (g : Remote G A B (2*((a+1)*t))) (p : 0 < t)
    (d : Disjoint A B) (i : A.Nonempty) (h : #B+1 ≤ 2*2^a*t) :
    #(edges G (A ∪ B)) ≤ #(edges G A)+#B+(2^a+1) := by
  obtain ⟨z,j⟩ := i
  have x := Finset.disjoint_left.mp d j
  have w := excess_all (g.sparse d x) (by rwa [card_insert_of_notMem x])
  rw [card_insert_of_notMem x] at w
  rw [g.count (by exact Nat.succ_le_iff.mpr (by positivity)) d x]
  omega

lemma exact_size (p : 2*d+4 ≤ k) (a : c ≤ k+1) (j : c ≤ n)
    (e : target n k ≤ c.choose 2+(n-c)+d) : c = k+1 := by
  by_contra h
  have u := clique_loss a
  have b : 1 ≤ k+1-c := by omega
  have v := Nat.mul_le_mul_left (2*d+2) b
  have w := Nat.mul_le_mul_right (k+1-c) p
  rw [mul_one,add_mul] at v
  rw [add_mul] at w
  unfold target at e
  omega

theorem stabilize (g : Avoids G S k) (e : target (#S) k ≤ #(edges G S))
    (u : A ⊆ S) (i : A.Nonempty) (v : #A ≤ k+1) (z : 0 < t)
    (f : Remote G A (S \ A) (2*((a+1)*t)))
    (b : #S+1 ≤ #A + 2*2^a*t) (p : 2*(2^a+1)+4 ≤ k) :
    Shape G A (S \ A) k := by
  have d : Disjoint A (S \ A) := Finset.disjoint_left.mpr fun _ j l => (mem_sdiff.mp l).2 j
  have j := card_le_card u
  have w : A ∪ (S \ A) = S := union_sdiff_of_subset u
  have c := card_sdiff_of_subset u
  have l := volume f z d i (by omega)
  rw [w] at l
  have y := capacity G A
  have m := exact_size p v j (e.trans (by omega))
  have x := Bounds667.split G A
  rw [m] at x y
  obtain ⟨T,h,r,o⟩ := many_whole G A
  exact ⟨d,by rwa [w],m,fun _ => f.at_most (by exact Nat.succ_le_iff.mpr (by positivity)),T,h,by
    unfold target at e
    omega,o⟩

theorem structure_large (g : Avoids G S k) (h : #S ≤ 5*k) (p : 3000 ≤ k)
    (e : target (#S) k ≤ #(edges G S)) :
    ∃ A B, A ∪ B = S ∧ Shape G A B k := by
  have l := e
  unfold target at l
  obtain ⟨A,i,a,b,f⟩ := guarantee g h p (by omega)
  exact ⟨A,S \ A,union_sdiff_of_subset i,stabilize (a:=10) (t:=k/400)
    g e i (card_pos.mp (by omega)) a (by omega) f (by norm_num;omega) (by norm_num;omega)⟩

#print axioms volume
#print axioms exact_size
#print axioms stabilize
#print axioms structure_large
end Bounds614.Wide
