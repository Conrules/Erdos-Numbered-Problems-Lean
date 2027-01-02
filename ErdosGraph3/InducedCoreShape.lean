import ErdosGraph3.InducedCoreUniversal
import ErdosGraph3.InducedCoreExcess

/-!
# A central set of exactly k+1 vertices

For the entire range k ≥ 3000 and n ≤ 3k, attaining the
clique-with-leaves edge count forces a central set of order k+1
with at most 649 missing pairs. Every outside vertex has at most
one neighbour there.
-/

noncomputable section
namespace Bounds614
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

/-- The central set A contains at least five universal vertices.
Each exterior vertex has at most one neighbour in A. -/
structure Shape (G : SimpleGraph V) (A B : Finset V) (k : ℕ) : Prop where
  disj : Disjoint A B
  avoid : Avoids G (A ∪ B) k
  size : #A = k+1
  thin : ∀ x ∈ B, deg G A x ≤ 1
  many : ∃ T ⊆ A, 5 ≤ #T ∧ Whole G A T

theorem structure_bound (g : Avoids G S k) (h : #S ≤ 3*k) (p : 3000 ≤ k)
    (e : target (#S) k ≤ #(edges G S)) :
    ∃ A B, A ∪ B = S ∧ Shape G A B k ∧ #(edges Gᶜ A) ≤ 649 ∧
      #(edges G S) ≤ target (#S) k + 649 := by
  have t := e
  unfold target at t
  obtain ⟨A,i,a,b,f⟩ := block g h p (by omega)
  have d : Disjoint A (S \ A) := Finset.disjoint_left.mpr fun _ j l => (mem_sdiff.mp l).2 j
  have j := card_le_card i
  have v : A ∪ (S \ A) = S := union_sdiff_of_subset i
  have c := card_sdiff_of_subset i
  have l := f.outside p d (card_pos.mp (by omega)) (by omega)
  rw [v] at l
  have y := capacity G A
  have u := tight p a j (e.trans (by omega))
  have w := Bounds667.split G A
  rw [u] at w y
  obtain ⟨T,m,r,o⟩ := many_whole G A
  refine ⟨A,S \ A,v,⟨d,by rwa [v],u,fun _ => f.at_most (by omega),
    T,m,by omega,o⟩,by omega,?_⟩
  unfold target
  omega

#print axioms structure_bound
end Bounds614
