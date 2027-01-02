import ErdosGraph3.InducedCoreDomination
import ErdosGraph3.InducedCorePeel

/-!
# A core within a constant of the target order

The constants used here work for k at least 3000 and n ≤ 3k.
They are only needed to isolate an almost complete subgraph.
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

lemma gap (p : 3000 ≤ k)
    (e : (k+1).choose 2 + 145*c ≤ c.choose 2 + 145*(3*k)) :
    k+1 ≤ c+324 := by
  by_contra! z
  have a := twice c
  have b := twice (k+1)
  have w := Nat.mul_le_mul_left 2 e
  zify at p a b w z
  have d : (0:ℤ) ≤ k-324-c := by omega
  have l : (0:ℤ) ≤ k-615+c := by omega
  linarith only [a,b,w,p,mul_nonneg d l]

theorem large_core (g : Avoids G S k) (h : #S ≤ 3*k) (p : 3000 ≤ k)
    (e : (k+1).choose 2 ≤ #(edges G S)) :
    ∃ C ⊆ S, Floor G C 145 ∧ #C ≤ k+1 ∧ k+1 ≤ #C+324 := by
  obtain ⟨C,i,d,j⟩ := select_core G S 145
  have b := small_core g h i d
  have := capacity G C
  exact ⟨C,i,d,b,gap p (by omega)⟩

lemma witness_size (p : 3000 ≤ k) (e : c ≤ k+1) (q : k+1 ≤ c+324)
    (f : 3*t ≤ c) (b : a ≤ k+1-c+2*(k/16)) : t+3*a ≤ k+2 := by omega

#print axioms gap
#print axioms large_core
#print axioms witness_size
end Bounds614
