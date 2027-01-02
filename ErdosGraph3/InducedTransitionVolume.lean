import ErdosGraph3.InducedTransitionExpand
import ErdosGraph3.InducedTransitionRate

/-!
# Counting after contracting a supported set

Contraction converts the prohibition on small supported extensions
into a forest condition. Apply the irregular Moore estimate
and then include the cost of setting aside the reservoir.
-/

noncomputable section
namespace Bounds614.Scale
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds614.Balls (minimum omitted)
variable {R W : Finset V}

lemma volume (i : Y ⊆ S) (v : Y.Nonempty)
    (g : Remote G Y (S \ Y) (2*((r+1)*t))) (n : #S < 2^r) (p : 0 < t) :
    2*t*#(edges G S) ≤ 2*t*#(edges G Y)+(2*t+1)*(#S-#Y+1) := by
  have d : Disjoint Y (S \ Y) := disjoint_left.mpr fun _ h j => (mem_sdiff.mp j).2 h
  obtain ⟨z,h⟩ := v
  have b := disjoint_left.mp d h
  have w : #(insert z (S \ Y)) = #S-#Y+1 := by
    rw [card_insert_of_notMem b,card_sdiff_of_subset i]
  have j := card_pos.mpr (show Y.Nonempty from ⟨z,h⟩)
  have u := card_le_card i
  have e := rate (g.sparse d b) (by omega) p
  rw [w] at e
  have a := g.count (by exact Nat.succ_le_iff.mpr (by positivity)) d b
  rw [union_sdiff_of_subset i] at a
  rw [a,mul_add]
  exact Nat.add_le_add_left e _

lemma coarse (g : Avoids G S k) (n : #S < 2^r)
    (i : A ⊆ S) (a : #A ≤ k+1) (j : A.Nonempty)
    (f : Floor G A (2*t*(2*((r+1)*t))+2)) (v : 0 < t) :
    ∃ Y ⊆ S, #Y ≤ k+1 ∧
      2*t*#(edges G S) ≤ 2*t*#(edges G Y)+(2*t+1)*#S+2*#(edges G S) := by
  obtain ⟨X,b,c,h,q,w⟩ := candidates f j i v
  obtain ⟨Y,z,u,d,y⟩ := expand g i a b h q
  rw [c] at y
  have e := card_le_card (sdiff_subset : S \ X ⊆ S)
  have m := volume z u y (e.trans_lt n) v
  have l := card_pos.mpr u
  have t' := card_le_card z
  have e' := Nat.mul_le_mul_left (2*t+1) (show #(S \ X)-#Y+1 ≤ #S by omega)
  refine ⟨Y,z.trans sdiff_subset,by omega,?_⟩
  simp only [mul_assoc 2 t] at m ⊢
  omega

#print axioms volume
#print axioms coarse
end Bounds614.Scale
