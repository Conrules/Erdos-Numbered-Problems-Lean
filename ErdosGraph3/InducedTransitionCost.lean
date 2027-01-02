import ErdosGraph3.InducedTransitionBlock

/-!
# Charging ambient edges lost on setting aside vertices

Bound the loss by the total degree of the reserved vertices.
Two neighbours per vertex are maintained in the rest of the core.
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

lemma cost (G : SimpleGraph V) (i : X ⊆ S) :
    #(edges G S) ≤ #(edges G (S \ X)) + ∑ x ∈ X, deg G S x := by
  have d : Disjoint (S \ X) X := disjoint_left.mpr fun _ h j => (mem_sdiff.mp h).2 j
  have w := across G d
  have b : S \ X ∪ X = S := sdiff_union_of_subset i
  have q : (∑ x ∈ X, deg G S x) =
      (∑ x ∈ X, deg G (S \ X) x) + 2*#(edges G X) := by
    have h := sum_congr (s₁:=X) (s₂:=X) rfl (fun x _ => apart G d x)
    rw [b,sum_add_distrib,handshake] at h
    exact h
  rw [b] at w
  omega

lemma retain (f : Floor G A (2*t*l+2)) (a : X ⊆ A) (b : #X = l)
    (i : 0 < t) : Sees G A (A \ X) := by
  intro x j
  have d : Disjoint (A \ X) X := disjoint_left.mpr fun _ h q => (mem_sdiff.mp h).2 q
  have w := apart G d x
  rw [sdiff_union_of_subset a] at w
  have e := f x j
  have c : deg G X x ≤ #X := card_le_card (filter_subset _ _)
  have := Nat.mul_le_mul_right l (show 1 ≤ 2*t by omega)
  omega

lemma candidates (f : Floor G A (2*t*l+2)) (j : A.Nonempty)
    (i : A ⊆ S) (v : 0 < t) :
    ∃ X ⊆ A, #X = l ∧ Sees G A (A \ X) ∧ (A \ X).Nonempty ∧
      t * #(edges G S) ≤ t * #(edges G (S \ X)) + #(edges G S) := by
  obtain ⟨X,b,c,d⟩ := light f j i v
  have h := retain f b c v
  have z := Nat.mul_le_mul_left t (cost G (b.trans i))
  rw [mul_add] at z
  obtain ⟨y,u⟩ := j
  have w := h y u
  have m : deg G (A \ X) y ≤ #(A \ X) := card_le_card (filter_subset _ _)
  exact ⟨X,b,c,h,card_pos.mp (by omega),by omega⟩

#print axioms cost
#print axioms retain
#print axioms candidates
end Bounds614.Scale
