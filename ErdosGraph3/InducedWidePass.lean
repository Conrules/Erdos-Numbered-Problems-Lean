import ErdosGraph3.InducedSquaresNext

/-!
# Three passes for two-neighbour domination

Keep the remaining unpaid vertices in the cost after each pass.
At minimum degree 121 the total repair set needs at most one
fifth of the vertices.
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

lemma unpaid (G : SimpleGraph V) (C T : Finset V) :
    #(lack G C T) ≤ ∑ x ∈ C, (2-deg G T x) := by
  unfold lack
  rw [card_filter]
  refine sum_le_sum fun _ _ => ?_
  split <;> omega

lemma step (f : Floor G C (d+1)) (s : S ⊆ C) (b : ℕ) :
    ∃ T ⊆ C, b*#T + #(lack G C T) ≤ b*#S + 2*#(lack G C S) ∧
      d*#(lack G C T) ≤ b*#C := by
  obtain ⟨T,w,t⟩ := exists_min_image C.powerset (price G C b)
    ⟨S,mem_powerset.mpr s⟩
  have u := mem_powerset.mp w
  refine ⟨T,u,?_,short f u ?_⟩
  · have e := t S (mem_powerset.mpr s)
    have := deficit G C S
    have := unpaid G C T
    unfold price at e
    omega
  intro y h
  obtain ⟨i,j⟩ := mem_sdiff.mp h
  have m := t _ (mem_powerset.mpr (insert_subset i u))
  have := price_gain G C b j
  omega

theorem three_pass (f : Floor G C 121) : ∃ A ⊆ C, 5*#A ≤ #C ∧ Sees G C A := by
  obtain ⟨S,u,b,h⟩ := step (d:=120) f (empty_subset C) 36
  obtain ⟨T,v,a,j⟩ := step (d:=120) f u 11
  obtain ⟨U,c,m,y⟩ := step (d:=120) f v 3
  have w : Sees G (lack G C U) C := fun x i =>
    le_trans (by decide) (f x (mem_filter.mp i).1)
  obtain ⟨D,l,r,g⟩ := reserve w
  refine ⟨U ∪ D,union_subset c l,?_,?_⟩
  · have e := card_union_le U D
    have t := card_le_card (show lack G C ∅ ⊆ C from filter_subset _ _)
    rw [card_empty] at b
    linarith only [e,t,b,h,a,j,m,y,r]
  intro x i
  by_cases t : 2 ≤ deg G U x
  · exact t.trans (mono _ subset_union_left _)
  exact (g x (mem_filter.mpr ⟨i,lt_of_not_ge t⟩)).trans (mono _ subset_union_right _)

#print axioms unpaid
#print axioms step
#print axioms three_pass
end Bounds614.Wide
