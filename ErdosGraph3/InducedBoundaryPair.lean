import ErdosGraph3.InducedBoundaryCubic

/-!
# The lower weight constraint for each pair of classes

Each pair lies in a square of the compressed graph. The two other classes
contribute at most twice the individual upper bound.
-/

noncomputable section
namespace Bounds614.Boundary
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {α β γ : Tag V} {I J' K' : Finset (Tag V)}

lemma any_two (p : Pairs E) (h : Free E) (u : #(nodes E) ≤ 6) (w : #E = 9)
    (i : e ∈ E) (j : f ∈ E) : ∃ J ⊆ E, e ∈ J ∧ f ∈ J ∧ #J = 4 ∧ Dense J 0 := by
  have r := represented p
  obtain ⟨A,B,t,g⟩ := grid (G:=draw E) (S:=nodes E) (by rwa [r]) u (by rwa [r])
  rw [←t] at r
  rw [←r] at i j ⊢
  exact g.square i j

lemma retain_two (z : V) (b : ∀ α ∈ signatures F, classWeight z F α ≤ m)
    (u : I ⊆ signatures F) (v : #I = 4) (i : α ∈ I) (j : β ∈ I) (q : α ≠ β) :
    ∑ γ ∈ I, classWeight z F γ ≤ classWeight z F α + classWeight z F β + 2*m := by
  have y : β ∈ I.erase α := mem_erase.mpr ⟨q.symm,j⟩
  have h := sum_le_sum fun γ (r : γ ∈ (I.erase α).erase β) =>
    b γ (u (mem_erase.mp (mem_erase.mp r).2).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem y,card_erase_of_mem i,v] at h
  rw [←sum_erase_add _ _ i,←sum_erase_add _ _ y]
  omega

theorem pair_bound (p : Pairs F) (t : Tight F 3) (l : Long z F k)
    (v : #(signatures F) = 9) (b : ∀ α ∈ signatures F, classWeight z F α ≤ m)
    (a : 3*m < 2*k) (i : α ∈ signatures F) (j : β ∈ signatures F) (q : α ≠ β) :
    2*k ≤ classWeight z F α + classWeight z F β + 2*m := by
  have r := injective l b (by omega)
  have y : Pairs (compressed F) := by
    intro e u
    obtain ⟨α,g,rfl⟩ := mem_image.mp u
    exact at_capacity p t (no_even l b (by omega)) v g
  have c : #(compressed F) = 9 := (card_image_of_injOn r).trans v
  have f := free l y r b a
  have h := (card_le_card (compressed_nodes t)).trans (high_size p t)
  obtain ⟨J,w,o,g,s,d⟩ := any_two y f h c
    (mem_image_of_mem (ends F) i) (mem_image_of_mem (ends F) j)
  exact (dense_weight l y r w d).trans (retain_two z b (select_sub _ _)
    ((select_card w r).trans s) (mem_filter.mpr ⟨i,o⟩) (mem_filter.mpr ⟨j,g⟩) q)

#print axioms any_two
#print axioms retain_two
#print axioms pair_bound
end Bounds614.Boundary
