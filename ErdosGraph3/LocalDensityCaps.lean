import ErdosGraph3.LocalDensityInsert

/-!
# Three consequences of an edge cap

Restrict the degree, then the common neighbours on edges, then
the common neighbours of any two distinct vertices. The last
two hypotheses differ by just one allowed edge.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open Bounds544.Shearer (deg)
open Bounds159.Weight (Book)

lemma Limit.degree (h : Limit G (p+1) r) (a : r < p) (S : Finset V) (x : V) :
    deg G S x < p := by
  by_contra! g
  obtain ⟨B,i,b⟩ := exists_subset_card_eq g
  have j : ∀ y ∈ B, G.Adj x y := fun _ t => (mem_near.mp (i t)).2
  have u := h (insert x B) (by rw [card_insert_of_notMem (disjoint_tip j),b])
  rw [add_tip G j] at u
  omega

lemma Limit.book (h : Limit G (p+2) r) (a : r ≤ 2*p) (S : Finset V) :
    Book G S p := by
  intro x _ y _ e
  by_contra! g
  obtain ⟨B,i,b⟩ := exists_subset_card_eq g
  have j : ∀ z ∈ B, G.Adj y z := fun _ t => (mem_near.mp (mem_inter.mp (i t)).2).2
  have f : ∀ z ∈ insert y B, G.Adj x z := by
    intro z t
    rcases mem_insert.mp t with rfl|l
    · exact e
    exact (mem_near.mp (mem_inter.mp (i l)).1).2
  have l : #(insert y B) = p+1 := by rw [card_insert_of_notMem (disjoint_tip j),b]
  have u := h (insert x (insert y B)) (by rw [card_insert_of_notMem (disjoint_tip f),l])
  rw [add_tip G f,add_tip G j] at u
  omega

lemma Limit.pair (h : Limit G (p+2) r) (a : r < 2*p) (e : x ≠ y) :
    #(near G S x ∩ near G S y) < p := by
  by_contra! g
  obtain ⟨B,i,b⟩ := exists_subset_card_eq g
  have j : ∀ z ∈ B, G.Adj y z := fun _ t => (mem_near.mp (mem_inter.mp (i t)).2).2
  have f : ∀ z ∈ B, G.Adj x z := fun _ t => (mem_near.mp (mem_inter.mp (i t)).1).2
  have l : #(insert y B) = p+1 := by rw [card_insert_of_notMem (disjoint_tip j),b]
  have u : x ∉ insert y B := by simp [e,disjoint_tip f]
  have w := h (insert x (insert y B)) (by rw [card_insert_of_notMem u,l])
  have v := remove G (mem_insert_self x (insert y B))
  have s : B ⊆ near G (insert x (insert y B)) x :=
    fun z t => mem_near.mpr ⟨mem_insert_of_mem (mem_insert_of_mem t),f z t⟩
  have t := card_le_card s
  rw [erase_insert u,add_tip G j,deg] at v
  omega
#print axioms Limit.degree
#print axioms Limit.book
#print axioms Limit.pair
end Bounds667
