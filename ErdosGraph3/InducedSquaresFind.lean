import ErdosGraph3.InducedMetricNormalize

/-!
# Finding a square in the reduced graph

The three neighbours of a given vertex send six more edges
to four second neighbours. Two of those edges end at the same vertex.
-/

noncomputable section
namespace Bounds614.Squares
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (star_card handshake to_pair)
open Bounds667.Growth (Floor)

open Bounds614.Metric

lemma cut_nine (h : Cubic G S) (i : x ∈ S) :
    ∑ y ∈ S \ near G S x, deg G (near G S x) y = 9 := by
  let A := near G S x
  have d : Disjoint (S \ A) A :=
    Finset.disjoint_left.mpr fun _ j => (mem_sdiff.mp j).2
  have a : #(edges G A) = 0 := Boundary.independent h.free i
  have v : A ⊆ S := filter_subset _ _
  have e := sum_congr (s₁:=A) rfl fun y j => h.deg3 _ (v j)
  have w : #A = 3 := h.deg3 _ i
  rw [sum_const,smul_eq_mul,w] at e
  have r (y) : deg G S y = deg G (S \ A) y + deg G A y := by
    rw [←apart G d,sdiff_union_of_subset v]
  simp_rw [r,sum_add_distrib,handshake,a,transpose G A (S \ A)] at e
  exact e

lemma second (h : Cubic G S) (i : x ∈ S) :
    ∃ y ∈ S \ near G S x, y ≠ x ∧ 2 ≤ deg G (near G S x) y := by
  let A := near G S x
  let B := S \ A
  have v : A ⊆ S := filter_subset _ _
  have a : #A = 3 := h.deg3 _ i
  have b : #B = 5 := by rw [show B = S \ A from rfl,card_sdiff_of_subset v,h.size,a]
  have j : x ∈ B := mem_sdiff.mpr ⟨i,fun l => (mem_near.mp l).2.ne rfl⟩
  by_contra! w
  have r := sum_le_sum (s:=B.erase x) fun y u =>
    Nat.le_of_lt_succ (w y (mem_erase.mp u).2 (mem_erase.mp u).1)
  rw [sum_const,smul_eq_mul,card_erase_of_mem j,b] at r
  change ∑ y ∈ B.erase x, deg G A y ≤ 4 * 1 at r
  have e : ∑ y ∈ B, deg G A y = 9 := cut_nine h i
  rw [←add_sum_erase _ _ j] at e
  have p := mono G v x
  rw [h.deg3 _ i] at p
  omega

theorem square (h : Cubic G S) :
    ∃ A ⊆ S, #A = 4 ∧ 4 ≤ #(edges G A) := by
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < #S by rw [h.size]; decide)
  obtain ⟨y,r,t,d⟩ := second h i
  obtain ⟨T,u,w,l⟩ := chosen d
  have o : Disjoint T {y,x} := by
    apply Finset.disjoint_left.mpr
    intro z j g
    simp only [mem_insert,mem_singleton] at g
    rcases g with rfl | rfl
    · exact (mem_sdiff.mp r).2 (u j)
    · exact (mem_near.mp (u j)).2.ne rfl
  have v : T ⊆ S := fun _ e => (mem_near.mp (u e)).1
  have a := contained (G:=G) (Subset.refl T) l
  have b := contained (G:=G) (Subset.refl T) fun _ j => (mem_near.mp (u j)).2
  refine ⟨T ∪ {y,x},union_subset v (insert_subset (mem_sdiff.mp r).1
    (singleton_subset_iff.mpr i)),?_,?_⟩
  · rw [card_union_of_disjoint o,w,card_pair t]
  · rw [across G o,sum_pair t]
    omega

#print axioms cut_nine
#print axioms second
#print axioms square
end Bounds614.Squares
