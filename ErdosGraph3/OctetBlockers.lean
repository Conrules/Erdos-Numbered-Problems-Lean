import ErdosGraph3.OctetFifteen
import Mathlib.Algebra.Order.Chebyshev

/-!
# A fourth-power bound for hitting all rainbow rectangles

Given two arbitrary rows over eight symbols, one can hit every
rainbow 2 by 4 rectangle with H columns, where H⁴ is at most
15³ times the number of such rectangles. No balance assumption
is needed. Choose the colour pairs greedily, use the Tutte
bound on the number of rejected labels and apply the power
mean inequality to their sizes.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {V : Type*} {a b : V → I} {U Z : Finset V} {A : Finset Label}

theorem fourth {α : Type*} (F : α → ℕ) (S : Finset α) :
    (∑ i ∈ S, F i)^4 ≤ #S^3 * ∑ i ∈ S, (F i)^4 := by
  simpa using pow_sum_le_card_mul_sum_pow (f := F) (s := S)
    (fun i _ => Nat.zero_le (F i)) 3

theorem UsesAll.sub_pairs (h : UsesAll a b Z) :
    pattern a b Z ⊆ pairs := by
  intro p hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  rcases lt_or_gt_of_ne (h.distinct hz) with lt|gt
  · simp [label,keyOf,min_eq_left lt.le,max_eq_right lt.le,in_pairs,lt]
  simp [label,keyOf,min_eq_right gt.le,max_eq_left gt.le,in_pairs,gt]

theorem rejected_hit (h : Free (bad a b U) A) :
    ¬ Rainbow a b (U \ inside a b U (pairs \ A)) := by
  rintro ⟨Z,hz,sz,bij⟩
  apply free_inside h
  refine ⟨Z,?_,sz,bij⟩
  intro z he
  obtain ⟨hu,hn⟩ := mem_sdiff.mp (hz he)
  refine mem_filter.mpr ⟨hu,?_⟩
  by_contra out
  have hp := bij.sub_pairs (mem_image_of_mem (label a b) he)
  exact hn (mem_filter.mpr ⟨hu,mem_sdiff.mpr ⟨hp,out⟩⟩)

theorem blockers (a b : V → I) (U : Finset V) :
    ∃ B ⊆ U, (¬ Rainbow a b (U \ B)) ∧ #B^4 ≤ 15^3 * #(copies a b U) := by
  have hem : ¬bad a b U ∅ := by
    rintro ⟨Z,hz,h⟩
    obtain ⟨_,sz,_⟩ := mem_copies.mp hz
    obtain ⟨z,he⟩ := card_pos.mp (show 0 < #Z by omega)
    have hh : label a b z ∈ pattern a b Z := mem_image_of_mem _ he
    rw [h] at hh
    exact notMem_empty _ hh
  obtain ⟨A,_,hf,hw⟩ := select (wt a b U) (bad a b U) pairs hem
  let R := pairs \ A
  obtain ⟨h,ho⟩ := odd_barrier (G := shadow a b (inside a b U A))
    (show Even (Fintype.card I) from ⟨4,rfl⟩)
    (fun ⟨_,hp⟩ => free_inside hf (from_perfect hp))
  have small : #R ≤ 15 := rejected_count h ho sdiff_subset
    (fun e he => rejected_cross h ho (hw e he))
  have hb : ∑ e ∈ R, (wt a b U e)^4 ≤ #(copies a b U) :=
    buckets sdiff_disjoint hw
  have eq : #(inside a b U R) = ∑ e ∈ R, wt a b U e := by
    unfold wt fiber
    rw [sum_card_fiberwise_eq_card_filter]
    rfl
  refine ⟨inside a b U R,filter_subset _ _,rejected_hit hf,?_⟩
  rw [eq]
  exact (fourth _ _).trans (Nat.mul_le_mul (Nat.pow_le_pow_left small _) hb)

#print axioms fourth
#print axioms rejected_hit
#print axioms blockers
end Bounds811.Octet
