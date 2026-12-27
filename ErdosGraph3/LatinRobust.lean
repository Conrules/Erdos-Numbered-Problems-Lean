import ErdosGraph3.LatinPartition

/-!
# A block approximation obstruction for Erdős 811, K(2,4)

Let c be completely balanced on 8d+1 vertices. Choose two families
of eight internally disjoint sets, each set of size d. The two
families may coincide. Compare the 64 blocks with an arbitrary
8 by 8 table of colours, counting self-pairs as errors.

If E+d < 2d^2, the number of rainbow copies with ordered poles and
unordered middle set is at least 4d^6 - 2d^4 E. Consequently, in
any colouring without a rainbow copy, every such approximation
costs at least 2d^2-d. There is no assumption that the prescribed
table is Latin or symmetric.
-/

namespace Bounds811.Latin
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {c : V → V → I} {d : ℕ} {U W : I → Finset V}
  {i j : I} {f : J → I} {L : I → I → I}

theorem Rectangle.flip (a : Rectangle L i j f) : Rectangle L j i f := by
  rintro ⟨x,b⟩ ⟨y,q⟩ e
  have h : (x,!b) = (y,!q) := a (by cases b <;> cases q <;> exact e)
  simpa using h

theorem both_le (c : V → V → I) (A B : Finset V) (dis : Disjoint A B) :
    located c A B + located c B A ≤ totalCopies c := by
  have off : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    rw [disjoint_left]
    exact fun _ h g => disjoint_left.mp dis (mem_product.mp h).1 (mem_product.mp g).1
  unfold located totalCopies
  rw [← sum_union off]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

theorem density (h : Square L) (u : Groups U d) (w : Groups W d) (c : V → V → I) :
    4*d^6 ≤ totalCopies c + 2*d^4 * cost c L U W := by
  obtain ⟨i,j,ne,f,g,a,b,sep⟩ := twin h
  have r := block_bound h a b sep u.size w.size c
  have s := block_bound h a.flip b.flip sep u.size w.size c
  have t := both_le c (U i) (U j) (u.separate (mem_univ _) (mem_univ _) ne)
  have m := Nat.mul_le_mul_left (2*d^4) (two_le c L U W ne)
  linarith only [r,s,t,m]

theorem correction (h : Balanced c d) (u : Groups U d) (w : Groups W d)
    (low : cost c L U W + d < 2*d^2) :
    ∃ K, Square K ∧ cost c K U W ≤ cost c L U W := by
  obtain ⟨K,best⟩ := choose_top (mass c U W)
  have small := best.minimal (d^2) L
  rw [price_eq c L u w] at small
  refine ⟨K,square_of_low (complete_margins h u w) best (by omega),?_⟩
  rwa [price_eq c K u w] at small

theorem robust (h : Balanced c d) (u : Groups U d) (w : Groups W d)
    (low : cost c L U W + d < 2*d^2) :
    4*d^6 ≤ totalCopies c + 2*d^4 * cost c L U W := by
  obtain ⟨K,q,cmp⟩ := correction h u w low
  exact (density q u w c).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cmp) _)

theorem robust_rainbow (h : Balanced c d) (u : Groups U d) (w : Groups W d)
    (low : cost c L U W + d < 2*d^2) : ∃ x y, RainbowAt c x y := by
  obtain ⟨K,q,cmp⟩ := correction h u w low
  exact near_square_rainbow q u.size w.size (by rw [sq,← mul_assoc] at low; omega)

theorem necessary (h : Balanced c d) (u : Groups U d) (w : Groups W d)
    (no : ∀ x y, ¬ RainbowAt c x y) (L : I → I → I) :
    2*d^2 ≤ cost c L U W + d := by
  by_contra! low
  obtain ⟨x,y,a⟩ := robust_rainbow h u w low
  exact no x y a

#print axioms robust
#print axioms robust_rainbow
#print axioms necessary
end Bounds811.Latin
