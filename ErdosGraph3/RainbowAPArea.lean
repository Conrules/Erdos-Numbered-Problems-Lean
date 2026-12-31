import ErdosGraph3.RainbowAPWidth
import Mathlib.Tactic.Zify

/-!
# A quadratic correction to the progression bound

If there are r chosen differences in an interval of
length b where m ≤ b ≤ m+1, at least (2mr+r²−1)/4
cells survive the two interval endpoints.
-/

noncomputable section
namespace Bounds810.AP
open Finset SimpleGraph
open scoped Classical

variable {n m b h u v d e k : ℕ} {x y z w : Fin n} {S T : Finset ℕ}

lemma combined {l r x y : ℕ} (z : h = m/2)
    (a : l^2 ≤ 2*x+l) (b : r^2 ≤ 2*y+r) :
    2*m*(l+r)+(l+r)^2 ≤ 4*(l*(m-h)+x+(r*(h+1)+y))+1 := by
  rcases (show (m = 2*h ∧ m-h = h) ∨ (m = 2*h+1 ∧ m-h = h+1) by omega) with e|e
  · rw [e.2,e.1]
    zify at a b ⊢
    linarith only [a,b,sq_nonneg ((l:ℤ)-r-1)]
  rw [e.2,e.1]
  zify at a b ⊢
  linarith only [a,b,sq_nonneg ((l:ℤ)-r)]

theorem area (a : m ≤ b) (w : b ≤ m+1) (z : h = m/2) (t : S ⊆ range b) :
    2*m*#S + #S^2 ≤ 4*(∑ d ∈ S, #(starts m b h d)) + 1 := by
  let L := S.filter (fun j => j ≤ h)
  let U := S.filter (fun j => ¬ j ≤ h)
  have low : (∑ d ∈ L, #(starts m b h d)) = #L*(m-h) + ∑ d ∈ L, d := by
    have q : ∀ d ∈ L, #(starts m b h d) = m-h+d :=
      fun _ p => left_count a (mem_filter.mp p).2 (by omega)
    rw [sum_congr rfl q,sum_add_distrib,sum_const,smul_eq_mul]
  have e : U ⊆ range b := (filter_subset ..).trans t
  have high : (∑ d ∈ U, #(starts m b h d)) = #U*(h+1) + ∑ d ∈ U, (b-1-d) := by
    have q : ∀ d ∈ U, #(starts m b h d) = h+1+(b-1-d) :=
      fun _ p => right_count w (not_le.mp (mem_filter.mp p).2) (mem_range.mp (e p))
    rw [sum_congr rfl q,sum_add_distrib,sum_const,smul_eq_mul]
  have l : #L+#U = #S := card_filter_add_card_filter_not ..
  have s : (∑ d ∈ L, #(starts m b h d)) + ∑ d ∈ U, #(starts m b h d) =
      ∑ d ∈ S, #(starts m b h d) := sum_filter_add_sum_filter_not ..
  rw [← s,low,high,← l]
  exact combined z (rank_bound L) (reflected_rank e)

#print axioms combined
#print axioms area
end Bounds810.AP
