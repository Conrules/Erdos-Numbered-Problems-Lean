import ErdosGraph3.LocalGirthMean

/-!
# Logarithms of sums and deletion of one summand

Apply a tangent inequality for the logarithm. The second
identity explains the cancellation in the non-returning walk
recurrence, with no regularity assumption on the graph.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

lemma log_tangent {x r : ℝ} (i : 0 < x) (j : 0 < r) :
    log x - log r ≤ x / r - 1 := by
  rw [← log_div i.ne' j.ne']
  exact log_le_sub_one_of_pos (div_pos i j)

lemma log_sum {g : V → ℝ} (i : T.Nonempty) (h : ∀ x ∈ T, 0 < g x) :
    log (#T:ℝ) + (∑ x ∈ T, log (g x)) / #T ≤ log (∑ x ∈ T, g x) := by
  let r := (∑ x ∈ T, g x) / #T
  have a := positive i
  have b := sum_pos h i
  have c : 0 < r := div_pos b a
  have w := sum_le_sum (s := T) fun x l => log_tangent (h x l) c
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← Finset.sum_div,mul_one,show (∑ x ∈ T, g x)/r = (#T:ℝ) by
      rw [div_eq_iff c.ne'];exact (mul_div_cancel₀ _ a.ne').symm,sub_self] at w
  unfold r at w
  rw [log_div b.ne' a.ne'] at w
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ a,mul_comm]
  exact sub_nonpos.mp w

lemma fan_sum {g : V → ℝ} (v : 2 ≤ (#T:ℝ)) :
    ∑ x ∈ T, ((∑ y ∈ T.erase x, g y) / ((#T:ℝ)-1)) = ∑ y ∈ T, g y := by
  have h : 0 < (#T:ℝ)-1 := by linarith
  rw [← Finset.sum_div,div_eq_iff h.ne']
  have w (x) (i : x ∈ T) : (∑ y ∈ T.erase x, g y) = (∑ y ∈ T, g y) - g x :=
    eq_sub_of_add_eq (sum_erase_add _ _ i)
  rw [sum_congr rfl w,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring
#print axioms log_tangent
#print axioms log_sum
#print axioms fan_sum
end Bounds667.Growth
