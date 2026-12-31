import ErdosGraph3.RatioColorLower

/-!
# Charging each deletion to the orders it passes

The sum of reciprocal minimum products over a consecutive range
is controlled by the endpoint products.
-/

noncomputable section
namespace Bounds627
open Finset SimpleGraph Real Filter RamseyGaps RamseyGaps.Inverse
open scoped Topology
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

def budget (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / (p (i+1):ℝ)

lemma bill (k t : ℕ) :
    budget k + (t:ℝ) / p (k+t) ≤ budget (k+t) := by
  unfold budget
  rw [sum_range_add]
  have h (j : ℕ) (i : j ∈ range t) :
      1 / (p (k+t):ℝ) ≤ 1 / (p (k+j+1):ℝ) := by
    have l := mem_range.mp i
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (p_pos (by omega)))
      (Nat.cast_le.mpr (p_mono (by omega)))
  have q := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,mul_one_div] at q
  exact add_le_add le_rfl q

lemma budget_small (n : ℕ) : budget n ≤ n := by
  have h (j : ℕ) (_ : j ∈ range n) : 1 / (p (j+1):ℝ) ≤ 1 := by
    have l : 1 ≤ (p (j+1):ℝ) := by exact_mod_cast p_pos (Nat.succ_pos j)
    simpa using one_div_le_one_div_of_le one_pos l
  simpa only [budget,sum_const,card_range,nsmul_eq_mul,mul_one] using sum_le_sum h

lemma after (h : 0 < m) (t : ℕ) :
    budget (m+t) ≤ budget m + (t:ℝ) / p m := by
  unfold budget
  rw [sum_range_add]
  have f (j : ℕ) (_ : j ∈ range t) :
      1 / (p (m+j+1):ℝ) ≤ 1 / (p m:ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr (p_pos h))
      (Nat.cast_le.mpr (p_mono (by omega)))
  have q := sum_le_sum f
  rw [sum_const,card_range,nsmul_eq_mul,mul_one_div] at q
  exact add_le_add le_rfl q

lemma split (n : ℕ) (h : 0 < m) : budget n ≤ m + (n:ℝ)/p m := by
  rcases le_total n m with v|v
  · exact ((budget_small _).trans (Nat.cast_le.mpr v)).trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le v
  refine (after h t).trans (add_le_add (budget_small _) ?_)
  gcongr
  omega
#print axioms bill
#print axioms budget_small
#print axioms after
#print axioms split
end Bounds627
