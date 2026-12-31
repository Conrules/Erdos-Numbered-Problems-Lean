import ErdosGraph3.SkewRampCost

/-!
# Choosing the number of phases

Scale the odd weights by x/(2m). The maximal imbalance stays
below x, and the weighted mean tends to 1/2 − x/3.
-/

noncomputable section
namespace Bounds563.Ramp
open Finset Filter Real Bounds563 Bounds563.Taylor Bounds563.Profile
open scoped Classical

variable {n m r t k j : ℕ} {α β c d p q u v x y z a b : ℝ}

def charge (x : ℝ) := x^2/3 + 1/(1-x^2)*x^4/30

lemma bounds (p : 0 < x) (b : x < 1) (h : 1 ≤ m) :
    proper (ramp (x/(2*m)) m) ∧
    2*cost (ramp (x/(2*m)) m) ≤ m * charge x := by
  have u : 1 ≤ (m:ℝ) := by exact_mod_cast h
  have t : 0 < (m:ℝ) := by linarith
  let z := x/(2*m)
  have f : 2*(m:ℝ)*z = x := mul_div_cancel₀ _ (by positivity)
  have j : 0 < z := by unfold z;positivity
  have v (i : ℕ) (l : i < m) : 0 ≤ (2*(i:ℝ)+1)*z ∧ (2*(i:ℝ)+1)*z ≤ x := by
    have y : (i:ℝ)+1 ≤ m := by exact_mod_cast l
    exact ⟨by positivity,(mul_le_mul_of_nonneg_right (by linarith) j.le).trans_eq f⟩
  obtain ⟨a,s⟩ := profile_cost b v
  refine ⟨a,?_⟩
  have r := square p.le b
  have c := s.trans (add_le_add
    (mul_le_mul_of_nonneg_left (second_upper t.le) (by positivity))
    (mul_le_mul_of_nonneg_left (fourth_upper u) (by positivity)))
  refine (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold charge z
  field_simp
  ring

lemma fit (d : 3*(1-2*α) < 2*x) (p : 0 < x) :
    ∃ m : ℕ, 1 ≤ m ∧ weighted (ramp (x/(2*m)) m) ≤ α*(m:ℝ)^2 := by
  have y := sub_pos.mpr d
  obtain ⟨m,u⟩ := exists_nat_gt (x / (2*(2*x-3*(1-2*α))))
  have e : 0 < (m:ℝ) := lt_trans (by positivity) u
  have h : 1 ≤ m := Nat.cast_pos.mp e
  have s : (m:ℝ) ≤ (m:ℝ)^2 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ (m:ℝ) by exact_mod_cast h)
      (by decide : 1 ≤ 2)
  have g := u.trans_le s
  have j := (div_lt_iff₀ (by positivity)).mp g
  refine ⟨m,h,?_⟩
  rw [load,second]
  have c : x / (2*m:ℝ) * (m*(4*(m:ℝ)^2-1)/3) = x*(4*(m:ℝ)^2-1)/6 := by
    field_simp
    ring
  rw [c]
  linarith only [j]
#print axioms bounds
#print axioms fit
end Bounds563.Ramp
