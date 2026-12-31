import ErdosGraph3.ConfigSampleLower

/-!
# The transition out of the exact linear range

At v = (r−1)s and s ≥ 3 the lower bound has order at
least n^(1+1/(s−1)) (log n)^(1/(s−1)). For all r,s ≥ 2
and v ≤ (r−1)s, the ratio to n tends to infinity.
-/

noncomputable section
namespace Bounds1157.Sample
open Finset Filter Bounds766
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t v : ℕ} {ε c p : ℝ}

lemma nondivision (hr : 2 ≤ r) (hs : 3 ≤ s) :
    r < (r-1)*s ∧ ¬ (s-1) ∣ ((r-1)*s-r) := by
  have i := Nat.mul_le_mul_left (r-1) hs
  have j : r < (r-1)*s := by omega
  refine ⟨j,?_⟩
  intro d
  have y : s-1 ∣ ((r-1)*s-r) + 1 := by
    refine ⟨r-1,?_⟩
    rw [Nat.sub_mul s 1 (r-1),one_mul,mul_comm s]
    omega
  have z : s-1 ∣ 1 := (Nat.dvd_add_right d).mp y
  have := Nat.le_of_dvd (by decide : 0 < 1) z
  omega

theorem boundary (hr : 2 ≤ r) (hs : 3 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(1+1/(s-1 : ℝ))*(Real.log n)^((s-1 : ℝ)⁻¹) ≤
        (ex n r ((r-1)*s) s:ℝ) := by
  obtain ⟨y,d⟩ := nondivision hr hs
  have t := nonintegral y (by omega : 2 ≤ s) d
  have p : 0 < (s:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < s by omega))
  have j : ((r:ℝ)*s-↑((r-1)*s : ℕ))/(s-1 : ℝ) = 1+1/(s-1 : ℝ) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    field_simp
    ring
  rwa [j] at t

theorem superlinear (hr : 2 ≤ r) (hs : 2 ≤ s) (p : v ≤ (r-1)*s) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M*n < (ex n r v s:ℝ) := by
  by_cases b : s = 2
  · subst s
    have u := constant_pos (r-2) 2 2
    have a := power (r-2) 2 (le_refl 2) (by omega : v ≤ (r-2)*2+2)
    rw [Nat.sub_add_cancel hr] at a
    obtain ⟨N,j⟩ := exists_nat_gt (M / constant (r-2) 2 2)
    filter_upwards [a,eventually_ge_atTop N,eventually_gt_atTop 0] with n t i z
    have w := (div_lt_iff₀ u).mp (j.trans_le (Nat.cast_le.mpr i))
    linarith only [t,mul_lt_mul_of_pos_right w (show 0 < (n:ℝ) by positivity)]
  obtain ⟨y,d⟩ := nondivision hr (show 3 ≤ s by omega)
  have t : (1:ℝ) ≤ ((r:ℝ)*s-↑((r-1)*s : ℕ))/(s-1 : ℝ) := by
    have z : 0 < (s:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < s by omega))
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,le_div_iff₀ z]
    linarith
  filter_upwards [power_tail y hs d (max 0 M),eventually_ge_atTop ((r-1)*s),
    eventually_ge_atTop 1] with n q w i
  have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast i : (1:ℝ) ≤ n) t
  rw [Real.rpow_one] at h
  exact lt_of_le_of_lt (mul_le_mul (le_max_right _ _) h (by positivity) (le_max_left _ _))
    (q.trans_le (Nat.cast_le.mpr (ex_mono p w (by omega))))

#print axioms boundary
#print axioms superlinear
end Bounds1157.Sample
