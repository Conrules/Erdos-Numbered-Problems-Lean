import ErdosGraph3.ConfigSamplePower

/-!
# Recovering the classical lower bound in all cases

At an integral exponent use the simultaneous family.
For nonintegral exponents use the stronger logarithmic
gain. The nonpositive range needs only one edge.
-/

noncomputable section
namespace Bounds1157.Sample
open Finset Filter Bounds766
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t v : ℕ} {ε c p : ℝ}

lemma one_edge (r v : ℕ) (q : 2 ≤ s) :
    ∀ᶠ n : ℕ in atTop, (1:ℝ) ≤ (ex n r v s:ℝ) := by
  filter_upwards [eventually_ge_atTop r] with n i
  have y := few n r v (by omega : 0 < s)
  exact_mod_cast (le_trans (le_min (Nat.choose_pos i) (show 1 ≤ s-1 by omega)) y)

theorem brown_erdos_sos (x : r < v) (y : 2 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^(((r:ℝ)*s-v)/(s-1 : ℝ)) ≤ (ex n r v s:ℝ) := by
  have j : 0 < (s:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < s by omega))
  by_cases m : r*s ≤ v
  · refine ⟨1,one_pos,?_⟩
    filter_upwards [one_edge r v y,eventually_ge_atTop 1] with n t i
    rw [one_mul]
    exact (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast i : (1:ℝ) ≤ n)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast m)) j.le)).trans t
  by_cases d : (s-1) ∣ (v-r)
  · obtain ⟨h,w⟩ := d
    have p : r+(s-1)*h = v := by omega
    have t : h ≤ r := by
      by_contra! l
      have g := Nat.mul_lt_mul_of_pos_left l (by omega : 0 < s-1)
      rw [Nat.sub_mul,one_mul,mul_comm s r] at g
      omega
    have k : v = h*s+(r-h) := by
      rw [Nat.sub_mul,one_mul] at p
      have z := Nat.le_mul_of_pos_left h (by omega : 0 < s)
      rw [mul_comm]
      omega
    have e : ((r:ℝ)*s-v)/(s-1 : ℝ) = ↑(r-h : ℕ) := by
      rw [div_eq_iff j.ne',Nat.cast_sub t,k,Nat.cast_add,Nat.cast_mul,Nat.cast_sub t]
      ring
    have u := power h (r-h) y k.le
    rw [Nat.add_sub_of_le t] at u
    rw [e]
    simp only [Real.rpow_natCast]
    exact ⟨_,constant_pos h (r-h) s,u⟩
  · refine ⟨1,one_pos,?_⟩
    filter_upwards [power_tail x y d 1] with n w
    exact w.le

#print axioms one_edge
#print axioms brown_erdos_sos
end Bounds1157.Sample
