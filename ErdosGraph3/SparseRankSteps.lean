import ErdosGraph3.SparseRankJump

/-!
# Erdős 766. Two infinite families of strict adjacent steps

For every k≥5, passing the complete two-row count forces a
multiplicative jump. For every even k=2+2t with t≥2, the same
is true just above the 3t edges of a theta graph. Both
conclusions apply to the minimum over fixed patterns, and
also to the variable-pattern threshold.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

open SimpleGraph Filter Bounds766.Growth
open scoped ENat

variable {a b r k l n m s t u v C : ℕ}

theorem erdos_766_pair_step (hk : 5 ≤ k) :
    Count.Jump k (2*(k-2)) (2*(k-2)+1) := by
  let b := k-2
  have s : k = 2+b := by unfold b; omega
  have t : 3 ≤ b := by unfold b; omega
  change Count.Jump k (2*b) (2*b+1)
  rw [s]
  apply jump (u := 3) (v := 2) (C := b-1) (by omega) (by omega) (by decide)
  · have : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
    push_cast
    field_simp
    linarith
  · rw [Nat.choose_two_right,show 2+b-1 = 1+b by omega]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    nlinarith
  filter_upwards [eventually_ge_atTop 1] with n hn
  have sz : 1+1+(b-1+1) = 2+b := by omega
  have u := upper_fixed hn sz (by omega : 2*b ≤ (1+1)*(b-1+1))
  rwa [one_pow,max_eq_right (by omega : 1 ≤ b-1)] at u

theorem erdos_766_theta_step (ht : 2 ≤ t) :
    Count.Jump (2+2*t) (3*t) (3*t+1) := by
  apply jump (u := 4) (v := 3) (C := max ((Theta.loss t 0)^3) ((t-1)*t))
    (by omega) (by omega) (by decide)
  · have : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
    push_cast
    field_simp
    linarith
  · rw [Nat.choose_two_right,show 2+2*t-1 = 1+2*t by omega]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    nlinarith
  filter_upwards [eventually_ge_atTop (125*t^2),eventually_ge_atTop 1] with n hn pos
  exact Theta.theta_power (by omega : 0 < t)
    (hn.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 8*(t-1))))
    (j := 0) rfl le_rfl pos

#print axioms erdos_766_pair_step
#print axioms erdos_766_theta_step
end Bounds766.Rank
