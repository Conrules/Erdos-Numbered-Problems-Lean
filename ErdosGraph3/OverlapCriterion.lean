import ErdosGraph3.OverlapPowers
import ErdosGraph3.SizeLinear

/-!
# A finite logarithmic criterion

Pass between powers of the order and a small reserve. The dichotomy
has no lower cutoff on X. Either the old greedy estimate applies or the
stronger packing conditions hold.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {X p r K L : ℝ} {k d : ℕ}

lemma reserve_visits (hk : 32 ≤ k) (rp : 0 < r) (size : X = r^k)
    (s : K^k ≤ X^(k-4)) : K*r^4 ≤ X := by
  have xp : 0 < X := by rw [size]; exact pow_pos rp k
  apply le_of_pow_le_pow_left₀ (show k ≠ 0 by omega) xp.le
  rw [mul_pow,← pow_mul,mul_comm 4,pow_mul,← size]
  exact (mul_le_mul_of_nonneg_right s (pow_pos xp 4).le).trans_eq (by
    rw [← pow_add,Nat.sub_add_cancel (show 4 ≤ k by omega)])

lemma reserve_max (hk : 32 ≤ k) (rp : 0 < r) (size : X = r^k)
    (s : L^(5*k) ≤ X^(3*k-22)) : L^5*r^22 ≤ X^3 := by
  have xp : 0 < X := by rw [size]; exact pow_pos rp k
  apply le_of_pow_le_pow_left₀ (show k ≠ 0 by omega) (pow_pos xp 3).le
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm 22,pow_mul r,← size,← pow_mul]
  exact (mul_le_mul_of_nonneg_right s (pow_pos xp 22).le).trans_eq (by
    rw [← pow_add,Nat.sub_add_cancel (show 22 ≤ 3*k by omega)])

lemma reserve_degree (xn : 0 < X) (rp : 0 < r) (ln : 0 ≤ L)
    (deg : (d:ℝ) = p^2) (pp : 0 < p) (pt : p^5 ≤ X*r)
    (s : L^5*r^22 ≤ X^3) : (d:ℝ)*L*r^4 ≤ X := by
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) xn.le
  rw [deg]
  calc
    _ = (p^5)^2*(L^5*r^20) := by ring
    _ ≤ (X*r)^2*(L^5*r^20) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) pt 2) (by positivity)
    _ ≤ X^5 := by linarith only [mul_le_mul_of_nonneg_left s (sq_nonneg X)]

#print axioms reserve_visits
#print axioms reserve_max
#print axioms reserve_degree
end Bounds567.Packing
