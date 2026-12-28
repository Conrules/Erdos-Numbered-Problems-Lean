import ErdosGraph3.OverlapReserve

/-!
# Comparing powers in the two-step condition

Only K r⁴ ≤ X is needed. Since r is a small fixed power of the order,
this permits any fixed power saving on the number of visits.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {X p r K L : ℝ} {k d : ℕ}

lemma reserve_space (rp : 1990656 ≤ r) (kx : r^32 ≤ X) (pt : p^5 ≤ X*r) (pp : 0 < p) :
    1536*p^4*r^4 ≤ X := by
  have one : 1 ≤ r := by linarith
  have r0 : 0 < r := by linarith
  have xp : 0 < X := (pow_pos r0 _).trans_le kx
  have u : 1536^5 * r^24 ≤ X := by
    have b : (1536:ℝ)^5 ≤ r^8 :=
      (pow_le_pow_left₀ (by norm_num) (show 1536 ≤ r by linarith) 5).trans
        (pow_le_pow_right₀ one (by decide))
    linarith only [mul_le_mul_of_nonneg_right b (pow_pos r0 24).le,kx]
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) xp.le
  calc
    _ = 1536^5 * r^20 * (p^5)^4 := by ring
    _ ≤ 1536^5 * r^20 * (X*r)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) pt 4) (by positivity)
    _ ≤ X^5 := by linarith only [mul_le_mul_of_nonneg_right u (pow_pos xp 4).le]

lemma reserve_shared (rp : 1990656 ≤ r) (xp : 0 < X) (pt : p^5 ≤ X*r)
    (kn : 0 ≤ K) (s : K*r^4 ≤ X) : 1990656*p^5*r^2*K ≤ X^2 := by
  have r0 : 0 < r := by linarith
  linarith only [mul_le_mul_of_nonneg_right pt (by positivity : 0 ≤ 1990656*r^2*K),
    mul_le_mul_of_nonneg_right rp (by positivity : 0 ≤ X*r^3*K),
    mul_le_mul_of_nonneg_left s xp.le]

lemma reserve_power (xn : 0 < X) (rp : 0 < r) (s : 288*p^5 ≤ X*log r) :
    p^5 ≤ X*r := by
  linarith only [s,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos rp) xn.le,
    mul_pos xn rp,xn]

lemma reserve_scale (hk : 32 ≤ k) (large : 2^24*(k:ℝ)^2 ≤ r)
    (size : X = r^k) (deg : (d:ℝ) = p^2) (one : 1 ≤ p)
    (s : factor k * p^5 ≤ X * log X)
    (kn : 0 ≤ K) (low : K*r^4 ≤ X) : LocalScale X p r K d := by
  have ka : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have kp : (0:ℝ) < k := by linarith
  have rp : 1990656 ≤ r := by nlinarith
  have rr : 1 ≤ r := by linarith
  have kx : r^32 ≤ X := by rw [size]; exact pow_le_pow_right₀ rr hk
  have x : 4 ≤ X := by linarith [le_self_pow₀ rr (by decide : 32 ≠ 0)]
  have xp : 0 < X := by linarith
  have pp : 0 < p := by linarith
  have u : 288*p^5 ≤ X*log r := by
    apply le_of_mul_le_mul_left _ kp
    rw [factor,show log X = k*log r by rw [size,log_pow]] at s
    linarith only [s,mul_le_mul_of_nonneg_left (log_nonneg ka)
      (by positivity : 0 ≤ (k:ℝ)*p^5),show 0 ≤ (k:ℝ)*p^5 by positivity]
  have pt := reserve_power xp (by linarith) u
  exact ⟨x,one,deg.le,rr,by rw [size]; exact reserve_entropy hk large,
    reserve_space rp kx pt pp,u,reserve_shared rp xp pt kn low⟩

#print axioms reserve_space
#print axioms reserve_shared
#print axioms reserve_scale
end Bounds567.Packing
