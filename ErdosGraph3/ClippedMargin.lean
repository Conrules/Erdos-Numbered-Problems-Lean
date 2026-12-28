import ErdosGraph3.ClippedScale

/-!
# The entropy margin at the first stage

Uniform numeric inequalities for any subset retaining at least half of
the host. A core with order at most D satisfies all site restrictions.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

namespace Scale
variable {X r n D : ℝ} {d t : ℕ} (s : Scale X r d)
include s

lemma slack (half : X ≤ 2*n) (dp : 0 < D) (thin : 2048*d*D ≤ X*log r) :
    Slack n D (4*r^64) r (24*log X) d := by
  have rp := s.rp
  have up := s.degree dp.le thin
  have np : 0 < n := by linarith [s.xp]
  refine ⟨np,dp,by linarith [s.huge],s.ap,?_,?_,?_⟩
  · linarith only [thin,mul_le_mul_of_nonneg_right half s.logp.le]
  · have a : 2048 ≤ r^9 := by linarith only [s.huge,le_self_pow₀ s.one (by decide : 9 ≠ 0)]
    linarith only [mul_le_mul_of_nonneg_right s.upper (pow_pos rp 66).le,
      mul_le_mul_of_nonneg_right a (pow_pos rp 119).le,s.size,half]
  have dp' := s.dp
  have a : 16384 ≤ r^36 := by linarith only [s.huge,le_self_pow₀ s.one (by decide : 36 ≠ 0)]
  have e := mul_le_mul s.upper s.entropy (show 0 ≤ 24*log X by linarith [s.ap])
    (pow_pos rp 53).le
  have u := mul_le_mul e (pow_le_pow_left₀ dp.le up 2) (sq_nonneg D)
    (by positivity)
  rw [s.size] at half
  linarith only [mul_le_mul_of_nonneg_right u (pow_pos rp 6).le,
    mul_le_mul_of_nonneg_right a (pow_pos rp 220).le,pow_le_pow_left₀ (by positivity) half 2]

lemma margin (half : X ≤ 2*n) (un : n ≤ X) (dp : 0 < D) (thin : 2048*d*D ≤ X*log r)
    (sz : (t:ℝ) ≤ D) : Margin n D (4*r^64) r (24*log X) d t := by
  have rp := s.rp
  have up := s.degree dp.le thin
  have a : 16 ≤ r^44 := by linarith only [s.huge,le_self_pow₀ s.one (by decide : 44 ≠ 0)]
  have vol : 8*r^84 ≤ n := by
    linarith only [s.size,half,mul_le_mul_of_nonneg_right a (pow_pos rp 84).le]
  have e : 4*(t:ℝ)*r ≤ n := by
    linarith only [mul_le_mul_of_nonneg_right (sz.trans up) rp.le,
      pow_le_pow_right₀ s.one (by decide : 81 ≤ 84),vol,pow_pos rp 84]
  refine (s.slack half dp thin).margin ?_ e ?_
  · have e' := mul_le_mul s.entropy up dp.le rp.le
    linarith only [mul_le_mul_of_nonneg_right e' (pow_pos rp 3).le,vol]
  have tx : (t:ℝ) ≤ X := by
    linarith only [e,un,mul_le_mul_of_nonneg_left s.one (Nat.cast_nonneg (α := ℝ) t),
      Nat.cast_nonneg (α := ℝ) t]
  have u : 1+(t:ℝ) ≤ X^2 := by nlinarith [s.big]
  rw [show 24*log X/8 = log (X^3) by rw [Real.log_pow]; norm_num; ring,
    Real.exp_log (pow_pos s.xp 3)]
  exact (mul_le_mul tx u (by positivity) s.xp.le).trans_eq (by ring)

end Scale

#print axioms Scale.slack
#print axioms Scale.margin
end Bounds567.Packing.Clipped
