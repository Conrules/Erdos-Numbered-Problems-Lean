import ErdosGraph3.OverlapCriterion

/-!
# Covering all host orders

For small roots the logarithmic criterion implies 2916 d⁵ ≤ X².
Otherwise the fifth-power inequality produces a valid LocalScale. The
degenerate case d = 0 is included.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {X p r K L : ℝ} {k d : ℕ}

def WalkBound (X K : ℝ) (k d : ℕ) : Prop :=
  ∀ p r : ℝ, 0 < p → 0 < r → X = r^k → (d:ℝ) = p^2 → p^5 ≤ X*r → K*r^4 ≤ X

lemma reserve_dichotomy (hk : 32 ≤ k) (one : 1 ≤ X) (kn : 0 ≤ K)
    (s : factor k ^ 2 * (d:ℝ)^5 ≤ (X * log X)^2)
    (walk : WalkBound X K k d) :
    2916*(d:ℝ)^5 ≤ X^2 ∨ ∃ p r, LocalScale X p r K d := by
  have xp : 0 < X := by linarith
  rcases eq_zero_or_pos d with rfl | dp
  · left
    simpa using sq_nonneg X
  obtain ⟨r,rr,size⟩ := reserve_root one hk
  have rp : 0 < r := by linarith
  let p := √(d:ℝ)
  have deg : (d:ℝ) = p^2 := (sq_sqrt (Nat.cast_nonneg d)).symm
  have pn : 0 ≤ p := sqrt_nonneg _
  have pm : 1 ≤ p := by nlinarith [show (1:ℝ) ≤ d by exact_mod_cast dp]
  have pp : 0 < p := by linarith
  have u : factor k * p^5 ≤ X * log X := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (mul_nonneg xp.le (log_nonneg one))
    rw [mul_pow,← pow_mul,mul_comm 5,pow_mul,← deg]
    exact s
  rcases le_total r (2^24*(k:ℝ)^2) with sm | large
  · left
    have lg : 54*log X ≤ factor k := by rw [size]; exact reserve_log hk rr sm
    have fp := factor_pos hk
    have lim : 54*p^5 ≤ X := by
      apply le_of_mul_le_mul_left _ fp
      linarith only [mul_le_mul_of_nonneg_left lg xp.le,u]
    rw [deg]
    linarith only [pow_le_pow_left₀ (by positivity) lim 2]
  right
  refine ⟨p,r,reserve_scale hk large size deg pm u kn (walk p r pp rp size deg ?_)⟩
  have ka : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have kp : (0:ℝ) < k := by linarith
  apply le_of_mul_le_mul_left _ kp
  rw [factor,show log X = k*log r by rw [size,log_pow]] at u
  linarith only [u,mul_le_mul_of_nonneg_left (log_nonneg ka)
    (by positivity : 0 ≤ (k:ℝ)*p^5),show 0 ≤ (k:ℝ)*p^5 by positivity,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos rp)
      (by positivity : 0 ≤ (k:ℝ)*X),mul_pos kp xp]

#print axioms reserve_dichotomy
end Bounds567.Packing
