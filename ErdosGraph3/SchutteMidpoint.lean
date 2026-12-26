import ErdosGraph3.SchutteRatio
import ErdosGraph3.SchutteBranch

/-!
# A midpoint recurrence with an explicit logarithmic loss

The odd-length case keeps the unpaired middle term. The resulting
estimate has no divisibility condition on the sample size.
-/

noncomputable section
namespace Bounds902.Product
open Real

private theorem first_factor {v : ℕ} (hv : 0 < v) (n : ℕ) :
    v.descFactorial (n+1) = v*(v-1).descFactorial n := by
  cases v with
  | zero => omega
  | succ v => exact Nat.succ_descFactorial_succ v n

theorem midpoint {v n : ℕ} (h : ℕ) (hv : n ≤ v) :
    (2*v+1-n+2*h)^n * v.descFactorial n ≤
      (2*v+1-n)^n * (v+h).descFactorial n := by
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 =>
      simp only [Nat.add_sub_cancel, pow_one,Nat.descFactorial_one]
      exact le_of_eq (by ring)
    | k+2 =>
      let p := 2*v+1-(k+2)
      have mid : 2*(v-1)+1-k = p := by unfold p; omega
      have inner := ih k (by omega) (v := v-1) (by omega)
      rw [mid] at inner
      have outer := pair (x := v) (y := v-(k+1)) (p := p) (q := 2*h) (h := h)
        (by rw [show v+(v-(k+1)) = p by unfold p; omega]; exact le_of_eq (by ring))
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ (v+h),
          first_factor (show 0 < v by omega),first_factor (show 0 < v+h by omega),
          show v+h-(k+1) = v-(k+1)+h by omega,
          show v+h-1 = v-1+h by omega]
      change (p+2*h)^(k+2) * _ ≤ p^(k+2)*_
      calc
        _ = ((p+2*h)^2*(v*(v-(k+1)))) *
            ((p+2*h)^k*(v-1).descFactorial k) := by ring
        _ ≤ (p^2*((v+h)*(v-(k+1)+h))) *
            (p^k*(v-1+h).descFactorial k) := Nat.mul_le_mul outer inner
        _ = _ := by ring

theorem midpoint_log {n v h : ℕ} (hn : 0 < n) (hv : n ≤ v)
    (ok : (v+h).descFactorial n ≤ (n*2^n)*v.descFactorial n) :
    (2*(h:ℝ)-(v+h:ℕ)+((n:ℝ)-1)/2)*n ≤
      log n * (((v+h:ℕ):ℝ) - ((n:ℝ)-1)/2) := by
  let p := 2*v+1-n
  have hp : 0 < p := by unfold p; omega
  have scale : (p+2*h)^n ≤ n*(2*p)^n := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.descFactorial_pos.mpr hv)
    refine (midpoint h hv).trans ?_
    calc
      _ ≤ p^n*((n*2^n)*v.descFactorial n) := Nat.mul_le_mul_left _ ok
      _ = _ := by rw [mul_pow]; ring
  have a : (0:ℝ) < p := by positivity
  have b : (0:ℝ) < n := by positivity
  have upper : ((p:ℝ)+2*h)^n ≤ (n:ℝ)*(2*p:ℝ)^n := by exact_mod_cast scale
  have c := log_le_log (by positivity) upper
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at c
  have d := log_le_sub_one_of_pos (show (0:ℝ) < 2*p/(p+2*(h:ℝ)) by positivity)
  rw [log_div (by positivity) (by positivity)] at d
  have r : (n:ℝ)*(1-2*p/(p+2*(h:ℝ))) ≤ log n := by
    linarith only [c, mul_le_mul_of_nonneg_left d b.le]
  have y := mul_le_mul_of_nonneg_right r (show (0:ℝ) ≤ p+2*(h:ℝ) by positivity)
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ (by positivity)] at y
  have peq : (p:ℝ) = 2*(v:ℝ)+1-n := by
    unfold p
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [peq] at y
  push_cast
  linarith only [y]

end Bounds902.Product
