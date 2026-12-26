import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Integer certificates for real logarithms

The numerator of the truncated exponential at u/d is computed using
only natural numbers, with denominator d^k k!. This gives certified
upper bounds for logs of positive rational numbers. For lower bounds
we take the ratio to a power of two.
-/

noncomputable section
namespace Bounds902.LogCert
open Real Finset

def poly (u d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => poly u d k * (k+1)*d + u^(k+1)

def denom (d k : ℕ) := d^k * k.factorial

theorem poly_eq {u d : ℕ} (hd : 0 < d) (k : ℕ) :
    (poly u d k : ℝ) =
      (∑ i ∈ range (k+1), ((u:ℝ)/d)^i / (i.factorial:ℝ)) * (denom d k : ℝ) := by
  induction k with
  | zero => simp [poly,denom]
  | succ k ih =>
    have hd' : (d:ℝ) ≠ 0 := by positivity
    have hk : (k.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [poly, sum_range_succ _ (k+1)]
    push_cast
    rw [ih]
    unfold denom
    rw [Nat.factorial_succ]
    push_cast
    rw [add_mul]
    congr 1
    · ring
    · field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hd')]

def Above (a b u d k : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < d ∧ a*denom d k ≤ b*poly u d k

instance (a b u d k : ℕ) : Decidable (Above a b u d k) := by
  unfold Above
  infer_instance

theorem log_upper {a b u d k : ℕ} (bound : Above a b u d k) :
    log ((a:ℝ)/b) ≤ (u:ℝ)/d := by
  obtain ⟨ha,hb,hd,le⟩ := bound
  have hden : 0 < denom d k := Nat.mul_pos (Nat.pow_pos hd) (Nat.factorial_pos _)
  have e : (a:ℝ)*denom d k ≤ (b:ℝ)*poly u d k := by exact_mod_cast le
  rw [poly_eq hd,← mul_assoc] at e
  have part := le_of_mul_le_mul_right e (show (0:ℝ) < denom d k by exact_mod_cast hden)
  rw [log_le_iff_le_exp (by positivity),div_le_iff₀ (by positivity),mul_comm]
  exact part.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg
    (show 0 ≤ (u:ℝ)/d by positivity) (k+1)) (by positivity))

theorem two_lower : 0.69314718055994 ≤ log 2 := by
  rw [le_log_iff_exp_le (by norm_num)]
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 16) (by decide)).trans ?_
  norm_num [sum_range_succ,Nat.factorial]

theorem log_lower {a b u d k t : ℕ} (bound : Above (2^t*b) a u d k) :
    (t:ℝ)*0.69314718055994 - (u:ℝ)/d ≤ log ((a:ℝ)/b) := by
  have h := log_upper bound
  have hb : 0 < b := Nat.pos_of_ne_zero fun z => by
    have hpos := bound.1
    simp [z] at hpos
  have ha := bound.2.1
  push_cast at h
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow] at h
  rw [log_div (by positivity) (by positivity)]
  linarith only [h, mul_le_mul_of_nonneg_left two_lower (Nat.cast_nonneg (α := ℝ) t)]

end Bounds902.LogCert
