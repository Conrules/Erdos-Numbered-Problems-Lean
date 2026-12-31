import ErdosGraph3.CubeFibresPad
import ErdosGraph3.PrimeWindowIntervals

/-!
# Primes and the rounded orders

For every fixed ratio below one, there is eventually a
rounded order of the construction between that fraction
of n and n. We need primes in the progression 3 modulo 8
on a scale proportional to the fourth root of n.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

open Real
variable {p n m : ℕ} {c : ℝ}

open Filter
variable {r A X : ℝ}

def scale (n : ℕ) := √(√((n:ℝ)/(2+alpha)))

lemma scale_pos (n : ℕ) : 0 ≤ scale n := sqrt_nonneg _

lemma scale_four (n : ℕ) : (2+alpha)*(scale n)^4 = n := by
  have t := alpha_range.1
  rw [show (scale n)^4 = ((scale n)^2)^2 by ring,scale,sq_sqrt (sqrt_nonneg _),
    sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]

lemma scale_large : Tendsto scale atTop atTop := by
  have t := alpha_range.1
  have v : Tendsto (fun n : ℕ => (n:ℝ)/(2+alpha)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  exact tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp v)

lemma interval_fit (a : 0 < A) (hi : (p:ℝ) < scale n) (lo : A*scale n < p)
    (room : 2 ≤ ((2+alpha)*(A^4-r^2))*scale n) :
    sizeAt p ≤ n ∧ r^2*(n:ℝ) ≤ sizeAt p := by
  have t := alpha_range.1
  have v := scale_pos n
  have s := size_sandwich p
  have b := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hi.le 4) (show 0 ≤ 2+alpha by positivity)
  constructor
  · exact_mod_cast s.1.trans (b.trans_eq (scale_four n))
  have d := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg a.le v) lo.le 4) (show 0 ≤ 2+alpha by positivity)
  rw [← scale_four n]
  linarith only [d,s.2,pow_le_pow_left₀ (Nat.cast_nonneg _) hi.le 3,
    mul_le_mul_of_nonneg_right room (pow_nonneg v 3)]

lemma choice (v : 0 < r) (b : r < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ 7 ≤ p ∧
      3 ≤ nextTerm*p ∧ sizeAt p ≤ n ∧ r^2*(n:ℝ) ≤ sizeAt p := by
  obtain ⟨A,u,t⟩ := exists_between (show √r < 1 by
    nlinarith [sq_sqrt v.le,sqrt_nonneg r])
  have a : 0 < A := (sqrt_pos.mpr v).trans u
  have l : 0 < (2+alpha)*(A^4-r^2) := by
    have i : r < A^2 := by nlinarith [sq_sqrt v.le,sqrt_nonneg r]
    have j := pow_lt_pow_left₀ i v.le (by decide : 2 ≠ 0)
    rw [← pow_mul] at j
    exact mul_pos (by linarith [alpha_range]) (sub_pos.mpr j)
  have s := scale_large.const_mul_atTop a
  filter_upwards [scale_large.eventually (Bounds766.PrimeWindow.primes_in_interval
    (q := 8) (b := 3) (by decide) (by decide) a t),
    (scale_large.const_mul_atTop l).eventually (eventually_ge_atTop 2),
    s.eventually (eventually_ge_atTop 7),
    (s.const_mul_atTop next_pos).eventually (eventually_ge_atTop 3)] with n h e g k
  obtain ⟨p,hp,res,lo,hi⟩ := h
  rw [one_mul] at hi
  have z : (7:ℝ) ≤ p := le_trans g lo.le
  have m : p % 8 = 3 := res
  exact ⟨p,hp,m,by exact_mod_cast z,le_trans k
    (mul_le_mul_of_nonneg_left lo.le next_pos.le),interval_fit a hi lo e⟩

#print axioms scale_four
#print axioms scale_large
#print axioms interval_fit
#print axioms choice
end Bounds576
