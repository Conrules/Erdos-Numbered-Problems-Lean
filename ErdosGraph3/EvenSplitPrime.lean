import ErdosGraph3.EvenSplitRatio

/-!
# Choosing fields for the next split

Use a prime strictly above the root of the smaller half-length.
Strictness accommodates an extra vertex without changing the
geometric sum.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d]

open Filter Real
open scoped Topology
variable {a b c x y : ℝ}

lemma prime (m : ℕ) (e : 1 < b) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ n < p^(m+1) ∧
      (p:ℝ)^m ≤ b^m*(n:ℝ)^(power m) := by
  have g : Tendsto (fun n : ℕ => (n:ℝ)^((↑(m+1:ℕ):ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0:ℝ) < (↑(m+1:ℕ):ℝ)⁻¹)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [g.eventually (Bounds766.PrimeWindow.primes_in_interval
    (by decide : 0 < 1) (by decide : Nat.Coprime 1 1) zero_lt_one e)] with n h
  obtain ⟨p,t,_,l,v⟩ := h
  rw [one_mul] at l
  refine ⟨p,t,?_,?_⟩
  · have w := pow_lt_pow_left₀ l (by positivity) (by omega : m+1 ≠ 0)
    rw [Real.rpow_inv_natCast_pow (by positivity) (by omega)] at w
    exact_mod_cast w
  have a := pow_le_pow_left₀ (by positivity) v.le m
  rw [mul_pow] at a
  rwa [power,div_eq_mul_inv,mul_comm (m:ℝ),Real.rpow_mul_natCast (by positivity)]

lemma half_cost (u : 0 < m)
    (w : b^m+a < a*2^(power m)) (s : 0 < a) (n : ℕ) :
    (b^m+a)*(↑(n/2:ℕ):ℝ)^(power m) ≤ a*(n:ℝ)^(power m) := by
  have t : (2:ℝ)*↑(n/2:ℕ) ≤ (n:ℝ) := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have h := Real.rpow_le_rpow (by positivity) t (power_pos u).le
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h
  refine (mul_le_mul_of_nonneg_right w.le (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h s.le

#print axioms prime
#print axioms half_cost
end Bounds555
