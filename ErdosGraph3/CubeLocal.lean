import ErdosGraph3.CubeCharge

/-!
# Excess versus probability of a two-sided obstruction

For a pivot with N² coordinates on each side, the bias is at most
four times the probability of obstruction plus 2/N. No restrictions
on degree or symmetry are used in this local comparison.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V}
namespace Block
variable (A : Block I) {f : Rules V}

theorem local_estimate {s : ℕ} (hl : A.lo.card = s) (hr : A.hi.card = s)
    (x : Finset V) :
    2 * (s : ℝ) * lower f A.p x ≤
      2 * (A.weight f x * lower f A.p x) + variation A.lo A.hi x := by
  have b : 2 * ((s : ℝ) - A.weight f x) * lower f A.p x ≤ variation A.lo A.hi x := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (lower_abs _ _ _)).trans
    rw [abs_mul,abs_sub_comm,← abs_mul]
    exact A.weight_bound hl hr f x
  linarith only [b]

variable [Fintype V]

theorem local_bias (h : Blind I f) {N : ℕ} (hp : 0 < N)
    (hl : A.lo.card = N^2) (hr : A.hi.card = N^2) :
    bias f A.p ≤ 4 * A.obstruction f + 2 / N := by
  have b := (uniform V).mono (A.local_estimate (f := f) hl hr)
  rw [(uniform V).left,(uniform V).add,(uniform V).left,Nat.cast_pow] at b
  have u := A.weight_mean f
  rw [hr,Nat.cast_pow] at u
  have v := variation_bound A.disj hl hr
  have pn : 0 < (N : ℝ) := by exact_mod_cast hp
  have t := lower_mean h A.pin
  apply (mul_le_mul_iff_right₀ pn).mp
  rw [mul_add,mul_div_cancel₀ _ pn.ne']
  apply (mul_le_mul_iff_right₀ pn).mp
  linear_combination b + 2 * u + v - (N : ℝ)^2 * t

end Block

#print axioms Block.local_bias
end Bounds86
