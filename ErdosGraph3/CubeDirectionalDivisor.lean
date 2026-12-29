import Mathlib.NumberTheory.Real.Irrational
import ErdosGraph3.CubeDirectionalStability

/-!
# The arithmetic obstruction at equality

Directional means have dyadic denominators. In dimension r²,
a common bias 1/r therefore forces r to be a power of two.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Directional

open Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {n r : ℕ} {i j : Fin n} {g : Rules (Fin n)} {H : Graph n}
  {w : Fin n → ℝ}

theorem integral (g : Rules (Fin n)) (i : Fin n) :
    ∃ m : ℕ, (2:ℝ)^n * (bias g i + 1) = m := by
  let f (x : Finset (Fin n)) : ℕ := if g i x = 1 then 2 else 0
  have e (x) : sign (g i x)+1 = (f x : ℝ) := by
    by_cases a : g i x = 1 <;> norm_num [f,a,sign]
  refine ⟨∑ x, f x,?_⟩
  rw [bias,← (uniform (Fin n)).const (1:ℝ),← (uniform _).add,scale_mean,Nat.cast_sum]
  exact sum_congr rfl fun x _ => e x

theorem divisor (a : (r:ℝ) * bias g i = 1) : r ∣ 2^n := by
  obtain ⟨m,h⟩ := integral g i
  have u : r*m = 2^n*r + 2^n := by
    have v : (r:ℝ)*m = 2^n*r + 2^n := by
      rw [← h]
      linarith only [congrArg (fun t => (2:ℝ)^n*t) a]
    exact_mod_cast v
  have d : r ∣ 2^n*r+2^n := u ▸ dvd_mul_right r m
  exact (Nat.dvd_add_iff_right (dvd_mul_left r (2^n))).mpr d

theorem square (e : 4*(H.edgeSet.ncard:ℝ) = 2^n*(n+Real.sqrt n)) : IsSquare n := by
  by_contra p
  apply irrational_sqrt_natCast_iff.mpr p
  refine ⟨4*(H.edgeSet.ncard:ℚ)/2^n - n,?_⟩
  push_cast
  rw [e,mul_div_cancel_left₀ _ (by positivity)]
  ring

theorem four (p : 0 < n) (h : H ≤ cube n) (a : mono H = 0)
    (e : 4*(H.edgeSet.ncard:ℝ) = 2^n*(n+Real.sqrt n)) :
    ∃ k : ℕ, n = 4^k := by
  obtain ⟨r,v⟩ := square e
  have s : Real.sqrt n = r := by
    rw [v,Nat.cast_mul,Real.sqrt_mul_self (by positivity)]
  have t := optimal a e.ge h ⟨0,p⟩
  rw [s] at t
  obtain ⟨k,_,q⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (divisor t)
  refine ⟨k,?_⟩
  rw [v,q,← mul_pow]; rfl

end Directional

#print axioms Directional.integral
#print axioms Directional.divisor
#print axioms Directional.square
#print axioms Directional.four
end Bounds86
