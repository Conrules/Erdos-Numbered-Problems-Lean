import ErdosGraph3.BipartiteCubicTangent

/-!
# An upper estimate with an explicit linear correction

For k at least twelve the forcing order is at most
k³+3k²−2k+13. The statement avoids truncated subtraction.
-/

noncomputable section
namespace Bounds558.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Bounds1158 Bounds1158.Matrix
variable {n k : ℕ} {x y a b c : ℝ}

theorem force (p : 12 ≤ k) (h : k^3+3*k^2+13 ≤ n+2*k) :
    Forces k 3 3 n := by
  by_contra g
  have d : k^3 ≤ n := by nlinarith [Nat.mul_le_mul_left k p]
  let x := scale n 3 1
  have m : (k:ℝ) ≤ x := by
    apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide)
      (show 0 ≤ x by unfold x scale; positivity)
    rw [show x^3 = (n:ℝ) from root _ (by decide)]
    exact_mod_cast d
  have v : 12 ≤ x := le_trans (by exact_mod_cast p : (12:ℝ) ≤ k) m
  have w : x^3 = (n:ℝ) := root _ (by decide)
  have j := invert (by linarith : 0 < x) (Nat.cast_nonneg k) m (summed g v w.symm)
  rw [w] at j
  exact j.not_ge (by exact_mod_cast h)

theorem upper (p : 12 ≤ k) : Moment.R k 3 3 + 2*k ≤ k^3+3*k^2+13 := by
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show 2*k ≤ k^3+3*k^2+13 by
    nlinarith [Nat.mul_le_mul_left k p])
  have j := Moment.ceiling (force (n:=n) p (by omega))
  omega

#print axioms force
#print axioms upper
end Bounds558.Cubic
