import ErdosGraph3.PartiteUpper

/-!
# An error uniform in the number of parts

As soon as n ≥ 2^r, both errors in the convex combination
are at most r/n^(1/r). This bound is independent of t.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157 Bounds1157.Links
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


lemma small_initial (h : 0 < n) (p : 2 ≤ r) (l : 2 ≤ scale n r 1) :
    initialError n r ≤ r / scale n r 1 := by
  let x := scale n r 1
  have z : 0 < x := scale_pos h _ _
  have b : (↑(r-2 : ℕ):ℝ) ≤ x^(r-2) := by
    have w := Nat.lt_two_pow_self (n := r-2)
    have c : (↑(r-2 : ℕ):ℝ) ≤ 2^(r-2) := by exact_mod_cast w.le
    exact c.trans (pow_le_pow_left₀ (by norm_num) l _)
  have i : (↑(r-2 : ℕ):ℝ) / x^(r-1) ≤ 1 / x := by
    rw [div_le_div_iff₀ (by positivity) z,one_mul,
      show x^(r-1) = x^(r-2)*x by rw [← pow_succ,show r-2+1 = r-1 by omega]]
    exact mul_le_mul_of_nonneg_right b z.le
  unfold initialError
  refine (add_le_add_right i _).trans_eq ?_
  rw [show x = scale n r 1 from rfl,← add_div,Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_one,sub_add_cancel]

lemma small_steady (h : 0 < n) (p : 2 ≤ r) :
    steady n r ≤ r / scale n r 1 := by
  have y := scale_pos h r 1
  have b : 1 ≤ scale n r 1 :=
    Real.one_le_rpow (by exact_mod_cast h : (1:ℝ) ≤ n) (by positivity)
  have d := pow_le_pow_right₀ b p
  rw [root n (by omega : 0 < r),sq] at d
  have a := scale_anti h (by omega : 0 < r) (by decide : 1 ≤ 2)
  rw [steady,div_le_div_iff₀ (by positivity) y,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right a y.le).trans d) (by positivity)

theorem uniform_error (h : 0 < n) (p : 2 ≤ r) (l : 2 ≤ scale n r 1) (j : ℕ) :
    error n r j ≤ r / scale n r 1 := by
  have w : (1:ℝ) ≤ (r:ℝ)^j := one_le_pow₀ (by exact_mod_cast (show 1 ≤ r by omega))
  have y := div_le_div_of_nonneg_right (small_initial h p l) (by positivity : 0 ≤ (r:ℝ)^j)
  have z := mul_le_mul_of_nonneg_left (small_steady h p)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ w))
  exact (add_le_add y z).trans_eq (by ring)

#print axioms small_initial
#print axioms small_steady
#print axioms uniform_error
end Bounds1158
