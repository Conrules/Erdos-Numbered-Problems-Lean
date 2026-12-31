import ErdosGraph3.PartiteTwo

/-!
# Normalization at the conjectured exponent

The scale at step j is n^(1/r^j). Normalize the mass at
uniformity t by multiplying it by the scale at t−1. In
uniformity two, the first error is given by the two
lower-order terms in the matrix estimate.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157 Bounds1157.Links
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


def scale (n r j : ℕ) := (n:ℝ)^(((r:ℝ)^j)⁻¹)

lemma scale_pos (h : 0 < n) (r j : ℕ) : 0 < scale n r j := by
  unfold scale
  positivity

lemma scale_one (n r : ℕ) : scale n r 1 = (n:ℝ)^((r:ℝ)⁻¹) := by simp [scale]

lemma root (n : ℕ) (p : 0 < r) : (scale n r 1)^r = (n:ℝ) := by
  rw [scale_one, Real.rpow_inv_natCast_pow (by positivity) p.ne']

lemma step_scale (n r j : ℕ) : scale n r (j+1) = (scale n r j)^((r:ℝ)⁻¹) := by
  unfold scale
  rw [pow_succ,mul_inv,Real.rpow_mul (by positivity)]

lemma scale_anti (h : 0 < n) (p : 0 < r) (q : a ≤ b) :
    scale n r b ≤ scale n r a := by
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h : (1:ℝ) ≤ n)
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀
    (by exact_mod_cast p : (1:ℝ) ≤ r) q)

lemma scaled (h : 0 < n) (r t : ℕ) :
    (n:ℝ)^t / scale n r (t-1) =
      (n:ℝ)^((t:ℝ)-((r:ℝ)^(t-1))⁻¹) := by
  rw [Real.rpow_sub (by positivity),Real.rpow_natCast]
  rfl

def initialError (n r : ℕ) :=
  (↑(r-1 : ℕ):ℝ) / scale n r 1 +
    (↑(r-2 : ℕ):ℝ) / (scale n r 1)^(r-1)

lemma initial_nonneg (n r : ℕ) : 0 ≤ initialError n r := by
  unfold initialError scale
  positivity

theorem two_scaled (h : 0 < n) (p : 2 ≤ r) :
    mass n 2 (boxNumber n 2 r) * scale n r 1 ≤ 1 + initialError n r := by
  let x := scale n r 1
  have z := scale_pos h r 1
  have f := root n (by omega : 0 < r)
  have l := two p z.le f.symm
  have i : (n:ℝ) = x^(r-2)*x*x := by
    rw [← pow_succ,← pow_succ,Nat.sub_add_cancel p]
    exact f.symm
  have b : (scale n r 1)^(r-1) = x^(r-2)*x := by
    rw [← pow_succ,show r-2+1 = r-1 by omega]
  rw [mass,initialError,b]
  rw [b] at l
  change 0 < x at z
  change 2*(boxNumber n 2 r:ℝ) ≤ (n:ℝ)*(x^(r-2)*x+↑(r-1 : ℕ)*x^(r-2)+↑(r-2 : ℕ)) at l
  rw [Nat.factorial_two,Nat.cast_ofNat]
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right l
    (by positivity : 0 ≤ (n:ℝ)^2)) z.le)
  change (n:ℝ)*(x^(r-2)*x+↑(r-1 : ℕ)*x^(r-2)+↑(r-2 : ℕ))/n^2*x ≤
    1 + ((↑(r-1 : ℕ):ℝ)/x + ↑(r-2 : ℕ)/(x^(r-2)*x))
  rw [i]
  apply le_of_eq
  field_simp
  ring

#print axioms step_scale
#print axioms scale_anti
#print axioms scaled
#print axioms two_scaled
end Bounds1158
