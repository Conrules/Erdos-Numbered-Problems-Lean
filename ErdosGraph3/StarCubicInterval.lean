import ErdosGraph3.StarCubicTest

/-!
# A short interval for the candidate integer

A coarse estimate puts 4a² between m+4 and m+10.
The improvement for the complete components will then
let us raise the lower endpoint.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {m t a Y Z : ℝ}

def err (m a t Y Z : ℝ) := 16*m^3*t*a - mainTerm m Y Z

lemma clean (l : 1048576 ≤ m) (p : 0 ≤ t) (e : t^2 = m)
    (q : |err m a t Y Z| * t ≤ 1296*((m+1)*m+1+3+1)) :
    |err m a t Y Z| ≤ 2*m^2 := by
  have b : 1024 ≤ t := by nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < t by linarith)
  linarith only [q,l,mul_le_mul_of_nonneg_left b (sq_nonneg m),
    mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ m by linarith)]

lemma bounds (l : 1048576 ≤ m) (q : |err m a t Y Z| ≤ 2*m^2)
    (yl : 0 ≤ Y) (y : Y ≤ 2*((m+1)*m+1+3))
    (zl : 0 ≤ Z) (z : Z ≤ 18*((m+1)*m+1+3)) :
    9 < 4*(2*t*a-m) ∧ 2*(2*t*a-m) < 9 := by
  have p : 0 < m := by linarith
  have r := mul_nonneg (sub_nonneg.mpr l) p.le
  have s := mul_nonneg (sub_nonneg.mpr l) (sq_nonneg m)
  unfold err mainTerm at q
  obtain ⟨u,v⟩ := abs_le.mp q
  constructor
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ m^3 by positivity)
    linarith only [u,mul_le_mul_of_nonneg_left y p.le,z,l,r,s]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ m^3 by positivity)
  linarith only [v,mul_nonneg p.le yl,zl,l,r,s]

lemma coarse (l : 1048576 ≤ m) (e : t^2 = m)
    (b : 9 < 4*(2*t*a-m) ∧ 2*(2*t*a-m) < 9) :
    m+4 < 4*a^2 ∧ 4*a^2 < m+10 := by
  have p : 0 < m := by linarith
  let x := 2*t*a-m
  have c : 9 < 4*x := b.1
  have d : 2*x < 9 := b.2
  have y : x^2 + 2*m*x = m*(4*a^2-m) := by
    unfold x
    linear_combination 4*a^2*e
  constructor
  · apply lt_of_mul_lt_mul_left _ p.le
    linarith only [y,mul_lt_mul_of_pos_left c p,sq_nonneg x,p]
  apply lt_of_mul_lt_mul_left _ p.le
  have f : x^2 < 21 := by nlinarith only [c,d]
  linarith only [y,mul_lt_mul_of_pos_left d p,f,l]
lemma sharp (l : 1048576 ≤ m) (e : t^2 = m) (q : |err m a t Y Z| ≤ 2*m^2)
    (y : 2*Y ≤ 5*m) (z : Z ≤ 18*((m+1)*m+1+3)) :
    m+8 < 4*a^2 := by
  have p : 0 < m := by linarith
  let x := 2*t*a-m
  have r : 32*m-61 ≤ 8*m*x := by
    unfold err mainTerm at q
    unfold x
    apply le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
    linarith only [(abs_le.mp q).1,mul_le_mul_of_nonneg_left y p.le,z,l]
  have b : 63 ≤ 16*x := by
    apply le_of_mul_le_mul_left _ p
    linarith only [r,l]
  have g : x^2 + 2*m*x = m*(4*a^2-m) := by
    unfold x
    linear_combination 4*a^2*e
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [g,r,sq_nonneg (16*x-63),b]

lemma nonsquare {m : ℕ} {a : ℤ} (l : 1048576 ≤ m)
    (r : (m:ℝ)+4 < 4*(a:ℝ)^2 ∧ 4*(a:ℝ)^2 < m+10) : ¬ IsSquare (m-3) := by
  have b : (m:ℤ)+4 < 4*a^2 ∧ 4*a^2 < m+10 := by exact_mod_cast r
  rintro ⟨k,e⟩
  have i : (m:ℤ) = (k:ℤ)^2 + 3 := by
    exact_mod_cast (show m = k^2+3 by rw [sq,← e]; omega)
  have j : (7:ℤ) ≤ k := by
    have w : (1048576:ℤ) ≤ m := by exact_mod_cast l
    by_contra! g
    nlinarith [Int.natCast_nonneg k]
  have v : (k:ℤ) < |2*a| := by
    by_contra! g
    nlinarith only [b.1,i,sq_abs (2*a),pow_le_pow_left₀ (abs_nonneg _) g 2]
  have u : (k:ℤ)+1 ≤ |2*a| := by omega
  nlinarith only [b.2,i,j,sq_abs (2*a),pow_le_pow_left₀
    (show (0:ℤ) ≤ (k:ℤ)+1 by omega) u 2]

#print axioms sharp
#print axioms nonsquare
#print axioms clean
#print axioms bounds
#print axioms coarse
end Bounds552.Cubic
