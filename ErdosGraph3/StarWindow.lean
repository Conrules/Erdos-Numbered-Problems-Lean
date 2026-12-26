import ErdosGraph3.StarTest

/-!
# Locating the odd integer at defect five

For t = sqrt m at least 64, the errors in the two endpoints are
7/(2t) and 5/(2t). Positivity of the auxiliary polynomials is
checked by expanding about t = 64.
-/

noncomputable section
namespace Bounds552.Five
variable {t s y a : ℝ}

def order (t : ℝ) := (t^2+1)*t^2+1+5
def cap (t : ℝ) := t^3+2*t^2+4*t

theorem cap_bound (ht : 64 ≤ t)
    (u : (t^2+1-3)^2*s ≤ (order t-s)*(s+t^2)) : s ≤ cap t := by
  have pos : 0 < (t^2+1-3)^2*cap t - (order t-cap t)*(cap t+t^2) := by
    obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le ht
    unfold cap order
    ring_nf
    positivity
  have inc : 0 < 2*cap t - 4*t^2 - 2 := by
    obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le ht
    unfold cap
    ring_nf
    positivity
  by_contra! big
  have v := mul_pos (sub_pos.mpr big) inc
  unfold order at u pos
  linarith only [pos,v,u,sq_nonneg (s-cap t)]

theorem low (ht : 64 ≤ t) :
    0 < t*(value (t^2) 5 (order t) 0 - 8*t^4*(-t^2/2-7/2)) -
      200*(order t+5) := by
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le ht
  unfold value order
  ring_nf
  positivity

theorem high (ht : 64 ≤ t) :
    0 < t*(8*t^4*(-t^2/2+t+5/2) - value (t^2) 5 (order t+2*cap t) (8*order t)) -
      200*(order t+5) := by
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le ht
  unfold value cap order
  ring_nf
  positivity

theorem window (ht : 64 ≤ t) (sp : 0 ≤ s) (hs : s ≤ cap t) (yp : 0 ≤ y)
    (hy : y ≤ 8*order t)
    (bound : |8*(t^2)^2*t*a - value (t^2) 5 (order t+2*s) y| * t ≤
      8*5^2*(order t+5)) :
    -t^2/2-7/2 < t*a ∧ t*a < -t^2/2+t+5/2 := by
  have p : 0 < t := by linarith
  have q : 0 < 8*t^5 := by positivity
  rw [show |8*(t^2)^2*t*a - value (t^2) 5 (order t+2*s) y| * t =
      |(8*(t^2)^2*t*a - value (t^2) 5 (order t+2*s) y)*t| by rw [abs_mul,abs_of_pos p],abs_le] at bound
  have i := low ht
  have j := high ht
  unfold value at i j bound
  constructor
  · apply lt_of_mul_lt_mul_left _ q.le
    linarith only [i,bound.1,mul_nonneg p.le yp,mul_nonneg (pow_nonneg p.le 3) sp]
  · apply lt_of_mul_lt_mul_left _ q.le
    linarith only [j,bound.2,mul_le_mul_of_nonneg_left hy p.le,
      mul_le_mul_of_nonneg_left hs (pow_nonneg p.le 3)]

#print axioms cap_bound
#print axioms window
end Bounds552.Five
