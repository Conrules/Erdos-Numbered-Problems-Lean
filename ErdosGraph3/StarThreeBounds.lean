import ErdosGraph3.StarTest

/-!
# Two quadratic bounds and a sign window for cubic defect

The variable t is the square root of the degree minus one,
and the two auxiliary polynomials majorize the counts of
vertices with two unpaired edges and with a dominating triple.
-/

noncomputable section
namespace Bounds552.Three
variable {t s b y a : ℝ}

def order (t : ℝ) := (t^2+1)*t^2+1+3
def heavyCap (t : ℝ) := t^3+t^2+t+2
def hubCap (t : ℝ) := t^3+5*t^2+14*t+1

theorem comparison {c p : ℝ}
    (u : (t^2+1-c)^2*s ≤ (order t-s)*(s+t^2))
    (pos : 0 < (t^2+1-c)^2*p - (order t-p)*(p+t^2))
    (inc : 0 < (t^2+1-c)^2 - order t + 2*p + t^2) : s ≤ p := by
  by_contra! big
  have v := mul_pos (sub_pos.mpr big) inc
  linarith only [pos,v,u,sq_nonneg (s-p)]

theorem heavy_bound (ht : 47 ≤ t)
    (u : (t^2+1-2)^2*s ≤ (order t-s)*(s+t^2)) : s ≤ heavyCap t := by
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le ht
  apply comparison u <;> unfold order heavyCap <;> ring_nf <;> positivity

theorem hub_bound (ht : 47 ≤ t)
    (u : (t^2+1-6)^2*b ≤ (order t-b)*(b+t^2)) : b ≤ hubCap t := by
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le ht
  apply comparison u <;> unfold order hubCap <;> ring_nf <;> positivity

theorem low (ht : 47 ≤ t) :
    0 < t*(value (t^2) 3 0 0 - 8*t^4*(-t^2-14/5)) - 72*(order t+3) := by
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le ht
  unfold value order
  ring_nf
  positivity

theorem high (ht : 47 ≤ t) :
    0 < t*(8*t^4*(-t^2+t-1/2) -
      value (t^2) 3 (2*heavyCap t) (2*order t + 4*hubCap t)) - 72*(order t+3) := by
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le ht
  unfold value heavyCap hubCap order
  ring_nf
  positivity

theorem window (ht : 47 ≤ t) (sp : 0 ≤ s) (hs : s ≤ heavyCap t) (yp : 0 ≤ y)
    (hy : y ≤ 2*order t + 4*hubCap t)
    (bound : |8*(t^2)^2*t*a - value (t^2) 3 (2*s) y| * t ≤ 8*3^2*(order t+3)) :
    -t^2-14/5 < t*a ∧ t*a < -t^2+t-1/2 := by
  have p : 0 < t := by linarith
  have q : 0 < 8*t^5 := by positivity
  rw [← abs_of_pos p,← abs_mul,abs_of_pos p,abs_le] at bound
  have i := low ht
  have j := high ht
  unfold value at i j bound
  constructor
  · apply lt_of_mul_lt_mul_left _ q.le
    linarith only [i,bound.1,mul_nonneg p.le yp,mul_nonneg (pow_nonneg p.le 3) sp]
  · apply lt_of_mul_lt_mul_left _ q.le
    linarith only [j,bound.2,mul_le_mul_of_nonneg_left hy p.le,
      mul_le_mul_of_nonneg_left hs (pow_nonneg p.le 3)]

#print axioms window
end Bounds552.Three
