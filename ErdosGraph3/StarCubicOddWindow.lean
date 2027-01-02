import ErdosGraph3.StarCubicCaps

/-!
# A sign window down to m=31

The third mixed trace and the refined set counts give
an interval narrow enough to exclude both neighbouring odd
integers in the admissible part of each square interval.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace EvenDegree

variable {s y z t a u : ℝ}

theorem low (l : 11/2 ≤ t) :
    0 < t*(mainOdd (t^2) 0 0 0-16*(t^2)^3*(-t^2-14/5))-162*(sizeAt t+3) := by
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le l
  unfold mainOdd sizeAt
  ring_nf
  positivity

theorem high (l : 11/2 ≤ t) :
    0 < t*(16*(t^2)^3*(-t^2+t-1/2) - mainOdd (t^2) (cap t)
      (2*(sizeAt t-cap t)+4*limitHub t) (9*sizeAt t+10*cap t))-162*(sizeAt t+3) := by
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le l
  unfold mainOdd cap limitHub sizeAt
  ring_nf
  positivity

lemma valid (l : 11/2 ≤ t)
    (p : s ≤ cap t) (q : u ≤ limitHub t)
    (ty : y ≤ 2*(sizeAt t-s)+4*u) (tz : z ≤ 9*sizeAt t+5*(2*s)) :
    mainOdd (t^2) s y z ≤ mainOdd (t^2) (cap t)
      (2*(sizeAt t-cap t)+4*limitHub t) (9*sizeAt t+10*cap t) := by
  have c : 0 ≤ 16*t^4-12*t^2+50 := by
    obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le l
    ring_nf
    positivity
  unfold mainOdd
  linarith only [mul_le_mul_of_nonneg_left p c,
    mul_le_mul_of_nonneg_left q (sq_nonneg t),mul_le_mul_of_nonneg_left ty (sq_nonneg t),tz]

theorem window (l : 11/2 ≤ t)
    (s0 : 0 ≤ s) (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (p : s ≤ cap t) (q : u ≤ limitHub t)
    (ty : y ≤ 2*(sizeAt t-s)+4*u) (tz : z ≤ 9*sizeAt t+5*(2*s))
    (w : |16*(t^2)^3*t*a - mainOdd (t^2) s y z| * t ≤ 162*(sizeAt t+3)) :
    -t^2-14/5 < t*a ∧ t*a < -t^2+t-1/2 := by
  have ht : 0 < t := by linarith only [l]
  have g : 0 < 16*t^7 := by positivity
  have b : mainOdd (t^2) 0 0 0 ≤ mainOdd (t^2) s y z := by
    unfold mainOdd
    linarith only [mul_nonneg (pow_nonneg ht.le 4) s0,
      mul_nonneg (sq_nonneg t) y0,z0]
  rw [← abs_of_pos ht,← abs_mul,abs_of_pos ht,abs_le] at w
  constructor
  · apply lt_of_mul_lt_mul_left _ g.le
    linarith only [low l,w.1,mul_le_mul_of_nonneg_left b ht.le]
  · apply lt_of_mul_lt_mul_left _ g.le
    linarith only [high l,w.2,mul_le_mul_of_nonneg_left (valid l p q ty tz) ht.le]

end EvenDegree
#print axioms EvenDegree.low
#print axioms EvenDegree.high
#print axioms EvenDegree.window
end Bounds552.Cubic
