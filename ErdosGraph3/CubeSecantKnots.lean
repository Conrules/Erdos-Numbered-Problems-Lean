import ErdosGraph3.CubeMosaicExact

/-!
# A mesh of quadratic upper bounds

Use signed degree 2s in dimension 2(s²+h) for s = 2ʳ and
0 ≤ h ≤ s². In terms of the density excess x = s/(2(s²+h))
the upper bound is (2+3/s)x²−x/(2s²).
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Secant

open Bounds86.Chroma Bounds86.Shape Bounds86.Mosaic

variable {h n r : ℕ} {s x y z a b u v : ℝ}

def knot (s a : ℝ) := s / (2*a)
def curve (s x : ℝ) := (2+3/s)*x^2-x/(2*s^2)

theorem test_instance (hn : 0 < n) (w : Instance n b u) (t : 2*x*n = b) :
    2*profile (1/2+x)*(n:ℝ)^2 ≤ b^2+u := by
  obtain ⟨f,r,g,a,d⟩ := w
  have k := constant_mean _ g
  rw [mean_height] at k
  have j := Shape.test hn r (show (1/2+x)*n ≤ mass f by linarith only [t,k])
  linarith only [j,a,d]

theorem algebra (hs : 0 < s) (ha : 0 < a) :
    2*curve s (knot s a)*(2*a)^2 = (s*2)^2+(4*s^2-2*(a-s^2))/s := by
  rw [curve,knot]
  field_simp
  ring

theorem upper (hs : s = 2^r) (hh : h ≤ 4^r) :
    profile (1/2+knot s (s^2+h)) ≤ curve s (knot s (s^2+h)) := by
  have p : 0 < s := hs.symm ▸ (by positivity : (0:ℝ) < 2^r)
  have z := Mosaic.construct (k := 2) (d := 1) (r := r) (h := h)
    (by decide) (by decide) (by simpa using hh)
  have q : (4:ℝ)^r = s^2 := by rw [hs,Envelope.scale]
  have t : ((4^r*2+2*h:ℕ):ℝ) = 2*(s^2+h) := by push_cast; rw [q]; ring
  have e : gap r 2 1 h = (4*s^2-2*(s^2+(h:ℝ)-s^2))/s := by
    simp [gap,Mosaic.cost,Nat.mod_one,q,← hs]
    ring
  have a := test_instance (x := knot s (s^2+h)) (by positivity) z (by
    rw [t,← hs,knot]
    push_cast
    field_simp)
  rw [t,e,← hs, Nat.cast_ofNat,← algebra p (by positivity)] at a
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp ((mul_le_mul_iff_left₀
    (by positivity : (0:ℝ) < (2*(s^2+h))^2)).mp a)

end Secant

#print axioms Secant.test_instance
#print axioms Secant.algebra
#print axioms Secant.upper
end Bounds86
