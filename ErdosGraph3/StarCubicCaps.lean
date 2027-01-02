import ErdosGraph3.StarCubicOddTest

/-!
# Explicit bounds for the two exceptional sets

For the hubs, first use a coarse bound and then apply
the incidence inequality at u=√m+6. Its two quadratic
constraints exclude the upper branch.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace EvenDegree

variable {s u t : ℝ}

def cap (t : ℝ) := t^3+t^2-2*t+6
def limitHub (t : ℝ) := t^3+5*t^2
def opposite (t : ℝ) := 2*(t+6)*(t^2+1)-limitHub t
def sizeAt (t : ℝ) := (t^2+1)*t^2+4

theorem heavy_cap (l : 11/2 ≤ t)
    (b : (t^2-1)^2*s ≤ (sizeAt t-s)*(s+t^2-6)) :
    s ≤ cap t := by
  have a : 0 < (t^2-1)^2*cap t-(sizeAt t-cap t)*(cap t+t^2-6) := by
    obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le l
    unfold cap sizeAt
    ring_nf
    positivity
  have e : 0 < (t^2-1)^2-sizeAt t+2*cap t+t^2-6 := by
    obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le l
    unfold cap sizeAt
    ring_nf
    positivity
  by_contra! w
  linarith only [a,b,mul_pos (sub_pos.mpr w) e,sq_nonneg (s-cap t)]

theorem hub_cap (l : 11/2 ≤ t)
    (b : (t^2+1-6)^2*u ≤ (sizeAt t-u)*(u+t^2))
    (c : 2*(t+6)*u*(t^2+1) + (t+6-6)^2*u ≤ u*(u+t^2)+(t+6)^2*sizeAt t) :
    u ≤ limitHub t := by
  have a : 0 < (t^2+1-6)^2*opposite t-(sizeAt t-opposite t)*(opposite t+t^2) := by
    obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le l
    unfold opposite limitHub sizeAt
    ring_nf
    positivity
  have e : 0 < (t^2+1-6)^2-sizeAt t+2*opposite t+t^2 := by
    obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le l
    unfold opposite limitHub sizeAt
    ring_nf
    positivity
  have w : u ≤ opposite t := by
    by_contra! g
    linarith only [a,b,mul_pos (sub_pos.mpr g) e,sq_nonneg (u-opposite t)]
  have p : 0 < 2*(t+6)*(t^2+1)*limitHub t-limitHub t^2-(t+6)^2*sizeAt t := by
    obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le l
    unfold limitHub sizeAt
    ring_nf
    positivity
  by_contra! v
  unfold opposite at w
  linarith only [p,c,mul_nonneg (sub_nonneg.mpr w) (sub_nonneg.mpr v.le)]

end EvenDegree
#print axioms EvenDegree.heavy_cap
#print axioms EvenDegree.hub_cap
end Bounds552.Cubic
