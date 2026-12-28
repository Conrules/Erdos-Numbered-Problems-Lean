import ErdosGraph3.CubeShapeMidpoint
import Mathlib.Analysis.Convex.Slope

/-!
# Convexity of the limiting square density

A positive deviation from a chord could be doubled, by
midpoint convexity, while staying on the same segment. This
is impossible since the profile takes values in [0,1].
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Shape

open Bounds86.Dense

variable {p q a b : ℝ}

def deviation (p q a b : ℝ) :=
  profile (a*p + b*q) - (a*profile p + b*profile q)

theorem blend (hp : p ≤ 1) (hq : q ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b = 1) :
    a*p + b*q ≤ 1 := by
  linarith only [s,mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hq hb]

theorem double (hp : p ≤ 1) (hq : q ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b = 1) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = 1 ∧ 2*deviation p q a b ≤ deviation p q u v := by
  rcases le_total a b with h|h
  · have e : 2*a+(b-a) = 1 := by linarith
    refine ⟨2*a,b-a,by positivity,by linarith,e,?_⟩
    have w := midpoint (blend hp hq (by positivity) (sub_nonneg.mpr h) e) hq
    rw [show (2*a*p+(b-a)*q+q)/2 = a*p+b*q by linarith only [congrArg (· * q) s]] at w
    unfold deviation
    linarith only [w,congrArg (· * profile q) s]
  have e : a-b+2*b = 1 := by linarith
  refine ⟨a-b,2*b,by linarith,by positivity,e,?_⟩
  have w := midpoint (blend hp hq (sub_nonneg.mpr h) (by positivity) e) hp
  rw [show ((a-b)*p+2*b*q+p)/2 = a*p+b*q by linarith only [congrArg (· * p) s]] at w
  unfold deviation
  linarith only [w,congrArg (· * profile p) s]

theorem no_deviation (hp : p ≤ 1) (hq : q ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b = 1) :
    deviation p q a b ≤ 0 := by
  by_contra! h
  let δ := deviation p q a b
  have hd : 0 < δ := h
  have step (n : ℕ) : ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = 1 ∧
      ((n:ℝ)+1)*δ ≤ deviation p q u v := by
    induction n with
    | zero => exact ⟨a,b,ha,hb,s,by simp [δ]⟩
    | succ n ih =>
      obtain ⟨u,v,r,t,k,l⟩ := ih
      obtain ⟨c,d,f,g,z,w⟩ := Shape.double hp hq r t k
      refine ⟨c,d,f,g,z,?_⟩
      rw [Nat.cast_succ]
      linarith only [w,l,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd.le]
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  obtain ⟨u,v,r,t,k,l⟩ := step n
  unfold deviation at l
  linarith only [l,(div_lt_iff₀ hd).mp hn,hd,
    mul_nonneg r (profile_nn hp),mul_nonneg t (profile_nn hq),profile_unit (blend hp hq r t k)]

theorem convex : ConvexOn ℝ (Set.Iic 1) profile := by
  refine ⟨convex_Iic _,?_⟩
  intro p hp q hq a b ha hb s
  exact sub_nonpos.mp (no_deviation hp hq ha hb s)

end Shape

#print axioms Shape.double
#print axioms Shape.no_deviation
#print axioms Shape.convex
end Bounds86
