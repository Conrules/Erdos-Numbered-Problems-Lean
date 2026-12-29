import ErdosGraph3.CubeSecantBand

/-!
# The first four secants below density three quarters

A rational tangent to the polynomial 2x²+(116/25)x³
dominates the relevant chord on each of four intervals.
Only the displayed rational constants enter the check.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Secant

open Bounds86.Chroma Bounds86.Shape Bounds86.Mosaic

variable {h n r : ℕ} {s x y z a b u v : ℝ}

def poly (x : ℝ) := 2*x^2+(116/25)*x^3

theorem tangent (p : 0 ≤ x) (t : 0 ≤ a) :
    (4*a+3*(116/25)*a^2)*x - (2*a^2+2*(116/25)*a^3) ≤ poly x := by
  unfold poly
  linarith only [mul_nonneg (sq_nonneg (x-a))
    (show 0 ≤ 2+(116/25)*(x+2*a) by positivity)]

theorem rational (p : 0 < x) (hh : h+1 ≤ 4^1)
    (l : knot 2 (2^2+h+1) ≤ x) (u : x ≤ knot 2 (2^2+h)) :
    curve 2 x + (2+3/2)*(x-knot 2 (2^2+h+1))*(knot 2 (2^2+h)-x) ≤ poly x := by
  have b : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  rcases b with rfl|rfl|rfl|rfl
  all_goals norm_num [curve,knot] at l u ⊢
  · linarith only [l,u,tangent p.le (by norm_num : (0:ℝ) ≤ 21/100)]
  · linarith only [l,u,tangent p.le (by norm_num : (0:ℝ) ≤ 5/28)]
  · linarith only [l,u,tangent p.le (by norm_num : (0:ℝ) ≤ 7/45)]
  · linarith only [l,u,tangent p.le (by norm_num : (0:ℝ) ≤ 11/80)]

theorem first (p : 1/8 < x) (w : x ≤ 1/4) : profile (1/2+x) ≤ poly x := by
  have t : 0 < x := by linarith
  have e : (2:ℝ) = 2^1 := by norm_num
  obtain ⟨h,a,l,u⟩ := neighbors t e (by linarith) (by linarith)
  have k : knot 2 (2^2+(h:ℝ)) ≤ 1/2 := by
    unfold knot
    rw [div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) h]
  have z := upper e a
  rw [Nat.cast_add,Nat.cast_one,← add_assoc] at z
  exact (chord l u k z (upper e (show h ≤ 4^1 by omega))).trans (rational t a l u)

end Secant

#print axioms Secant.tangent
#print axioms Secant.rational
#print axioms Secant.first
end Bounds86
