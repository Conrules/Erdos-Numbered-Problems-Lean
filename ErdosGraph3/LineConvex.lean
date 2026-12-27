import ErdosGraph3.LineEnergy

/-!
# Convexity after scaling the even moments

For any scale c the expression M(j+2) - 2c M(j+1) + c² M(j)
is a nonnegative square. We use M(j) for the energy after j
steps, or equivalently the moment at time 2j.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Chain
variable {V : Type*} [Fintype V] (C : Chain V)

theorem twice_dot (g : V → ℝ) :
    C.dot g (C.act (C.act g)) = C.energy (C.act g) := by
  rw [C.reverse,C.dot_self]

theorem ratio_step (g : V → ℝ) (c : ℝ) :
    2*c*C.energy (C.act g) - c^2*C.energy g ≤ C.energy (C.act (C.act g)) := by
  rw [← C.twice_dot,energy,energy,dot]
  rw [← Law.left,← Law.left,← Law.sub]
  apply C.a.mono
  intro x
  linarith only [sq_nonneg (C.act (C.act g) x - c*g x)]

theorem even_convex (g : V → ℝ) (j : ℕ) (c : ℝ) :
    2*c*C.energy (C.go (j+1) g) - c^2*C.energy (C.go j g) ≤
      C.energy (C.go (j+2) g) :=
  C.ratio_step (C.go j g) c

def gain (g : V → ℝ) := C.ray g - (1/2)*C.energy g

theorem first_slope (g : V → ℝ) :
    4*C.gain g ≤ 4*C.energy (C.act g) - C.energy g := by
  have h := (C.energy_nn _).trans_eq (C.shifted g (1/2))
  unfold gain
  linarith only [h]

theorem slope (g : V → ℝ) (j : ℕ) :
    4*C.gain g ≤ 4^(j+1)*C.energy (C.go (j+1) g) - 4^j*C.energy (C.go j g) := by
  induction j with
  | zero =>
    rw [pow_succ,pow_zero,one_mul,one_mul,go_next,go_zero]
    exact C.first_slope g
  | succ j ih =>
    have h := mul_le_mul_of_nonneg_left (C.even_convex g j (1/4))
      (show (0:ℝ) ≤ 4^j by positivity)
    rw [pow_succ] at ih
    rw [pow_succ,pow_succ,show j+1+1 = j+2 from rfl]
    linarith only [h,ih]

theorem slope_sum (g : V → ℝ) (j : ℕ) :
    C.energy g + 4*j*C.gain g ≤ 4^j*C.energy (C.go j g) := by
  induction j with
  | zero => simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero,pow_zero,one_mul,go_zero,le_refl]
  | succ j ih =>
    rw [Nat.cast_succ]
    linarith only [C.slope g j,ih]

end Chain

#print axioms Chain.ratio_step
#print axioms Chain.even_convex
#print axioms Chain.slope_sum
end Bounds934
