import ErdosGraph3.LineLongDiag

/-!
# Growth of Gram moments at even times

If the ratio of the two-step moment to the diagonal is at
least c, every later ratio has the same lower bound. The proof
uses only a sum of squares and works even with zero masses.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

def rate (j : ℕ) :=
  C.a.J fun x y => C.energy (C.go j (B.tensor x y))

theorem rate_zero : B.rate 0 = B.diagSq := B.diagonal_tensor

theorem rate_one : B.rate 1 = B.M C.K := by
  rw [← B.tensor_form]
  exact C.a.jcongr fun x y => C.energy_two (B.tensor x y)

theorem rate_time {j k i : ℕ} (hw : W.Realizes k) (hi : 2*j = k+i) :
    B.rate j = B.M (C.carry i W.K) := by
  rw [← B.tensor_form]
  apply C.a.jcongr
  intro x y
  rw [← C.even,hi,C.carry_form hw]

theorem rate_step (j : ℕ) (c : ℝ) :
    2*c*B.rate (j+1) - c^2*B.rate j ≤ B.rate (j+2) := by
  have h := C.a.jmono fun x y => C.even_convex (B.tensor x y) j c
  rw [Law.jsub,Law.jleft,Law.jleft] at h
  exact h

theorem rate_ratio {c : ℝ} (hc : 0 ≤ c) (he : c*B.diagSq ≤ B.M C.K)
    (j : ℕ) : c*B.rate j ≤ B.rate (j+1) := by
  induction j with
  | zero => rw [B.rate_zero]; exact he.trans_eq B.rate_one.symm
  | succ j ih =>
    have h := mul_le_mul_of_nonneg_left ih hc
    linarith only [B.rate_step j c,h]

theorem rate_power {c : ℝ} (hc : 0 ≤ c) (he : c*B.diagSq ≤ B.M C.K)
    (j : ℕ) : c^j * B.diagSq ≤ B.rate j := by
  induction j with
  | zero => rw [pow_zero,one_mul,B.rate_zero]
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hc).trans (B.rate_ratio hc he j)

end Screen

#print axioms Screen.rate_time
#print axioms Screen.rate_step
#print axioms Screen.rate_power
end Bounds934
