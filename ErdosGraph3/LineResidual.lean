import ErdosGraph3.LineLongDiag

/-!
# Transport of the one-step error

Write the deviation of a transported column from the power of
-1/2 times that column as the transported one-step residual
minus half of the preceding deviation. Its mean square stays
bounded by four times the original mean square.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

def remainder (k : ℕ) (x y : V) := C.carry k B.F x y - (-1/2)^k*B.F x y

theorem remainder_step (k : ℕ) (x y : V) :
    B.remainder (k+1) x y =
      C.carry k B.err x y - (1/2)*B.remainder k x y := by
  have h := congrArg (fun f => C.go k f x) (funext fun z =>
    show B.err z y = C.move B.F z y + (1/2)*B.F z y by rw [B.err_eq]; ring)
  rw [C.go_plus,C.go_scale] at h
  unfold remainder
  rw [C.carry_more,pow_succ]
  unfold Chain.carry
  linarith only [h]

theorem remainder_sq (k : ℕ) :
    C.a.J (fun x y => B.remainder k x y ^ 2) ≤ 36*gap r := by
  induction k with
  | zero =>
    simp only [remainder,C.carry_zero,pow_zero,one_mul,sub_self,Law.jconst]
    linarith only [B.budget_nn]
  | succ k ih =>
    have e (x y : V) : B.remainder (k+1) x y ^ 2 ≤
        2*C.carry k B.err x y ^ 2 + (1/2)*B.remainder k x y ^ 2 := by
      rw [B.remainder_step]
      linarith only [sq_nonneg (C.carry k B.err x y + (1/2)*B.remainder k x y)]
    have h := C.a.jmono e
    rw [Law.jadd,Law.jleft,Law.jleft] at h
    have n := (C.carry_square k B.err).trans B.mse_gap
    linarith only [h,n,ih]

theorem centre_total :
    C.a.J (fun x y => B.F x y ^ 2) = 1+3*B.s := by
  rw [C.a.jcongr B.centre_sq,Law.jadd,Law.jconst,Law.jleft,s]

theorem centre_upper (hr : r ≤ 17/50) :
    C.a.J (fun x y => B.F x y ^ 2) ≤ 101/50 := by
  rw [B.centre_total]
  linarith only [B.δ_lo,B.δ_eq,hr]

end Screen

#print axioms Screen.remainder_step
#print axioms Screen.remainder_sq
#print axioms Screen.centre_upper
end Bounds934
