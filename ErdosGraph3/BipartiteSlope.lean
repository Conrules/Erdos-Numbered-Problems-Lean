import ErdosGraph3.BipartiteEnergy

/-!
# A second slope bound and a cubic envelope

Put Y = XP + aP. We can control tr(XY²) either on the entire
residual space, or using the Frobenius norm of Y. The latter
estimate is useful at the first few possible integral ranks.
-/

noncomputable section
namespace Bounds558.Trace
open Matrix Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
  {E X P : Matrix V V ℚ}
  {s : ℕ} {d t r c : ℚ} {L : Finset V}

local notation "B" => cut L X
local notation "M" => cut L (J V)
local notation "W" => X*P
local notation "l" => (#L:ℚ)

omit [DecidableEq V] in
theorem fourth_bound {Y : Matrix V V ℚ} (sy : Yᵀ = Y) :
    (Y*Y*(Y*Y)).trace ≤ (Y*Y).trace^2 := by
  have ss : (Y*Y)ᵀ = Y*Y := by rw [transpose_mul,sy]
  rw [sum_sq ss,sum_sq sy,sq (∑ i, ∑ j, Y i j ^ 2),Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h : (Y*Y) i j = ∑ k, Y i k * Y j k := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun k _ => congrArg (Y i k * ·)
      (congrArg (fun A : Matrix V V ℚ => A j k) sy)
  rw [h]
  exact sum_mul_sq_le_sq_mul_sq _ (Y i) (Y j)

omit [DecidableEq V] in
theorem small_cube {Y : Matrix V V ℚ} {u : ℚ}
    (sy : Yᵀ = Y) (hu : 0 < u) (e : (Y*Y).trace ≤ u^2) :
    (Y*(Y*Y)).trace ≤ u*(Y*Y).trace := by
  have a := matrix_length (Y*Y - u • Y)
  have h := matrix_length Y
  rw [sy] at h
  simp only [transpose_sub,transpose_smul,transpose_mul,sy,sub_mul,mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,mul_assoc Y Y Y,trace_sub,trace_smul,smul_eq_mul] at a
  apply le_of_mul_le_mul_left _ hu
  linarith only [a,fourth_bound sy,mul_le_mul_of_nonneg_right e h]

def admissible_slope (s n p a v : ℚ) : Prop :=
  (0 < v ∧ s+n ≤ v^2) ∨ (0 < v+a ∧ (s+a^2)*p - 2*a*n ≤ (v+a)^2)

namespace Stage
variable (g : Stage X E P s d t r L)
include g

theorem residual_bound {a v : ℚ}
    (short : ∀ i j, 0 ≤ E i j + M i j)
    (test : admissible_slope s l P.trace a v) :
    (X*(W*W)).trace ≤ (((s:ℚ)+a^2)*v-2*a*s)*P.trace - (2*a*v-a^2)*l := by
  let Y := W + a • P
  have sy : Yᵀ = Y := by rw [show Y = W + a • P from rfl,transpose_add,
    transpose_smul,g.symW,g.proj.symmetric]
  have py : P*Y = Y := by unfold Y; rw [mul_add,g.pw,Matrix.mul_smul,g.proj.proj]
  have wp : W*P = W := by rw [mul_assoc,g.proj.proj]
  have h : Y*Y = W*W + a • W + (a • W + a • a • P) := by
    unfold Y
    rw [add_mul,mul_add,mul_add,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_mul,Matrix.mul_smul,wp,g.pw,g.proj.proj]
  have n : (Y*Y).trace = ((s:ℚ)+a^2)*P.trace-2*a*l := by
    simp only [h,trace_add,trace_smul,smul_eq_mul,g.tr,g.reg.norm g.proj]
    ring
  have q : (X*(Y*Y)).trace ≤ v*(Y*Y).trace := by
    rcases test with z|z
    · exact g.residual_slope sy py short z.1 z.2
    have f := small_cube sy z.1 (n.le.trans z.2)
    have u : Y*(Y*Y) = X*(Y*Y) + a • (Y*Y) := by
      conv_lhs => lhs; unfold Y
      rw [add_mul,Matrix.smul_mul,mul_assoc X P,← mul_assoc P Y,py]
    rw [u,trace_add,trace_smul,smul_eq_mul] at f
    linarith only [f]
  have xx : X*W = W*W := by rw [mul_assoc X P W,g.pw]
  rw [n,h] at q
  simp only [mul_add,Matrix.mul_smul,xx,trace_add,trace_smul,smul_eq_mul,
    g.tr,g.reg.norm g.proj] at q
  linarith only [q]

end Stage
#print axioms Stage.residual_bound
end Bounds558.Trace
