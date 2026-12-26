import ErdosGraph3.StarAverage
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Vanishing trace from an invertible anticommuting matrix

An integral matrix that is nonsingular modulo two already
has nonzero determinant over the integers. The adjugate
suffices for the trace argument.
-/

noncomputable section
namespace Bounds552.Two
open Matrix
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {K E : ZMat V}

theorem regular_det (h : ∀ X : FMat V, X*red K = 0 → X = 0) : K.det ≠ 0 := by
  have a : Function.Injective (fun X : FMat V => X*red K) := by
    intro X Y e
    apply sub_eq_zero.mp
    apply h
    rw [sub_mul]
    exact sub_eq_zero.mpr e
  obtain ⟨X,hx⟩ := Finite.surjective_of_injective a 1
  change X*red K = 1 at hx
  have b := congrArg Matrix.det hx
  rw [det_mul,det_one] at b
  intro z
  have v : (red K).det = 0 := by
    rw [red,← RingHom.map_det,z,map_zero]
  rw [v,mul_zero] at b
  exact zero_ne_one b

theorem anti_trace (nz : K.det ≠ 0) (e : E*K+K*E = 0) : E.trace = 0 := by
  have z := congrArg (fun X : ZMat V => (X * K.adjugate).trace) e
  change ((E*K+K*E)*K.adjugate).trace = ((0 : ZMat V)*K.adjugate).trace at z
  rw [zero_mul,trace_zero,add_mul,trace_add,trace_mul_cycle K E K.adjugate,
    adjugate_mul,mul_assoc,mul_adjugate,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,trace_smul,smul_eq_mul] at z
  exact (mul_eq_zero.mp (show K.det*E.trace = 0 by omega)).resolve_left nz

theorem anti {R : Type} [Ring R] {B C Y : R} (u : Commute B C) (v : Commute Y C)
    (e : Commute Y (B*B*C)) :
    B*C*(B*Y-Y*B) + (B*Y-Y*B)*(B*C) = 0 := by
  have i : B*C*(B*Y) = B*B*C*Y := by rw [← mul_assoc,mul_assoc B C,u.symm.eq,← mul_assoc]
  have j : B*C*(Y*B) = B*Y*(B*C) := by
    rw [← mul_assoc,mul_assoc B C,v.symm.eq,← mul_assoc B, mul_assoc (B*Y),u.symm.eq]
  have k : Y*B*(B*C) = B*B*C*Y := by rw [← mul_assoc, mul_assoc Y, mul_assoc Y, e.eq]
  rw [mul_sub,sub_mul,i,j,k]
  abel

theorem anti_full {R : Type} [Ring R] {B C Y Q F : R} (u : Commute B C) (v : Commute Y C)
    (e : Commute Y (B*B*C)) (t : Commute F (B*C))
    (left : Q*C = 0) (right : C*Q = 0) :
    B*C*((B*Y-Y*B)*F + Q) + ((B*Y-Y*B)*F + Q)*(B*C) = 0 := by
  let X := B*Y-Y*B
  have i : B*C*Q = 0 := by rw [mul_assoc,right,mul_zero]
  have j : Q*(B*C) = 0 := by rw [u.eq,← mul_assoc,left,zero_mul]
  change B*C*(X*F+Q) + (X*F+Q)*(B*C) = 0
  rw [mul_add,add_mul,i,j,add_zero,add_zero,mul_assoc X,t.eq,
    ← mul_assoc X,← mul_assoc (B*C),← add_mul,show B*C*X+X*(B*C) = 0 from anti u v e,zero_mul]

#print axioms anti_trace
#print axioms anti_full
end Bounds552.Two
