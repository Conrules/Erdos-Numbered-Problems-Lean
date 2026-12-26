import ErdosGraph3.BipartiteMask

/-!
# Removing the residual image inside the low block

For the projection P onto the residual image let D be
the low-coordinate projection. On the remaining summand
the projection is D-P and the adjacency operator is B-XP.
Here B is X restricted to that block.
-/

noncomputable section
namespace Bounds558.Trace
open Matrix Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  {E X P Q : Matrix V V ℚ}
variable {s : ℕ} {d t l : ℚ} {D B W : Matrix V V ℚ}
variable {r : ℚ} {M : Matrix V V ℚ}
variable {L T : Finset V} {g : ℚ} {Y Z : Matrix V V ℚ}

local notation "CL" => cut L X
local notation "ML" => cut L (J V)
local notation "DL" => keep L

structure Stage (X E P : Matrix V V ℚ) (s : ℕ) (d t r : ℚ) (L : Finset V) : Prop where
  reg : Regular X E s d t
  rim : Rim X E (cut L X) (cut L (J V)) (#L : ℚ) r
  block : keep L * E = E
  proj : Projector E P
  tr : (X*P).trace = -(#L : ℚ)
  gap : (#L : ℚ) = s+r
  present : 0 < #L

variable (a : Stage X E P s d t r L)

namespace Stage

include a

theorem symW : (X*P)ᵀ = X*P := by
  rw [transpose_mul,a.reg.symm,a.proj.symmetric,a.reg.xp a.proj]

theorem dp : DL * P = P := by
  obtain ⟨Y,y⟩ := a.proj.through
  rw [y,← mul_assoc,a.block]

theorem bp : CL * P = X*P := by
  obtain ⟨Y,y⟩ := a.proj.through
  rw [y,← mul_assoc,a.rim.localize,mul_assoc]

theorem pb : P * CL = X*P := by
  have u := congrArg Matrix.transpose a.bp
  rwa [transpose_mul CL P,a.symW,a.rim.bs,a.proj.symmetric] at u

theorem dw : DL * (X*P) = X*P := by
  rw [a.reg.xp a.proj,← mul_assoc,a.dp]

theorem pw : P * (X*P) = X*P := by
  rw [← mul_assoc,← a.reg.xp a.proj,mul_assoc,a.proj.proj]

theorem bw : CL * (X*P) = X*P*(X*P) := by
  calc
    _ = CL * (P*(X*P)) := by rw [a.pw]
    _ = _ := by rw [← mul_assoc,a.bp]

theorem mp : ML * P = 0 := a.proj.vanish a.rim.annihilate

theorem pm : P * ML = 0 := swap_zero a.rim.ms a.proj.symmetric a.mp

theorem wm : X*P*ML = 0 := by rw [mul_assoc,a.pm,mul_zero]

theorem symR : (CL - X*P)ᵀ = CL - X*P := by rw [transpose_sub,a.symW,a.rim.bs]

theorem symD : (DL - P)ᵀ = DL - P := by rw [transpose_sub,keep_symm,a.proj.symmetric]

theorem dr : (DL - P)*(CL - X*P) = CL - X*P := by
  rw [sub_mul,mul_sub,mul_sub,keep_cut,a.dw,a.pb,a.pw,sub_self,sub_zero]

theorem dd : (DL - P)*(DL - P) = DL - P := by
  have pd := swap_l (keep_symm L) a.proj.symmetric a.dp
  rw [sub_mul,mul_sub,mul_sub,keep_id,a.dp,pd,a.proj.proj,sub_self,sub_zero]

theorem normR : ((CL-X*P)*(CL-X*P)).trace =
    (#L:ℚ) * r - (s:ℚ)*P.trace := by
  have wb : X*P*CL = X*P*(X*P) := by
    have f := congrArg Matrix.transpose a.bw
    rwa [transpose_mul CL (X*P),transpose_mul (X*P) (X*P),a.symW,a.rim.bs] at f
  rw [sub_mul,mul_sub,mul_sub,a.bw,wb,sub_self,sub_zero,trace_sub,a.rim.norm,a.reg.norm a.proj]

theorem traceR : (CL-X*P).trace = #L := by
  rw [trace_sub,a.rim.bt,a.tr,zero_sub,neg_neg]

end Stage

#print axioms Stage.normR
end Bounds558.Trace
