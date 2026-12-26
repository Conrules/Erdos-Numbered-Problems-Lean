import ErdosGraph3.BipartiteDecomposition

/-!
# A centered operator for the second moment on a rectangle

On the low block L of size l put Y = (B - XP) - (D - P).
Subtract its constant part by writing Z = lY - (r-1)M.
It has zero sums, it is killed by E, and

    tr(Z^2) = l^2 (s+1) (r-1-rank P).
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

def peel (X P : Matrix V V ℚ) (L : Finset V) :=
  (cut L X - X*P) - (keep L - P)

def centered (X P : Matrix V V ℚ) (L : Finset V) (r : ℚ) :=
  (#L:ℚ) • peel X P L - (r-1) • cut L (J V)

local notation "YL" => peel X P L
local notation "ZL" => centered X P L r
variable (a : Stage X E P s d t r L)
namespace Stage
include a

theorem symY : YLᵀ = YL := by rw [peel,transpose_sub,a.symR,a.symD]

theorem symZ : ZLᵀ = ZL := by
  rw [centered,transpose_sub,transpose_smul,transpose_smul,a.symY,a.rim.ms]

theorem lowZ : DL*ZL = ZL := by
  rw [centered,mul_sub,Matrix.mul_smul,Matrix.mul_smul,peel,mul_sub,mul_sub,mul_sub,
    keep_cut,keep_cut,a.dw,keep_id,a.dp]

theorem ym : YL*ML = (r-1) • ML := by
  rw [peel,sub_mul,sub_mul,sub_mul,a.rim.bm,a.wm,keep_cut,a.pm,sub_zero,sub_zero,sub_smul,one_smul]

theorem mz : ML*ZL = 0 := by
  have z : ZL*ML = 0 := by
    rw [centered,sub_mul,Matrix.smul_mul,Matrix.smul_mul,a.ym,a.rim.mm,smul_comm,sub_self]
  exact swap_zero a.symZ a.rim.ms z

theorem jz : J V * ZL = 0 := clean_sum a.present a.lowZ a.mz

theorem ez : E*ZL = 0 := by
  have z : ZL*E = 0 := by
    rw [centered,sub_mul,Matrix.smul_mul,Matrix.smul_mul,peel,sub_mul,sub_mul,sub_mul,
      a.rim.localize,mul_assoc X P,a.proj.left,a.block,a.rim.annihilate,
      sub_self,sub_self,sub_self,smul_zero,smul_zero,sub_zero]
  exact swap_zero a.symZ a.reg.symmetric z

theorem twice : X*X*ZL = (s:ℚ) • ZL := by
  rw [eq_sub_of_add_eq a.reg.square,sub_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul,
    a.ez,a.jz,one_mul,smul_zero,sub_zero,add_zero]

theorem normY : (YL*YL).trace = (#L:ℚ)*(r-1) - ((s:ℚ)+1)*P.trace := by
  have v : (CL-X*P)*(DL-P) = CL-X*P := swap_l a.symD a.symR a.dr
  rw [peel,sub_mul,mul_sub (CL-X*P) _ (DL-P),mul_sub (DL-P) _ (DL-P),v,a.dr,a.dd,trace_sub,trace_sub,a.normR,
    a.traceR,trace_sub,a.traceR,trace_sub,keep_trace]
  ring

theorem normZ : (ZL*ZL).trace =
    (#L:ℚ)^2 * ((s:ℚ)+1) * (r-1-P.trace) := by
  have v : ML*YL = (r-1) • ML := by
    have u := congrArg Matrix.transpose a.ym
    rwa [transpose_mul,a.symY,a.rim.ms,transpose_smul,a.rim.ms] at u
  rw [centered]
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,a.ym,v,a.rim.mm,trace_sub,
    trace_smul,smul_eq_mul,a.normY,a.rim.mt]
  rw [a.gap]
  ring

theorem energy : ∑ i, ∑ j, ((X*ZL) i j)^2 =
    (s:ℚ) * ((#L:ℚ)^2 * ((s:ℚ)+1) * (r-1-P.trace)) := by
  have tr : ((X*ZL)ᵀ*(X*ZL)).trace = ∑ i, ∑ j, ((X*ZL) i j)^2 := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,transpose_apply]
    rw [sum_comm]
    simp only [sq]
  rw [← tr,transpose_mul,a.reg.symm,a.symZ,mul_assoc,← mul_assoc X X,
    a.twice,Matrix.mul_smul,trace_smul,smul_eq_mul,a.normZ]

end Stage
#print axioms Stage.energy
end Bounds558.Trace
