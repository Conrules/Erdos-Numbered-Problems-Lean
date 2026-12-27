import ErdosGraph3.BipartiteDecomposition

/-!
# Removing two invariant summands from the low block

For a low block B of size l and valency r, write
U = B − XP − (r/l)M, where M is the all-ones matrix on the
block. Its columns avoid the residual and the constant space.
Thus X²U = sU, and tr(U²) = s(r−tr P).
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

def middle (L : Finset V) (X P : Matrix V V ℚ) (c : ℚ) :=
  cut L X - X*P - c • cut L (J V)

local notation "U" => middle L X P c

namespace Stage
variable (a : Stage X E P s d t r L)
include a

theorem wb : W * B = W * W := by
  have v := congrArg Matrix.transpose a.bw
  rwa [transpose_mul B W,transpose_mul W W,a.symW,a.rim.bs] at v

theorem rm : (B-W)*M = r • M := by rw [sub_mul,a.rim.bm,a.wm,sub_zero]

theorem mr : M*(B-W) = r • M := by
  have v := congrArg Matrix.transpose a.rm
  rwa [transpose_mul,a.symR,a.rim.ms,transpose_smul,a.rim.ms] at v

theorem symMiddle (c : ℚ) : (middle L X P c)ᵀ = middle L X P c := by
  rw [middle,transpose_sub,a.symR,transpose_smul,a.rim.ms]

theorem middle_square (h : c*l = r) : U*U = B*B - W*W - (r*c) • M := by
  have m : U*M = 0 := by
    rw [middle,sub_mul,a.rm,Matrix.smul_mul,a.rim.mm,smul_smul,h,sub_self]
  have v : (B-W)*(B-W) = B*B-W*W := by
    rw [sub_mul,mul_sub,mul_sub,a.bw,a.wb,sub_self,sub_zero]
  calc
    _ = U*(B-W) := by
      conv_lhs => rhs; rw [middle]
      rw [mul_sub,Matrix.mul_smul,m,smul_zero,sub_zero]
    _ = _ := by rw [middle,sub_mul,v,Matrix.smul_mul,a.mr,smul_smul,mul_comm c r]

theorem middle_norm (h : c*l = r) : (U*U).trace = (s:ℚ)*(r-P.trace) := by
  rw [a.middle_square h,trace_sub,trace_sub,a.rim.norm,a.reg.norm a.proj,
    trace_smul,smul_eq_mul,a.rim.mt,mul_assoc r c,h,a.gap]
  ring

theorem middle_action (h : c*l = r) : X*X*U = (s:ℚ) • U := by
  have eu : E*U = 0 := by
    apply swap_zero (a.symMiddle c) a.reg.symmetric
    rw [middle,sub_mul,sub_mul,Matrix.smul_mul,a.rim.annihilate,a.rim.localize,
      mul_assoc,a.proj.left,sub_self,smul_zero,sub_zero]
  have ju : J V * U = 0 := by
    apply clean_sum a.present
    · rw [middle,mul_sub,mul_sub,keep_cut,a.dw,Matrix.mul_smul,keep_cut]
    apply swap_zero (a.symMiddle c) a.rim.ms
    rw [middle,sub_mul,a.rm,Matrix.smul_mul,a.rim.mm,smul_smul,h,sub_self]
  rw [eq_sub_of_add_eq a.reg.square,sub_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul,
    one_mul,ju,eu,smul_zero,add_zero,sub_zero]

end Stage
#print axioms Stage.middle_action
#print axioms Stage.middle_norm
end Bounds558.Trace
