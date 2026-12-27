import ErdosGraph3.BipartiteBand

/-!
# A bound on the residual spectrum

The matrix T = E + M is entrywise nonnegative with row sums at
most l. Thus tr(TY²) ≥ −l tr(Y²) for any symmetric Y. On the
residual space M vanishes, so X² = sI − E costs at most s+l.
The estimates are expressed over the rationals without eigenvectors.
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
theorem negative_energy {T Y : Matrix V V ℚ} {u : ℚ}
    (sy : Yᵀ = Y) (st : Tᵀ = T) (nonneg : ∀ i j, 0 ≤ T i j)
    (row : ∀ i, ∑ j, T i j ≤ u) :
    -u * (Y*Y).trace ≤ (T*(Y*Y)).trace := by
  have e (i j : V) : Y j i = Y i j := congrArg (fun A : Matrix V V ℚ => A i j) sy
  have k (i j : V) : T j i = T i j := congrArg (fun A : Matrix V V ℚ => A i j) st
  let D := Y*Y
  have g (i j : V) : 0 ≤ D i i + D j j + 2*D j i := by
    unfold D
    rw [Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_nonneg fun z _ => ?_
    rw [e i z,e j z]
    nlinarith [sq_nonneg (Y i z + Y j z)]
  have a (i : V) : 0 ≤ D i i := by linarith only [g i i]
  have h : (∑ i, ∑ j, T i j * D i i) ≤ u * D.trace := by
    simp only [Matrix.trace,Matrix.diag_apply,Finset.mul_sum,← Finset.sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (row i) (a i)
  have b : (∑ i, ∑ j, T i j * D j j) = ∑ i, ∑ j, T i j * D i i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [k i j]
  have w : 0 ≤ ∑ i, ∑ j, T i j * (D i i + D j j + 2*D j i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (nonneg i j) (g i j)
  have f (i j : V) : T i j * (2*D j i) = 2*(T i j * D j i) := by ring
  simp only [mul_add,f,sum_add_distrib,← Finset.mul_sum,b] at w
  have z : (T*D).trace = ∑ i, ∑ j, T i j * D j i := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  change -u*D.trace ≤ (T*D).trace
  rw [z]
  linarith only [h,w]

namespace Stage
variable (a : Stage X E P s d t r L)
include a

theorem residual_energy {Y : Matrix V V ℚ} (sy : Yᵀ = Y) (py : P*Y = Y)
    (short : ∀ i j, 0 ≤ E i j + M i j) :
    (Yᵀ * (X*X*Y)).trace ≤ ((s:ℚ)+l) * (Y*Y).trace := by
  have row (i : V) : ∑ j, (E + M) i j ≤ l := by
    simp only [Matrix.add_apply,sum_add_distrib,a.reg.vanish,zero_add]
    by_cases hi : i ∈ L
    · have f : univ.filter (fun j => j ∈ L) = L := by ext; simp
      simp only [cut,Matrix.of_apply,hi,true_and,J_entry,← sum_filter,f,sum_const,
        nsmul_eq_mul,mul_one,le_refl]
    simp [cut,hi]
  have z := negative_energy sy (show (E+M)ᵀ = E+M by
    rw [transpose_add,a.reg.symmetric,a.rim.ms]) short row
  have my : M * Y = 0 := by rw [← py,← mul_assoc,a.mp,zero_mul]
  have jy : J V * Y = 0 := by rw [← py,← mul_assoc,a.reg.jp a.proj,zero_mul]
  rw [add_mul,← mul_assoc M Y,my,zero_mul,add_zero] at z
  rw [sy,trace_mul_comm,mul_assoc (X*X),eq_sub_of_add_eq a.reg.square,sub_mul,
    add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,← mul_assoc (J V) Y,jy,
    zero_mul,smul_zero,add_zero,trace_sub,trace_smul,smul_eq_mul]
  linarith only [z]

theorem residual_slope {Y : Matrix V V ℚ} {v : ℚ}
    (sy : Yᵀ = Y) (py : P*Y = Y)
    (short : ∀ i j, 0 ≤ E i j + M i j)
    (pv : 0 < v) (hv : (s:ℚ)+l ≤ v^2) :
    (X*(Y*Y)).trace ≤ v*(Y*Y).trace := by
  have f : (X*Y)ᵀ * (X*Y) = Yᵀ*(X*X*Y) := by
    rw [transpose_mul,a.reg.symm,mul_assoc,← mul_assoc X X]
  have z : (X*Y)ᵀ * Y = Y * (X*Y) := by rw [transpose_mul,a.reg.symm,sy,mul_assoc]
  have c : (Y*(X*Y)).trace = (X*(Y*Y)).trace := by rw [trace_mul_comm,mul_assoc]
  have h := matrix_length (X*Y - v • Y)
  simp only [transpose_sub,transpose_smul,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    f,z,sy,trace_sub,trace_smul,smul_eq_mul,c] at h
  have d := a.residual_energy sy py short
  rw [sy] at d
  have n := matrix_length Y
  rw [sy] at n
  apply le_of_mul_le_mul_left _ pv
  linarith only [d,h,mul_le_mul_of_nonneg_right hv n]

end Stage
#print axioms Stage.residual_slope
end Bounds558.Trace
