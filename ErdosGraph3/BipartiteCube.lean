import ErdosGraph3.BipartiteCentred

/-!
# Lower bound on a third moment

Let U be the centred remainder of the low block B. The
contribution of B to tr(X U²) is nonnegative, since X counts
edges. On the residual summand, tr(X (XP)²) = −s l − tr(E B).
The entry bound E ≥ −M gives tr(E B) ≥ −lr.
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
local notation "U" => middle L X P c

omit [DecidableEq V] in
theorem nn_trace_mul {A D : Matrix V V ℚ}
    (a : ∀ i j, 0 ≤ A i j) (b : ∀ i j, 0 ≤ D i j) : 0 ≤ (A*D).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (a _ _) (b _ _)

theorem trace_cut_right (X : Matrix V V ℚ) (L : Finset V) :
    (X * cut L (J V)).trace = (cut L X * cut L (J V)).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ L <;> by_cases hj : j ∈ L <;> simp [cut,hi,hj]

namespace Stage
variable (a : Stage X E P s d t r L)
include a

theorem residual_cube :
    (X*(W*W)).trace = -(s:ℚ)*l - (E*B).trace := by
  have v : X*W = (s:ℚ) • P - E := by
    rw [← mul_assoc,eq_sub_of_add_eq a.reg.square,sub_mul,add_mul,
      Matrix.smul_mul,Matrix.smul_mul,one_mul,a.reg.jp a.proj,smul_zero,add_zero,a.proj.right]
  have g : E*W = E*B := by rw [← a.pb,← mul_assoc,a.proj.right]
  rw [← mul_assoc,v,sub_mul,Matrix.smul_mul,a.pw,g,trace_sub,trace_smul,smul_eq_mul,a.tr]
  ring

theorem middle_cube (h : c*l = r)
    (pos : ∀ i j, 0 ≤ X i j) (short : ∀ i j, 0 ≤ E i j + M i j) :
    ((s:ℚ)-r)*l - r^3 ≤ (X * (U*U)).trace := by
  have nb : ∀ i j, 0 ≤ B i j := by
    intro i j
    simp only [cut,Matrix.of_apply]
    split
    · apply pos
    · exact le_rfl
  have nbb : ∀ i j, 0 ≤ (B*B) i j := by
    intro i j
    rw [Matrix.mul_apply]
    exact sum_nonneg fun _ _ => mul_nonneg (nb _ _) (nb _ _)
  have u : 0 ≤ (X*(B*B)).trace := nn_trace_mul pos nbb
  have v : 0 ≤ ((E+M)*B).trace := nn_trace_mul short nb
  rw [add_mul,trace_add,trace_mul_comm M B,a.rim.bm,trace_smul,smul_eq_mul,a.rim.mt] at v
  rw [a.middle_square h,mul_sub,mul_sub,trace_sub,trace_sub,a.residual_cube,Matrix.mul_smul,
    trace_smul,smul_eq_mul,trace_cut_right,a.rim.bm,trace_smul,smul_eq_mul,a.rim.mt]
  linarith only [u,v,congrArg (fun t => r^2*t) h]

end Stage
#print axioms Stage.middle_cube
end Bounds558.Trace
