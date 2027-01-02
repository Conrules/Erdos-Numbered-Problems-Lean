import ErdosGraph3.StarCubicCell

/-!
# The projection on the functions constant on each component

The projection fixes constant columns and kills their
orthogonal complement. Its image is the eigenspace at three
for the cubic defect matrix.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y z : V}

variable {B : Matrix V V ℝ}

lemma filter_cell (s : Finset V) : univ.filter (· ∈ s) = s := by ext; simp

lemma average (g : ∀ x y z, z ∈ cell G x → B z y = B x y) : E G * B = B := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [entry,ite_mul,zero_mul,← sum_filter,filter_cell]
  rw [← mul_sum,sum_congr rfl (fun z hz => g x y z hz),sum_const,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (cell_pos G x).ne' _

lemma E_sq (G : SimpleGraph V) : E G * E G = E G :=
  average fun _ _ _ u => by rw [entry,entry,same u]

lemma E_J (G : SimpleGraph V) : E G * J V = J V :=
  average fun _ _ _ _ => rfl

lemma J_E (G : SimpleGraph V) : J V * E G = J V := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [column,J,Matrix.of_apply,one_mul,← sum_filter,filter_cell,
    sum_const,nsmul_eq_mul]
  exact mul_inv_cancel₀ (cell_pos G y).ne'

lemma E_diagonal (G : SimpleGraph V) :
    (E G).trace = ∑ x, (#(cell G x):ℝ)⁻¹ := by
  rw [trace]
  exact sum_congr rfl fun x _ => if_pos (self G x)

variable [DecidableRel G.Adj] {m : ℕ}

lemma D_E (h : Near G m 3) : M (gap G) * E G = (3:ℝ) • E G := by
  ext x y
  rw [M,(gap G).adjMatrix_mul_apply,Matrix.smul_apply,smul_eq_mul]
  have b : ∀ z ∈ (gap G).neighborFinset x, E G z y = E G x y := by
    intro z hz
    rw [entry,entry,across (((gap G).mem_neighborFinset _ _).mp hz)]
  rw [sum_congr rfl b,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,h.missing]
  norm_num

lemma A_E (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (M G * E G) x y = hit G (cell G y) x * (#(cell G y):ℝ)⁻¹ := by
  rw [Matrix.mul_apply,hit,sum_mul]
  simp only [column,mul_ite,mul_zero,← sum_filter,filter_cell]
#print axioms E_sq
#print axioms E_diagonal
#print axioms D_E
#print axioms A_E
end Bounds552.Cubic
