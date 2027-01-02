import ErdosGraph3.StarCubicSix
import ErdosGraph3.StarRanks

/-!
# Trace of the component involution

On the component space adjust the constant eigenvalue to four.
The scaled operator has square equal to the component projection
and trace minus four. This forces an even component count.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {i j k : V} {n : ℕ}


theorem tr_E (G : SimpleGraph V) : (E G).trace = #(parts G) := by
  rw [E_diagonal,← cover G,sum_biUnion (pairwise G)]
  calc
    _ = ∑ _ ∈ parts G, (1:ℝ) := by
      refine sum_congr rfl ?_
      intro S a
      obtain ⟨x,_,rfl⟩ := mem_image.mp a
      change ∑ i ∈ cell G x, _ = _
      rw [sum_congr rfl (fun i h => congrArg (fun s : Finset V => (#s:ℝ)⁻¹) (same h).symm),
        sum_const,nsmul_eq_mul,mul_inv_cancel₀ (cell_pos G x).ne']
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]

variable (h : Near G 19 3)
include h

theorem tr_AE : (M G * E G).trace = 0 := by
  rw [trace]
  apply sum_eq_zero
  intro i _
  rw [diag_apply,A_E,zero h (self G i),zero_mul]

theorem square_AE :
    M G * E G * (M G * E G) = (16:ℝ) • E G + J V := by
  rw [mul_assoc,EAE h,← mul_assoc,eq_sub_of_add_eq h.sq,sub_mul,add_mul,
    Matrix.smul_mul,Matrix.one_mul,J_E,D_E h,add_sub_right_comm,← sub_smul]
  norm_num

def R (G : SimpleGraph V) [DecidableRel G.Adj] :=
  (1/4:ℝ) • (M G * E G) - (1/96:ℝ) • J V

theorem tr_R : (R G).trace = -4 := by
  rw [R,trace_sub,trace_smul,trace_smul,tr_AE h,trace_J,h.size]
  norm_num

theorem R_sq : R G * R G = E G := by
  unfold R
  rw [sub_mul,mul_sub,mul_sub,Matrix.smul_mul,Matrix.mul_smul,square_AE h,
    Matrix.smul_mul,Matrix.mul_smul,mul_assoc,E_J,ones_right h.red,
    Matrix.smul_mul,Matrix.mul_smul,← mul_assoc,ones_left h.red,Matrix.smul_mul,J_E,
    Matrix.smul_mul,Matrix.mul_smul,ones_sq,h.size]
  norm_num [smul_add,smul_smul]
  module

theorem parity : ∃ r : ℕ, #(parts G) = 6 + 2*r := by
  let P := (1/2:ℝ) • (E G + R G)
  have t : P * P = P := by
    have a : R G * E G = R G := by
      rw [R,sub_mul,Matrix.smul_mul,Matrix.smul_mul,mul_assoc,E_sq,J_E]
    have b : E G * R G = R G := by
      rw [R,mul_sub,Matrix.mul_smul,Matrix.mul_smul,EAE h,E_J]
    unfold P
    rw [Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,mul_add,E_sq,a,b,R_sq h,
      add_comm (R G) (E G),← two_smul ℝ (E G + R G),smul_smul,smul_smul]
    norm_num
  obtain ⟨r,k⟩ := Two.proj_trace t
  unfold P at k
  rw [trace_smul,trace_add,tr_E,tr_R h,smul_eq_mul] at k
  have q : (#(parts G):ℝ) = 4 + 2*r := by linarith only [k]
  have f : #(parts G) = 4 + 2*r := by exact_mod_cast q
  have v := (range_parts h).1
  exact ⟨r-1,by omega⟩
end Lift

#print axioms Lift.tr_E
#print axioms Lift.R_sq
#print axioms Lift.parity
end Bounds552.Cubic
