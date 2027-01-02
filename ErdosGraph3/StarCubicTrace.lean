import ErdosGraph3.StarCubicIntegral
import ErdosGraph3.StarCubicHarmonic

/-!
# An upper bound on the number of defect components

If m−3 is not a square, the sum of the average internal red
degrees of the components equals m+1. Each component contains
the matching edges of its vertices. There can therefore be
at most m+1 components.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y z : V}

variable {B : Matrix V V ℝ}

variable [DecidableRel G.Adj] {m : ℕ}

theorem component_trace (h : Near G m 3) (l : 3 < m) (u : ¬ IsSquare (m-3)) :
    (M G * E G).trace = m+1 := by
  let N := (Fintype.card V:ℝ)
  have n : 0 < N := by unfold N; rw [h.size]; positivity
  let S := N⁻¹ • J V
  let P := E G - S
  have ep : E G * P = P := by
    rw [show P = E G-S by rfl,mul_sub,E_sq]
    unfold S
    rw [Matrix.mul_smul,E_J]
  have jp : J V * P = 0 := by
    unfold P S
    rw [mul_sub,J_E,Matrix.mul_smul,ones_sq,← show N = (Fintype.card V:ℝ) from rfl,
      inv_smul_smul₀ n.ne',sub_self]
  have pp : P * P = P := by
    change (E G - N⁻¹ • J V) * P = _
    rw [sub_mul,ep,Matrix.smul_mul,jp,smul_zero,sub_zero]
  have b : P * (M G * P) = M G * P := by
    have a : E G * (M G * P) = M G * P := by
      have r := congrArg (fun A => A * P) (EAE h)
      simpa only [Matrix.mul_assoc,ep] using r
    change (E G - N⁻¹ • J V) * (M G * P) = _
    rw [sub_mul,a,Matrix.smul_mul,← mul_assoc,ones_left h.red,
      Matrix.smul_mul,jp,smul_zero,smul_zero,sub_zero]
  have d : M (gap G) * P = (3:ℝ) • P := by
    have g := congrArg (fun A => A * P) (D_E h)
    simpa only [Matrix.mul_assoc,Matrix.smul_mul,ep] using g
  have f : M G*M G*P = (↑(m-3:ℕ):ℝ) • P := by
    rw [eq_sub_of_add_eq h.sq,sub_mul,add_mul,Matrix.smul_mul,Matrix.one_mul,
      jp,add_zero,d,Nat.cast_sub l.le,Nat.cast_ofNat,sub_smul]
  have a : (M G*S).trace = (m:ℝ)+1 := by
    unfold S
    rw [Matrix.mul_smul,ones_right h.red,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
      trace_J,← show N = (Fintype.card V:ℝ) from rfl,Nat.cast_add,Nat.cast_one]
    field_simp
  obtain ⟨q,e⟩ := rational G
  have w : (M G * P).trace = (↑(q-(m+1):ℚ):ℝ) := by
    unfold P
    rw [mul_sub,trace_sub,a,e]
    push_cast
    rfl
  have y := trace_zero (by omega) u pp b f _ w
  unfold P at y
  rwa [mul_sub,trace_sub,a,sub_eq_zero] at y

theorem components (h : Frame G m) (l : 3 < m) (u : ¬ IsSquare (m-3)) :
    ∑ x, (#(cell G x):ℝ)⁻¹ ≤ m+1 := by
  rw [← component_trace h.toNear l u,trace]
  apply sum_le_sum
  intro x _
  have r : 1 ≤ hit G (cell G x) x := by
    rw [hit_card,Nat.one_le_cast]
    exact card_pos.mpr ⟨h.t x,mem_inter.mpr ⟨in_cell.mpr (h.defect x).reachable,
      (G.mem_neighborFinset _ _).mpr (h.edge x)⟩⟩
  rw [diag_apply,A_E]
  exact le_mul_of_one_le_left (by positivity) r
#print axioms component_trace
#print axioms components
end Bounds552.Cubic
