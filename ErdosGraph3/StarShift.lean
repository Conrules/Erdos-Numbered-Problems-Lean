import ErdosGraph3.StarMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A rank-one adjustment

Adding cJ replaces the principal eigenvalue d by a scalar p
satisfying p^2 = m-r. This gives B^2 + D = m I on the entire
space. The change in each mixed trace is explicit.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m r : ℕ} {p c : ℝ}

def shift (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) := M G + c • J V

omit [Fintype V] in
theorem shift_sym (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) :
    (shift G c).IsSymm := by
  ext x y
  simp [shift,M,G.adj_comm x y]

theorem Near.parameter (h : Near G m r) (hp : p^2 = (m : ℝ)-r) :
    ∃ c : ℝ, c*(Fintype.card V : ℝ) = p-(m+1) ∧
      2*c*(m+1)+c*c*(Fintype.card V : ℝ) = -1 := by
  have n : 0 < (Fintype.card V : ℝ) := by rw [h.size]; positivity
  have b : (Fintype.card V : ℝ) = (m+1 : ℝ)*m+1+r := by rw [h.size]; push_cast; rfl
  refine ⟨(p-(m+1))/(Fintype.card V : ℝ),div_mul_cancel₀ _ n.ne',?_⟩
  field_simp
  linarith only [hp,b]

theorem Near.shift_sq [DecidableEq V] (h : Near G m r)
    (hc : 2*c*(m+1)+c*c*(Fintype.card V : ℝ) = -1) :
    shift G c * shift G c + M (gap G) = (m : ℝ) • (1 : Matrix V V ℝ) := by
  unfold shift
  rw [add_mul,mul_add,mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,ones_left h.red,ones_right h.red,ones_sq]
  ext i j
  have a := congrArg (fun X : Matrix V V ℝ => X i j) h.sq
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,J_apply,Nat.cast_add,
    Nat.cast_one] at a ⊢
  linarith only [a,hc]

theorem shift_trace (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) :
    (shift G c).trace = c*(Fintype.card V : ℝ) := by
  rw [shift,trace_add,trace_smul,trace_J,M,trace_adjMatrix,zero_add,smul_eq_mul]

theorem Near.shift_one (h : Near G m r) (c : ℝ) :
    (shift G c * M (gap G)).trace =
    (M G * M (gap G)).trace + c*(Fintype.card V : ℝ)*r := by
  rw [shift,add_mul,Matrix.smul_mul,ones_left h.missing,trace_add,trace_smul,
    trace_smul,trace_J,smul_eq_mul,smul_eq_mul]
  ring

theorem Near.shift_two (h : Near G m r) (c : ℝ) :
    (shift G c * (M (gap G) * M (gap G))).trace =
    (M G * (M (gap G) * M (gap G))).trace + c*(Fintype.card V : ℝ)*(r : ℝ)^2 := by
  rw [shift,add_mul,Matrix.smul_mul,← Matrix.mul_assoc (J V),ones_left h.missing,
    Matrix.smul_mul,ones_left h.missing,trace_add,trace_smul,trace_smul,trace_smul,trace_J]
  simp only [smul_eq_mul]
  ring

theorem Near.missing_two (h : Near G m r) :
    (M (gap G) * M (gap G)).trace = (Fintype.card V : ℝ)*r := by
  rw [Matrix.trace]
  simp only [diag_apply,M,adjMatrix_mul_self_apply_self,h.missing,sum_const,nsmul_eq_mul,
    card_univ]

#print axioms Near.shift_sq
#print axioms Near.shift_two
end Bounds552
