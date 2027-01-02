import ErdosGraph3.StarCubicAverage
import ErdosGraph3.StarRanks
import Mathlib.NumberTheory.Real.Irrational

/-!
# A rational trace on the nonconstant component space

On a projection invariant under A where A² acts by a
nonsquare positive integer, a rational trace must vanish.
The projection argument is a version of Two.trace_integer
which needs only invariance of the image.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y z : V}

variable {B : Matrix V V ℝ}

variable [DecidableEq V] {A P : Matrix V V ℝ} {n : ℕ}

lemma trace_zero (i : 0 < n) (j : ¬ IsSquare n) (e : P*P = P)
    (b : P*(A*P) = A*P) (f : A*A*P = (n:ℝ) • P)
    (q : ℚ) (c : (A*P).trace = q) : (A*P).trace = 0 := by
  let t := √(n:ℝ)
  have tp : 0 < t := by unfold t; positivity
  have tm : t^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  let R := t⁻¹ • (A*P)
  have u : R*P = R := by unfold R; rw [Matrix.smul_mul,mul_assoc,e]
  have v : P*R = R := by unfold R; rw [Matrix.mul_smul,b]
  have k : R*R = P := by
    unfold R
    rw [Matrix.smul_mul,Matrix.mul_smul,mul_assoc,b,← mul_assoc,f,← tm,
      smul_smul,smul_smul,show t⁻¹*t⁻¹*t^2 = 1 by field_simp,one_smul]
  obtain ⟨z,hz⟩ := Two.trace_integer e u v k
  unfold R at hz
  rw [trace_smul,smul_eq_mul] at hz
  replace hz := congrArg (fun w => t*w) hz
  change t*(t⁻¹ * (A*P).trace) = t*z at hz
  rw [mul_inv_cancel_left₀ tp.ne'] at hz
  by_cases w : z = 0
  · rw [hz,w,Int.cast_zero,mul_zero]
  have s : (z:ℝ) ≠ 0 := by exact_mod_cast w
  have p : Irrational t := irrational_sqrt_natCast_iff.mpr j
  apply (p ⟨q/(z:ℚ),?_⟩).elim
  push_cast
  rw [div_eq_iff s,← c,hz]

omit [DecidableEq V] in
lemma rational (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ q : ℚ, (M G * E G).trace = q := by
  refine ⟨∑ x, (#(cell G x ∩ G.neighborFinset x):ℚ) * (#(cell G x):ℚ)⁻¹,?_⟩
  rw [trace,Rat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [diag_apply,A_E,hit_card]
  push_cast
  rfl
#print axioms trace_zero
#print axioms rational
end Bounds552.Cubic
