import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An integral trace test from a real projection

On the range of a projection P the operator A has square
m-r. The two sign subspaces yield an integer trace after
rescaling. If tr(AP) is -(m+1), then m-r divides (r+1)^2.
-/

noncomputable section
namespace Bounds552.Two
open Matrix Real
variable {V : Type} [Fintype V] [DecidableEq V] {A P R : Matrix V V ℝ} {m r : ℕ}

theorem proj_trace (e : P*P = P) : ∃ n : ℕ, P.trace = n := by
  have u : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P ∘ₗ Matrix.toLin' P = Matrix.toLin' P
    rw [← toLin'_mul,e]
  exact ⟨_,(P.trace_toLin'_eq).symm.trans ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr u).trace⟩

theorem trace_integer (e : P*P = P) (a : R*P = R) (b : P*R = R) (c : R*R = P) :
    ∃ k : ℤ, R.trace = k := by
  let T := (1/2 : ℝ) • (P+R)
  have t : T*T = T := by
    unfold T
    rw [Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,mul_add,e,a,b,c,
      add_comm R P,← two_smul ℝ (P+R),smul_smul,smul_smul]
    norm_num
  obtain ⟨n,hn⟩ := proj_trace e
  obtain ⟨i,hi⟩ := proj_trace t
  refine ⟨2*(i:ℤ) - n,?_⟩
  unfold T at hi
  rw [trace_smul,trace_add,smul_eq_mul] at hi
  push_cast
  linarith only [hi,hn]

theorem rank_divisibility (large : r < m) (e : P*P = P)
    (cm : Commute P A) (sq : A*A*P = ((m : ℝ)-r) • P)
    (h : (A*P).trace = -((m:ℝ)+1)) : (m:ℤ)-r ∣ ((r:ℤ)+1)^2 := by
  let t := √((m : ℝ)-r)
  have pos : 0 < (m:ℝ)-r := sub_pos.mpr (by exact_mod_cast large)
  have tp : 0 < t := Real.sqrt_pos.mpr pos
  have tm : t^2 = (m : ℝ)-r := Real.sq_sqrt pos.le
  let R := t⁻¹ • (A*P)
  have i : R*P = R := by unfold R; rw [Matrix.smul_mul,mul_assoc,e]
  have j : P*R = R := by unfold R; rw [Matrix.mul_smul,← mul_assoc,cm.eq,mul_assoc,e]
  have k : R*R = P := by
    unfold R
    rw [Matrix.smul_mul,Matrix.mul_smul,← mul_assoc,mul_assoc A P,cm.eq,
      ← mul_assoc,mul_assoc (A*A),e,sq,← tm,smul_smul,smul_smul,
      show t⁻¹*t⁻¹*t^2 = 1 by field_simp,one_smul]
  obtain ⟨z,hz⟩ := trace_integer e i j k
  unfold R at hz
  rw [trace_smul,h,smul_eq_mul] at hz
  have hh := congrArg (fun x => t*x) hz
  change t*(t⁻¹ * -((m:ℝ)+1)) = t*z at hh
  rw [← mul_assoc,mul_inv_cancel₀ tp.ne',one_mul] at hh
  have g : ((m : ℝ)+1)^2 = (m-r : ℝ)*(z:ℝ)^2 := by
    rw [← tm,← mul_pow,← hh,neg_sq]
  have f : ((m:ℤ)+1)^2 = ((m:ℤ)-r)*z^2 := by exact_mod_cast g
  refine ⟨z^2 - (m:ℤ)-r-2,?_⟩
  linarith only [f]

#print axioms rank_divisibility
end Bounds552.Two
