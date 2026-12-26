import ErdosGraph3.BipartiteRational
import Mathlib.NumberTheory.Real.Irrational

/-!
# A trace vanishing lemma over the rationals

A rational matrix whose square on a rational summand is a
positive nonsquare integer has trace zero on that summand.
After a real scalar extension the trace divided by the square
root is the difference of two ranks, an integer.
-/

noncomputable section
namespace Bounds558.Trace
open Matrix Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  {E X P Q : Matrix V V ℚ}

open Real

variable {s : ℕ}

theorem signed_trace {A B : Matrix V V ℝ} (pos : 0 < s) (e : B*B = B)
    (cm : B*A = A*B) (sq : A*A*B = (s:ℝ) • B) :
    ∃ n : ℤ, (A*B).trace = √s*n := by
  let t := √(s:ℝ)
  have tp : 0 < t := Real.sqrt_pos.mpr (by exact_mod_cast pos)
  have tm : t^2 = (s:ℝ) := Real.sq_sqrt (by positivity)
  let R := t⁻¹ • (A*B)
  have i : R*B = R := by unfold R; rw [Matrix.smul_mul,mul_assoc,e]
  have j : B*R = R := by unfold R; rw [Matrix.mul_smul,← mul_assoc,cm,mul_assoc,e]
  have k : R*R = B := by
    unfold R
    rw [Matrix.smul_mul,Matrix.mul_smul,← mul_assoc,mul_assoc A B,cm,
      ← mul_assoc,mul_assoc (A*A),e,sq,← tm,smul_smul,smul_smul,
      show t⁻¹*t⁻¹*t^2 = 1 by field_simp,one_smul]
  obtain ⟨z,hz⟩ := Bounds552.Two.trace_integer e i j k
  unfold R at hz
  rw [trace_smul,smul_eq_mul] at hz
  have hh := congrArg (fun x => t*x) hz
  change t*(t⁻¹ * (A*B).trace) = t*z at hh
  rw [← mul_assoc,mul_inv_cancel₀ tp.ne',one_mul] at hh
  exact ⟨z,hh⟩

theorem trace_zero (pos : 0 < s) (irr : ¬ IsSquare s) (e : Q*Q = Q)
    (cm : Q*X = X*Q) (sq : X*X*Q = (s:ℚ) • Q) : (X*Q).trace = 0 := by
  let f : Matrix V V ℚ →+* Matrix V V ℝ := (Rat.castHom ℝ).mapMatrix
  have a : f Q * f Q = f Q := by rw [← map_mul,e]
  have b : f Q * f X = f X * f Q := by rw [← map_mul,← map_mul,cm]
  have c : f X * f X * f Q = (s:ℝ) • f Q := by
    rw [← map_mul,← map_mul,sq,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,map_nsmul]
  have tr : (f X * f Q).trace = ((X*Q).trace:ℝ) := by
    rw [← map_mul]
    simp [f,Matrix.trace,RingHom.mapMatrix_apply]
  obtain ⟨n,h⟩ := signed_trace pos a b c
  rw [tr] at h
  by_cases u : n = 0
  · rw [u,Int.cast_zero,mul_zero] at h
    exact_mod_cast h
  apply False.elim
  apply irrational_sqrt_natCast_iff.mpr irr
  refine ⟨(X*Q).trace / (n:ℚ),?_⟩
  rw [Rat.cast_div,Rat.cast_intCast,h,mul_div_cancel_right₀ _ (by exact_mod_cast u)]

theorem gap_nonsquare (k : ℕ) (g : 0 < k) : ¬ IsSquare ((k+1)*k+1) := by
  rintro ⟨r,e⟩
  rcases le_or_gt r k with h|h
  · nlinarith
  · nlinarith

#print axioms trace_zero
end Bounds558.Trace
