import ErdosGraph3.SkewRampHalf

/-!
# A limitation of the profile bound

A sum of squares bounds the coefficient attainable from Profile.closed
at every density. This limits the method, not the unknown extremal function.
-/

noncomputable section
namespace Bounds563.Ramp
open Finset Filter Real Bounds563 Bounds563.Taylor Bounds563.Profile
open scoped Classical

variable {n m r t k j : ℕ} {α β c d p q u v x y z a b : ℝ}

variable {L : List ℝ}

lemma dual (f : proper L) (z u : ℝ) :
    2*z*u*((L.length:ℝ)^2 - 2*weighted L) ≤
      u^2 * (2*cost L) + z^2 * second L.length := by
  induction L with
  | nil => simp [weighted,cost,second]
  | cons p L ih =>
    obtain ⟨⟨l,r⟩,v⟩ := proper_cons.mp f
    have j := quadratic (show 0 ≤ 1-2*p by linarith) (by linarith)
    rw [show tol (1-2*p) = p by unfold tol;ring] at j
    rw [List.length_cons,Nat.cast_succ,second_step,weighted,cost]
    linarith only [ih v,mul_le_mul_of_nonneg_left j (sq_nonneg u),
      sq_nonneg (u * (1-2*p) - z*(2*L.length+1))]

lemma converse (b : α < 1/2) (f : proper L)
    (h : weighted L ≤ α*(L.length:ℝ)^2) :
    3/4 * (1-2*α)^2 * L.length ≤ 2*cost L := by
  by_cases l : (L.length:ℝ) = 0
  · rw [l,mul_zero]
    exact mul_nonneg (by norm_num) (cost_nn _)
  have p : 0 < (L.length:ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm l)
  let z := 3*(1-2*α)/4
  have r : 0 ≤ z := by unfold z;linarith
  have j := dual f z L.length
  have y := mul_le_mul_of_nonneg_left (second_upper p.le) (sq_nonneg z)
  have v := mul_le_mul_of_nonneg_left h (show 0 ≤ z*L.length by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos p 2)
  unfold z at j y v
  linarith only [j,y,v]

theorem ceiling (b : α < 1/2) (f : proper L)
    (h : weighted L ≤ α*(L.length:ℝ)^2)
    (p : 0 < c) (j : c*(2*cost L) < L.length) :
    (1-2*α)^2*c < 4/3 := by
  have l := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (converse b f h) p.le) j
  have r := lt_of_le_of_lt (mul_nonneg p.le
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (cost_nn L))) j
  apply lt_of_mul_lt_mul_right _ r.le
  linarith only [l]
#print axioms dual
#print axioms converse
#print axioms ceiling
end Bounds563.Ramp
