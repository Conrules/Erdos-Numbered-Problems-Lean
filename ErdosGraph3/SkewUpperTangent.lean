import ErdosGraph3.SkewUpperLog

/-!
# Inverting the logarithmic test

Compare log m with log(Ax) at x = log n and A = 2/I.
A tangent inequality retains a correction of order log x / x.
-/

noncomputable section
namespace Bounds563.Upper
open Finset Real Filter Bounds563.Entropy Bounds563.Balance
open scoped Classical

variable {m n k b d : ℕ} {α p q c A D u v x y z r ε : ℝ}

def remainder (A x : ℝ) := ((A+3/2)*log (A*x) + 4) / x

def point (A x : ℝ) := A*(x-log (A*x)+1) - 1 + remainder A x

def coeff (α : ℝ) := 2/rate α

lemma coef (a : 0 ≤ α) (b : α < 1/2) : 2 ≤ coeff α ∧ coeff α * rate α = 2 := by
  have h := rate_pos b
  have r : rate α ≤ 1 := by
    unfold rate
    linarith only [binEntropy_nonneg a (by linarith),log_le_sub_one_of_pos
      (show (0:ℝ) < 2 by norm_num)]
  exact ⟨(le_div_iff₀ h).mpr (by linarith),div_mul_cancel₀ _ h.ne'⟩

lemma tangent (p : 0 < u) (q : 0 < y) (j : y ≤ u) :
    y-u ≤ (y-2) * (log y - log u) := by
  have l := log_le_sub_one_of_pos (div_pos p q)
  rw [log_div p.ne' q.ne'] at l
  have h := mul_le_mul_of_nonneg_left l q.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ q.ne'] at h
  linarith only [h,log_le_log q j]

lemma comparison (a : 2 ≤ A) (e : A*r = 2) (u : 0 < r)
    (p : 0 < x) (k : 3 ≤ y) (l : y ≤ A*x) (v : 0 ≤ remainder A x)
    (g : point A x ≤ y) :
    y-A*x + (x-log (A*x)-1)*remainder A x ≤
      (y-2)*(log y - x - 1 + (y+1)*r/2) := by
  have t : r ≤ 1 := by linarith only [e,mul_le_mul_of_nonneg_right a u.le]
  have w := mul_le_mul_of_nonneg_right g u.le
  unfold point at w
  have f := congrArg (fun z => z*(x-log (A*x)+1)) e
  have j : remainder A x * r/2 ≤ (y+1)*r/2 - x + log (A*x)-1 := by
    linarith only [w,f]
  have s : x-log (A*x)-1 ≤ (y-2)*r/2 := by
    linarith only [t,j,mul_nonneg v u.le]
  have b : 0 < A := by linarith
  linarith only [tangent (mul_pos b p) (by linarith : 0 < y) l,
    mul_le_mul_of_nonneg_left j (by linarith : 0 ≤ y-2),
    mul_le_mul_of_nonneg_right s v]
#print axioms coef
#print axioms tangent
#print axioms comparison
end Bounds563.Upper
