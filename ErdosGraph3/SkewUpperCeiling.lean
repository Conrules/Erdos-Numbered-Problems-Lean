import ErdosGraph3.SkewUpperTangent

/-!
# An explicit rounded estimate for the threshold

The loss in the unrounded bound is proportional to log log n / log n.
The hypotheses are elementary tests on x and A.
-/

noncomputable section
namespace Bounds563.Upper
open Finset Real Filter Bounds563.Entropy Bounds563.Balance
open scoped Classical

variable {m n k b d : ℕ} {α p q c A D u v x y z r ε : ℝ}

def regular (A x : ℝ) : Prop :=
  0 < x ∧ 2 ≤ log (A*x) ∧ log (A*x)+1 ≤ x ∧ log (A*x) * remainder A x ≤ 2

lemma sizes (a : 2 ≤ A) (h : regular A x) :
    0 ≤ remainder A x ∧ 3 ≤ point A x ∧ point A x+1 ≤ A*x := by
  obtain ⟨p,l,d,e⟩ := h
  have t : 0 ≤ A := by linarith
  have w : 0 ≤ log (A*x) := by linarith
  have j : 0 ≤ remainder A x := by unfold remainder;positivity
  have k : remainder A x ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right l j,e]
  refine ⟨j,?_⟩
  unfold point
  constructor <;> linarith only [j,k,a,mul_le_mul_of_nonneg_left d t,
    mul_le_mul_of_nonneg_left l t]

theorem fit_point (a : 2 ≤ A) (e : A*r = 2) (u : 0 < r)
    (h : regular A x) (g : point A x ≤ y) (l : y ≤ A*x) : fits r x y := by
  obtain ⟨v,k,_⟩ := sizes a h
  obtain ⟨p,_,_,s⟩ := h
  have j := comparison a e u p (k.trans g) l v g
  have b : 0 < y := by linarith
  have w : x*remainder A x = (A+3/2)*log (A*x) + 4 := mul_div_cancel₀ _ p.ne'
  unfold point at g
  unfold fits
  linarith only [j,g,w,v,s,log_le_log b l,a]

theorem by_ceiling (a : 0 ≤ α) (b : α < 1/2)
    (p : 0 < n) (h : regular (coeff α) (log n)) :
    F n α ≤ ⌈point (coeff α) (log n)⌉₊ := by
  obtain ⟨w,e⟩ := coef a b
  obtain ⟨_,k,q⟩ := sizes w h
  have l := Nat.le_ceil (point (coeff α) (log n))
  exact finite a b.le (by exact_mod_cast k.trans l) p
    (fit_point w e (rate_pos b) h l
      ((Nat.ceil_lt_add_one (by linarith)).le.trans q))
#print axioms sizes
#print axioms fit_point
#print axioms by_ceiling
end Bounds563.Upper
