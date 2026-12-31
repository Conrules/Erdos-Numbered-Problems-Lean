import ErdosGraph3.BicliqueRowsWidth

/-!
# Few rows above the threshold

Apply the separation bound for signed rows after forcing
the length into its allowed interval.
-/

noncomputable section
namespace Bounds560.Rows
open Finset Real Bounds560.Code
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y : Finset W} {A : V → W → Prop}
  {x y : V} {i j : W} {a b c d t u r p q z : ℝ} {m n k : ℕ}

lemma width (a : 8 ≤ r) (b : r^4 ≤ u) (p : 0 ≤ t)
    (h : d^2 ≤ t * (u * (t+u*r^4))) (l : u * (t/4+level r) ≤ d) :
    4*r^4-8*r^3 ≤ t ∧ t ≤ 5*r^4 := by
  have pr : 0 < r := by linarith
  have j : 0 < u := lt_of_lt_of_le (by positivity) b
  let z := t^2/u
  have q : z*u = t^2 := div_mul_cancel₀ _ j.ne'
  have s : (t/4+level r)^2 ≤ z+t*r^4 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos j)
    have f := (scale a).1
    linarith only [mul_le_mul_of_nonneg_left (show t^2 ≤ z*u from q.ge) j.le,
      (pow_le_pow_left₀ (by positivity) l 2).trans h]
  have v : (t-4*r^4)^2 ≤ 16*z + (4*t+16*r^4)*r^2 := by
    unfold level at s
    linarith only [s,sq_nonneg (2*r-r^2/2),mul_nonneg p pr.le,pow_nonneg pr.le 5]
  exact ⟨shorter a b p q v,longer a b q (div_nonneg (sq_nonneg _) j.le) v⟩

theorem heavy (a : 8 ≤ r) (h : cap A X Y (r^4))
    (l : ∀ x ∈ X, (#Y:ℝ)/4 + level r ≤ count A Y x) :
    (#X:ℝ) ≤ 6*r^7 := by
  have pr : 0 < r := by linarith
  rcases le_total (#X:ℝ) (r^4) with b|b
  · exact b.trans ((pow_le_pow_right₀ (by linarith : 1 ≤ r) (show 4 ≤ 7 by decide)).trans
      (by linarith only [pow_nonneg pr.le 7]))
  have s := sum_le_sum l
  rw [sum_const,nsmul_eq_mul] at s
  obtain ⟨f,g⟩ := width a b (Nat.cast_nonneg _) (cauchy h (by positivity)) s
  refine packing a (binary A) f g ?_
  intro x i y j d
  have m := l x i
  have n := l y j
  rw [sign_dot]
  unfold level at m n
  unfold limit
  linarith only [m,n,h x i y j d]
#print axioms width
#print axioms heavy
end Bounds560.Rows
