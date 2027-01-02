import ErdosGraph3.SplitCubicThreeMoment

/-!
# A fifth-power mean comparison for duplication

In the cubic trace recursion the mass is used three times and
each duplicate is used once. This scalar estimate integrates
even when some slices have zero mass.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

variable {x y z t M L E δ θ : ℝ}

theorem fifth (u : 0 ≤ x) (v : 0 ≤ y) (w : 0 ≤ z) (h : t^5 ≤ x^3*y*z) :
    5*t ≤ 3*x+y+z := by
  let b := (y+z)/2
  have p : 0 ≤ b := by unfold b; positivity
  have a : y*z ≤ b^2 := by unfold b; linarith only [sq_nonneg (y-z)]
  have g : (3*x+2*b)^5 - 5^5*x^3*b^2 =
      (x-b)^2 * (243*x^3+1296*x^2*b+304*x*b^2+32*b^3) := by ring
  have q : (5*t)^5 ≤ (3*x+2*b)^5 := by
    have d := mul_nonneg (sq_nonneg (x-b))
      (show 0 ≤ 243*x^3+1296*x^2*b+304*x*b^2+32*b^3 by positivity)
    linarith only [g,d,h,mul_le_mul_of_nonneg_left a (pow_nonneg u 3)]
  have f := le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0)
    (show 0 ≤ 3*x+2*b by positivity) q
  unfold b at f
  linarith only [f]

theorem normal (u : 0 ≤ x) (v : 0 ≤ y) (w : 0 ≤ z) (h : t^5 ≤ x^3*y*z)
    (m : 0 < M) (l : 0 < L) (_e : 0 < E) (g : M^3*L^2 ≤ E^5) :
    5*(t/E) ≤ 3*(x/M)+(y/L)+(z/L) := by
  refine fifth (div_nonneg u m.le) (div_nonneg v l.le) (div_nonneg w l.le) ?_
  rw [div_pow,div_pow,div_mul_div_comm,div_mul_div_comm, mul_assoc (M^3),← sq]
  exact div_le_div₀ (by positivity) h (by positivity) g

theorem merge {S : Type} [Fintype S] {a b c f w : S → ℝ}
    (p : ∀ s, 0 ≤ w s) (u : ∀ s, 0 ≤ a s) (v : ∀ s, 0 ≤ b s) (r : ∀ s, 0 ≤ c s)
    (h : ∀ s, f s^5 ≤ a s^3*b s*c s)
    (m : 0 < M) (l : 0 < L) (e : 0 < E) (g : M^3*L^2 ≤ E^5)
    (ha : ∑ s, w s * a s ≤ M) (hb : ∑ s, w s * b s ≤ L) (hc : ∑ s, w s * c s ≤ L) :
    ∑ s, w s * f s ≤ E := by
  have j : 5*((∑ s, w s * f s)/E) ≤
      3*((∑ s, w s * a s)/M) + (∑ s, w s * b s)/L + (∑ s, w s * c s)/L := by
    simp only [Finset.sum_div,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    simp only [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left (normal (u s) (v s) (r s) (h s) m l e g) (p s)]
  apply (div_le_one e).mp
  linarith only [j,(div_le_one m).mpr ha,(div_le_one l).mpr hb,(div_le_one l).mpr hc]

#print axioms merge
#print axioms fifth
#print axioms normal
end Bounds562.Cubic
