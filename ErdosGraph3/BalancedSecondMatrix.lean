import ErdosGraph3.BalancedSecondInitial
import ErdosGraph3.BalancedSecondStep

/-!
# Rectangular induction and the balanced case

When x^r is the side length and x ≥ 4r² the second term
in the balanced bound has coefficient (r−1)/2 instead of
r−1 in the classical estimate. The last term has degree
2r−3 in x and an explicit constant depending only on r.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

theorem rectangular (f : Free P R C t r) (z : 3 ≤ r) (p : 2 ≤ t) (h : t ≤ r)
    (v : 4*(r:ℝ)^2 ≤ x) (d : (#R:ℝ) ≤ x^r) :
    Estimate x r t #C (entries P R C) := by
  have b : 1 ≤ x := by
    have : (3:ℝ) ≤ r := by exact_mod_cast z
    nlinarith
  induction t, p using Nat.le_induction generalizing R C with
  | base => exact base f (by omega) (by linarith) d v
  | succ t p ih =>
    refine step f z p (by omega) b d ?_
    intro i m
    exact ih (f.delete m) (by omega)
      ((Nat.cast_le.mpr (card_le_card (erase_subset i R))).trans d)

lemma convert_bound (z : 3 ≤ r) (q : 0 < x)
    (b : x*(a/(x^r*x^(r-1))-1) ≤ half r + cost r r*2/x) :
    a ≤ x^r*(x^(r-1)+half r*x^(r-2)+2*cost r r*x^(r-3)) := by
  have u : x^(r-1) = x^(r-2)*x := by rw [← pow_succ,show r-2+1 = r-1 by omega]
  have w : x^(r-2) = x^(r-3)*x := by rw [← pow_succ,show r-3+1 = r-2 by omega]
  rw [u,w] at b ⊢
  field_simp at b
  linarith only [b]

theorem square (f : Free P R C r r) (z : 3 ≤ r)
    (v : 4*(r:ℝ)^2 ≤ x) (d : (#R:ℝ) ≤ x^r) (e : (#C:ℝ) = x^r) :
    (entries P R C:ℝ) ≤ x^r*(x^(r-1)+half r*x^(r-2)+2*cost r r*x^(r-3)) := by
  have q : 0 < x := by
    have : (3:ℝ) ≤ r := by exact_mod_cast z
    nlinarith
  have w : width x r #C = 1 := by rw [width,e,div_self (by positivity)]
  have t := rectangular f z (by omega) le_rfl v d
  rw [Estimate,w,density,potential,weight] at t
  apply convert_bound z q
  norm_num at t
  exact t

#print axioms rectangular
#print axioms convert_bound
#print axioms square
end Bounds714.Second
