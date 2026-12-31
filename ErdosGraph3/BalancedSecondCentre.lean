import ErdosGraph3.BalancedSecondHigh
import ErdosGraph3.BalancedSecondDual

/-!
# Two estimates for the normalized mean

The high moment supplies a crude upper bound on the mean.
For the square estimate, centre the individual row sizes
at a freely chosen reference point.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma mean_bound (f : Free P R C (t+1) r) (h : t ≤ r)
    (v : 1 ≤ r) (u : 1 ≤ x) (d : (#R:ℝ) ≤ x^r) :
    density x r (t+1) (entries P R C) ≤ high r * weight r (width x (t+1) #C) := by
  have z : 0 < x := by linarith
  have b : ∀ i ∈ R, sizes P C x t i ≤ 1+(sizes P C x t i)^r := by
    intro i _
    exact weight_self (by unfold sizes width; positivity) v
  have j := avg_mono z.le r b
  rw [avg_add,first] at j
  exact j.trans ((add_le_add (avg_const z d zero_le_one) le_rfl).trans (control f h u d))

lemma centre_square (P : α → Finset β) (C : Finset β) (u : 0 < x)
    (d : (#R:ℝ) ≤ x^r) (t : ℕ) (a : ℝ) :
    2*a*density x r (t+1) (entries P R C) ≤ a^2 + moment P R C x r t 2 := by
  have v : ∀ i ∈ R, 2*a*sizes P C x t i ≤ a^2+(sizes P C x t i)^2 :=
    fun i _ => by linarith only [sq_nonneg (a-sizes P C x t i)]
  have z := avg_mono u.le r v
  rw [avg_mul,first,avg_add] at z
  exact z.trans (add_le_add (avg_const u d (sq_nonneg a)) le_rfl)

#print axioms mean_bound
#print axioms centre_square
end Bounds714.Second
