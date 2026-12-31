import ErdosGraph3.PartiteSecondSmall

/-!
# Transition from graphs to more parts

Use the improved seed and the earlier contraction of
relative errors. The influence of the initial bound falls
by a factor of r per additional part.
-/

noncomputable section
namespace Bounds1158.Second
open Finset Filter Bounds1158.Matrix Bounds714.Second
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k l : ℕ} {x y z a b c d u v w D M A B L : ℝ}

theorem start (h : 0 < n) (p : 2 ≤ r) :
    mass n 2 (boxNumber n 2 r)*scale n r 1 ≤ 1 + initial n r := by
  rcases p.eq_or_lt with y|y
  · subst r
    have t := seed_two h
    norm_num [initial,half,coefficient] at t ⊢
    exact t
  rcases le_total (scale n r 1) (4*(r:ℝ)^2) with a|a
  · exact (two_scaled h p).trans (add_le_add le_rfl (small_host h y a))
  refine (seed_large h y a).trans (add_le_add le_rfl (add_le_add le_rfl ?_))
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [coefficient,if_neg (by omega)]
  exact le_add_of_nonneg_right (by positivity)

def bound (n r l : ℕ) :=
  initial n r / (r:ℝ)^l + (1-((r:ℝ)^l)⁻¹)*steady n r

lemma bound_nonneg (p : 2 ≤ r) (n l : ℕ) : 0 ≤ bound n r l := by
  have z := initial_nonneg p n
  have b := steady_nonneg n r
  have i : 1 ≤ (r:ℝ)^l := one_le_pow₀ (by exact_mod_cast (show 1 ≤ r by omega))
  have w := sub_nonneg.mpr (inv_le_one_of_one_le₀ i)
  unfold bound
  positivity

lemma step (p : 0 < r) (h : 0 < n) (l : ℕ) :
    shift n r * scale n r (l+2) + bound n r l/r ≤ bound n r (l+1) := by
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (scale_anti h p
    (show 2 ≤ l+2 by omega)) (shift_nonneg n r)) _).trans_eq ?_
  unfold bound steady shift
  rw [Nat.cast_sub p,Nat.cast_one,pow_succ]
  field_simp
  ring

#print axioms start
#print axioms bound_nonneg
#print axioms step
end Bounds1158.Second
