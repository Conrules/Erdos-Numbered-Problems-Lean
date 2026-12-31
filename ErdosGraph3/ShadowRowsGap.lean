import ErdosGraph3.ShadowRowsBase

/-!
# An energy increment against a bounded column test

If a bounded vector detects a large residual, split the
rows according to its sign. Moving in the corresponding
direction gives a quantitative gain in the least-squares fit.
-/

noncomputable section
namespace Bounds1178.Rows
open Finset SimpleGraph Bounds810 Bounds1178.Energy Filter
open scoped Classical

variable {V X : Type} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {L : V → X} {A : Finset V} {W U : V → V → ℝ} {f g : V → ℝ}
  {h k n : ℕ} {δ ε b : ℝ}

def gap (G : SimpleGraph V) (W : V → V → ℝ) (g : V → ℝ) (x : V) : ℝ :=
  ∑ y, (unitAt G.Adj x y - W x y)*g y

def Close (G : SimpleGraph V) (W : V → V → ℝ) (δ : ℝ) : Prop :=
  ∀ g : V → ℝ, (∀ y, |g y| ≤ 1) →
    ∑ x, |gap G W g x| ≤ δ*(order V)^2

def shifted (W : V → V → ℝ) (g : V → ℝ) (t : ℝ) (x y : V) :=
  W x y + t*g y

lemma gap_eq (G : SimpleGraph V) (W : V → V → ℝ) (g : V → ℝ) (t : ℝ) (x : V) :
    score G 0 1 (shifted W g t x) x - score G 0 1 (W x) x =
      2*t*gap G W g x - t^2 * ∑ y, (g y)^2 := by
  simp only [score,gap,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold entry shifted; ring

def direction (d δ : ℝ) := if d < 0 then -δ else δ

lemma gap_improve (a : ∀ y, |g y| ≤ 1) (G : SimpleGraph V)
    (W : V → V → ℝ) (δ : ℝ) (x : V) :
    2*δ*|gap G W g x| - δ^2 * order V ≤
    score G 0 1 (shifted W g (direction (gap G W g x) δ) x) x - score G 0 1 (W x) x := by
  have b : ∑ y, (g y)^2 ≤ order V := by
    have u (y : V) : (g y)^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg (g y)) (a y) 2
    exact (sum_le_sum (s := univ) fun y _ => u y).trans (by simp [order])
  have t := mul_le_mul_of_nonneg_left b (sq_nonneg δ)
  rw [gap_eq,direction]
  by_cases p : gap G W g x < 0
  · rw [if_pos p,abs_of_neg p]
    linarith only [t]
  rw [if_neg p,abs_of_nonneg (le_of_not_gt p)]
  exact sub_le_sub_left t _

#print axioms gap_eq
#print axioms gap_improve
end Bounds1178.Rows
