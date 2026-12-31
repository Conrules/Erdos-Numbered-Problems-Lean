import ErdosGraph3.SkewTaylorOdds

/-!
# A uniform upper bound for the first derivative

Compare derivatives along the entire interval from 0 to x.
-/

noncomputable section
namespace Bounds563.Taylor
open Finset Filter Real Bounds563 Bounds563.Entropy
open scoped Classical

variable {n m r t k j : ℕ} {α β c d p q u v x y z a b : ℝ}

theorem at_zero {g : ℝ → ℝ} (l : 0 ≤ x) (q : 0 ≤ g 0)
    (h : ∀ t ∈ Set.Icc 0 x, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt g d t) :
    0 ≤ g x := by
  have j : MonotoneOn g (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      obtain ⟨_,_,v⟩ := h t ht
      exact v.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,_,v⟩ := h t (interior_subset ht)
      exact v.differentiableAt.differentiableWithinAt
    intro t ht
    obtain ⟨_,u,v⟩ := h t (interior_subset ht)
    exact v.deriv.symm ▸ u
  exact q.trans (j ⟨le_rfl,l⟩ ⟨l,le_rfl⟩ l)

lemma odds_upper (l : 0 ≤ x) (q : x ≤ a) (b : a < 1) :
    odds x ≤ x + (1/(1-a^2))*x^3/3 := by
  let C := 1/(1-a^2)
  let g := fun t => t + C*t^3/3 - odds t
  have j : 0 ≤ g 0 := by simp [g,odds]
  refine sub_nonneg.mp (at_zero (g := g) l j ?_)
  intro t ht
  have p : t ≤ a := ht.2.trans q
  have v := square ht.1 (p.trans_lt b)
  have w := square (l.trans q) b
  have f : 1/(1-t^2) ≤ 1+C*t^2 := by
    have r : 1/(1-t^2) ≤ C :=
      one_div_le_one_div_of_le w (by linarith only [pow_le_pow_left₀ ht.1 p 2])
    have e : 1/(1-t^2) = 1 + 1/(1-t^2)*t^2 := by field_simp;ring
    linarith only [e,mul_le_mul_of_nonneg_right r (sq_nonneg t)]
  have d := (hasDerivAt_id' t).pow 3
  refine ⟨_,?_,((hasDerivAt_id' t).add ((d.const_mul C).div_const 3)).sub
    (deriv_odds ht.1 (p.trans_lt b))⟩
  norm_num
  rw [one_div] at f
  linarith only [f]
#print axioms at_zero
#print axioms odds_upper
end Bounds563.Taylor
