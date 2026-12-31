import ErdosGraph3.GapPatternCost

/-!
# Growth in the number of legal colourings

One variable activates at most d constraints with at most M forbidden
patterns each. Iteration yields a lower bound for every pair of nested domains.
-/

noncomputable section
namespace RamseyGaps.Pattern
open Finset Real
open RamseyGaps.Local (System active)
open scoped Classical

variable {V : Type} {F : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b d : ℕ} {a z M : ℝ}
  {C : Finset V → Finset (Finset V)}

lemma one_step (sys : System F b d) (bound : ∀ B ∈ F, (#(C B):ℝ) ≤ M)
    (v : 0 ≤ M) (a : 0 < z) (u : M*(d:ℝ) ≤ (2-z)*z^b)
    (e : x ∈ S) (p : Rate C F z (S.erase x)) :
    z * Count C F (S.erase x) ≤ Count C F S := by
  have j : 2 * Count C F (S.erase x) ≤ Count C F S +
      ∑ B ∈ active F S x, #(C B) * Count C F (S \ B) := by
    unfold Count
    exact_mod_cast recurrence C F e
  have r : z^b * (∑ B ∈ active F S x, #(C B) * Count C F (S \ B)) ≤
      (d:ℝ) * (M * Count C F (S.erase x)) := by
    rw [mul_sum]
    refine (sum_le_sum fun B i => step_cost sys bound e p i).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sys.degree _ _))
      (mul_nonneg v (count_nn _ _ _))
  apply le_of_mul_le_mul_left _ (pow_pos a b)
  linarith only [mul_le_mul_of_nonneg_left j (pow_pos a b).le,r,
    mul_le_mul_of_nonneg_right u (count_nn C F (S.erase x))]

theorem expansion (sys : System F b d) (bound : ∀ B ∈ F, (#(C B):ℝ) ≤ M)
    (v : 0 ≤ M) (a : 0 < z) (u : M*(d:ℝ) ≤ (2-z)*z^b)
    (S : Finset V) : Rate C F z S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro T h
    rcases eq_or_ne S T with e|e
    · simp [e]
    obtain ⟨x,i,j⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨h,e.symm⟩)
    have p := ih (S.erase x) (erase_ssubset i)
    have w := subset_erase.mpr ⟨h,j⟩
    rw [show #S - #T = #(S.erase x) - #T + 1 by
      have := card_erase_add_one i
      have := card_le_card w
      omega,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (p w) a.le).trans (one_step sys bound v a u i p)
#print axioms one_step
#print axioms expansion
end RamseyGaps.Pattern
