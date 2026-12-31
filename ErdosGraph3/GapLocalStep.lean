import ErdosGraph3.GapLocalCost

/-!
# Inductive growth of the number of colourings

After accounting for all possible failed extensions,
at least a factor z in the number of good colourings
remains at each step.
-/

noncomputable section
namespace RamseyGaps.Local
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {F : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b d : ℕ} {a z : ℝ}

lemma one_step (sys : System F b d) (a : 0 < z) (u : 2*(d:ℝ) ≤ (2-z)*z^b)
    (e : x ∈ S) (p : Rate F z (S.erase x)) :
    z * Count F (S.erase x) ≤ Count F S := by
  have j : 2 * Count F (S.erase x) ≤ Count F S +
      ∑ B ∈ active F S x, 2 * Count F (S \ B) := by
    unfold Count
    exact_mod_cast recurrence F e
  have r : z^b * (∑ B ∈ active F S x, 2 * Count F (S \ B)) ≤
      (d:ℝ) * (2 * Count F (S.erase x)) := by
    rw [mul_sum]
    refine (sum_le_sum fun B i => step_cost sys e p i).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sys.degree _ _))
      (mul_nonneg (by norm_num) (count_nn _ _))
  apply le_of_mul_le_mul_left _ (pow_pos a b)
  linarith only [mul_le_mul_of_nonneg_left j (pow_pos a b).le,r,
    mul_le_mul_of_nonneg_right u (count_nn F (S.erase x))]

theorem expansion (sys : System F b d) (a : 0 < z) (u : 2*(d:ℝ) ≤ (2-z)*z^b)
    (S : Finset V) : Rate F z S := by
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
    exact (mul_le_mul_of_nonneg_left (p w) a.le).trans (one_step sys a u i p)
#print axioms one_step
#print axioms expansion
end RamseyGaps.Local
