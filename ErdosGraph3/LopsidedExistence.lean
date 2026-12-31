import ErdosGraph3.LopsidedInduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-!
# A finite lopsided local lemma

For events on b variables it suffices that e(d+1) ≤ 2^b, where
d counts only intersecting events of the opposite colour. The
argument gives a positive lower bound on the number of colourings.
-/

noncomputable section
namespace RamseyGaps.Lopsided
open Finset Real
open scoped Classical

variable {V : Type} {S T U X Y : Finset V} {A B : Event V}
  {F G H : Finset (Event V)} {b d k n r : ℕ} {p q : ℝ}

lemma parameter (pd : 0 < d) (c : exp 1 * (d+1:ℝ) ≤ 2^b) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ 1 ≤ (1-q)*2^b*q^d := by
  have t : (0:ℝ) < d := by exact_mod_cast pd
  let q := exp (-(1/(d:ℝ)))
  have h : q ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine ⟨q,exp_pos _,h,?_⟩
  have w : q^d = (exp 1)⁻¹ := by
    rw [show q = exp (-(1/(d:ℝ))) by rfl,←exp_nat_mul,mul_neg,mul_one_div,
      div_self t.ne',exp_neg]
  have a : 1 ≤ (1-q)*(d+1:ℝ) := by
    have e : q*(d+1) ≤ d := by
      unfold q
      rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
      have g := mul_le_mul_of_nonneg_right (add_one_le_exp (1/(d:ℝ))) t.le
      rw [add_mul,one_mul,one_div,inv_mul_cancel₀ t.ne'] at g
      rw [one_div]
      linarith only [g]
    linarith only [e]
  rw [w,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left c (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_left a (exp_pos 1).le]

theorem coloring (h : Regular S F b d) (pd : 0 < d)
    (c : exp 1 * (d+1:ℝ) ≤ 2^b) : (good S F).Nonempty := by
  obtain ⟨q,pq,l,w⟩ := parameter pd c
  have t : 0 < mass S ∅ := by
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨∅,mem_good.mpr ⟨empty_subset _,by simp⟩⟩
  have g := reserve h pq l w (show F ⊆ F from Subset.rfl) (empty_subset _)
  exact card_pos.mp (Nat.cast_pos.mp ((mul_pos (pow_pos pq _) t).trans_le g))

#print axioms parameter
#print axioms coloring
end RamseyGaps.Lopsided
