import ErdosGraph3.PlaneRepairBase

/-!
# Charging an added point to other blocks

When a representative is chosen from block i, charge its
appearance to every incident block except i. The contribution
of any other block can increase at only one possible choice
of representative.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {r x y z : ℝ}

variable [Fintype L]

def weight (r : ℝ) (m : ℕ) := exp (r*m)

def bump (A : L → Finset P) (i : L) (p : P) (f : L → ℕ) (j : L) : ℕ :=
  if i ≠ j ∧ p ∈ A j then f j + 1 else f j

lemma weight_pos (r : ℝ) (m : ℕ) : 0 < weight r m := exp_pos _

lemma weight_step (r : ℝ) (m : ℕ) : weight r (m+1) = weight r m * exp r := by
  rw [weight,weight,Nat.cast_succ,mul_add,mul_one,exp_add]

lemma Family.per_block (h : Family A n) (r : ℝ) (i j : L) (f : L → ℕ) :
    ∑ p ∈ A i, weight r (bump A i p f j) ≤ ((n:ℝ)+exp r)*weight r (f j) := by
  let B := (A i).filter fun p => i ≠ j ∧ p ∈ A j
  have c : B.card ≤ 1 := by
    by_cases v : i = j
    · simp [v,B]
    have w : B ⊆ A i ∩ A j := by simp [B,subset_iff]; tauto
    exact (card_le_card w).trans (h.linear v)
  have a := weight_pos r (f j)
  calc
    _ ≤ ∑ p ∈ A i, (weight r (f j) +
        if i ≠ j ∧ p ∈ A j then exp r*weight r (f j) else 0) := by
      apply sum_le_sum
      intro p _
      rw [bump]
      split
      · rw [weight_step,mul_comm]
        exact le_add_of_nonneg_left a.le
      rw [add_zero]
    _ = (n:ℝ)*weight r (f j) + (B.card:ℝ)*(exp r*weight r (f j)) := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,h.uniform]
      simp only [nsmul_eq_mul,B]
    _ ≤ _ := by
      have e : (B.card:ℝ) ≤ 1 := by exact_mod_cast c
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) e)
#print axioms weight_step
#print axioms Family.per_block
end Bounds1159
