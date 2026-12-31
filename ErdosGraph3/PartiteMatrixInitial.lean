import ErdosGraph3.PartiteMatrixBase

/-!
# Starting the row induction

When two rows never share t columns, the total number
of t-subsets of all rows is bounded by binom(N,t).
Use the t-th moment of their truncated sizes.
-/

noncomputable section
namespace Bounds1158.Matrix
open Finset Filter
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x : ℝ}

lemma Free.moment (a : Free P R C 2 t) :
    ∑ i ∈ R, (#(row P C i)).choose t ≤ (#C).choose t := by
  let D := C.powersetCard t
  have y : ∑ i ∈ R, (#(row P C i)).choose t =
      ∑ F ∈ D, #(R.filter (fun i => F ⊆ P i)) := by
    refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun i F => F ⊆ P i) (s := R) (t := D))
    refine sum_congr rfl (fun i _ => ?_)
    rw [← card_powersetCard]
    congr 1
    ext F
    rw [mem_powersetCard,row,subset_inter_iff,bipartiteAbove,mem_filter,
      show D = C.powersetCard t from rfl,mem_powersetCard]
    tauto
  rw [y]
  refine (sum_le_sum (g := fun _ => 1) ?_).trans (by simp [D])
  intro F m
  obtain ⟨p,q⟩ := mem_powersetCard.mp m
  exact Nat.le_of_lt_succ (a F p q)

lemma Free.initial (a : Free P R C 2 t) (p : 1 ≤ t) :
    (entries P R C - #R*(t-1))^t ≤ (#R)^(t-1) * (#C).descFactorial t := by
  let f := fun i => #(row P C i) - (t-1)
  have w : ∑ i ∈ R, (f i)^t ≤ (#C).descFactorial t := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    refine le_trans ?_ (Nat.mul_le_mul_left _ a.moment)
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    dsimp only [f]
    rw [show #(row P C i) - (t-1) = #(row P C i)+1-t by omega]
    exact Nat.pow_sub_le_descFactorial _ _
  have z := pow_sum_le_card_mul_sum_pow (f := f) (s := R)
    (fun _ _ => Nat.zero_le _) (t-1)
  rw [Nat.sub_add_cancel p] at z
  have b : entries P R C ≤ ∑ i ∈ R, (f i+(t-1)) :=
    sum_le_sum fun _ _ => by unfold f; omega
  rw [sum_add_distrib,sum_const,smul_eq_mul] at b
  exact (Nat.pow_le_pow_left (Nat.sub_le_iff_le_add.mpr b) _).trans
    (z.trans (Nat.mul_le_mul_left _ w))

#print axioms Free.moment
#print axioms Free.initial
end Bounds1158.Matrix
