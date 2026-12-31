import ErdosGraph3.PlaneTrimTrace

/-!
# Removing the overlaps of many crowded blocks

If d blocks have more than x points of the sample each,
their union away from a given further block contains at
least dx − d − d² sampled points. We keep a quadratic
error because d will be fixed.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {p t r x y z : ℝ}

variable [Fintype L]

lemma Family.sum_bound (h : Family A n) (S : Finset P) (U : Finset L) :
    ∑ j ∈ U, hits A S j ≤ (combined A U ∩ S).card + U.card^2 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U e ih =>
    have g : ((A i ∩ S) ∩ (combined A U ∩ S)).card ≤ U.card := by
      refine (card_le_card ?_).trans (h.trace_card e)
      intro x b
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp b).1).1,
        (mem_inter.mp (mem_inter.mp b).2).1⟩
    have a := card_union_add_card_inter (A i ∩ S) (combined A U ∩ S)
    rw [sum_insert e,card_insert_of_notMem e]
    have v : combined A (insert i U) = A i ∪ combined A U := biUnion_insert
    rw [v,union_inter_distrib_right]
    unfold hits at *
    nlinarith

lemma Family.loss (h : Family A n) (e : i ∉ U) (S : Finset P) :
    ∑ j ∈ U, hits A S j ≤ (outside A i U ∩ S).card + U.card + U.card^2 := by
  have w : combined A U ∩ S ⊆ (outside A i U ∩ S) ∪ trace A i U := by
    intro x z
    obtain ⟨a,b⟩ := mem_inter.mp z
    by_cases g : x ∈ A i
    · exact mem_union_right _ (mem_inter.mpr ⟨g,a⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨a,g⟩,b⟩)
  refine (h.sum_bound S U).trans (Nat.add_le_add_right ?_ _)
  exact ((card_le_card w).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (h.trace_card e) _)

lemma Family.many (h : Family A n) (e : i ∉ U)
    (g : ∀ j ∈ U, x < (hits A S j:ℝ)) :
    U.card*x - U.card - (U.card:ℝ)^2 ≤ ((outside A i U ∩ S).card:ℝ) := by
  have b := h.loss e S
  have y : ∑ j ∈ U, (hits A S j:ℝ) ≤ ((outside A i U ∩ S).card:ℝ) + U.card +
      (U.card:ℝ)^2 := by exact_mod_cast b
  have c := (sum_le_sum (s := U) (fun j t => (g j t).le)).trans y
  rw [sum_const,nsmul_eq_mul] at c
  linarith
#print axioms Family.sum_bound
#print axioms Family.loss
#print axioms Family.many
end Bounds1159
