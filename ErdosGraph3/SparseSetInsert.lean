import ErdosGraph3.SparseSetWeights
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The weight ratio on inserting one vertex

An edge containing the new vertex multiplies the weight by a
factor between zero and one. Exactly one missing point means
that the insertion would complete that edge.
-/

noncomputable section
namespace Bounds766.Occupancy
open Finset
open scoped Classical

variable {X : Type*} {U S I A B P : Finset X}
  {H T : Finset (Finset X)} {v u x y : X} {R : ℕ} {δ L : ℝ}

lemma pair_sum (h : v ∈ U) (f : Finset X → ℝ) :
    (∑ I ∈ U.powerset, f I) =
    ∑ I ∈ (U.erase v).powerset, (f I + f (insert v I)) := by
  have a := sum_powerset_insert (notMem_erase v U) f
  rwa [insert_erase h,← sum_add_distrib] at a

lemma apart_insert (u : v ∉ A) (I : Finset X) :
    A \ insert v I = A \ I := by
  ext x
  simp only [mem_sdiff,mem_insert]
  grind

lemma factor_far (u : v ∉ A) (δ : ℝ) (I : Finset X) :
    factor δ A (insert v I) = factor δ A I := by
  rw [factor,factor,apart_insert u]

lemma rate_far (h : ∀ S ∈ H, u ∈ S → v ∉ S) (δ : ℝ) (I : Finset X) :
    rate δ H u (insert v I) = rate δ H u I := by
  apply prod_congr rfl
  intro S hS
  obtain ⟨m,w⟩ := mem_link.mp hS
  exact factor_far (h S m w) _ _

lemma covered_iff (A I : Finset X) : A ⊆ I ↔ #(A \ I) = 0 := by
  rw [card_eq_zero,sdiff_eq_empty_iff_subset]

lemma term_insert (δ : ℝ) (m : v ∉ I) (A : Finset X) :
    term δ A (insert v I) = term δ A I * (if v ∈ A then factor δ A I else 1) := by
  simp only [term,covered_iff]
  by_cases t : v ∈ A
  · have w : v ∈ A \ I := mem_sdiff.mpr ⟨t,m⟩
    have d := card_pos.mpr ⟨v,w⟩
    have e : A \ insert v I = (A \ I).erase v := by
      ext
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    rw [if_pos t,e,card_erase_of_mem w,if_neg d.ne',factor]
    by_cases q : #(A \ I) = 1
    · simp [q]
    rw [if_neg q,if_neg (by omega),← Real.exp_add]
    congr 1
    ring
  rw [if_neg t,mul_one,apart_insert t]

theorem weight_insert (δ : ℝ) (H : Finset (Finset X)) (m : v ∉ I) :
    weight δ H (insert v I) = weight δ H I * rate δ H v I := by
  simp only [weight,term_insert δ m,prod_mul_distrib,rate,link,prod_filter]

lemma factor_cost (a : 0 ≤ δ) (m : v ∈ A) (w : v ∉ I) :
    δ*(1-factor δ A I) ≤ δ ^ #(A \ I) := by
  have h := card_pos.mpr ⟨v,mem_sdiff.mpr ⟨m,w⟩⟩
  rw [factor]
  split
  next e => simp [e]
  have q := Real.add_one_le_exp (δ ^ #(A \ I) - δ ^ (#(A \ I)-1))
  have r : 1 - Real.exp (δ ^ #(A \ I) - δ ^ (#(A \ I)-1)) ≤ δ ^ (#(A \ I)-1) := by
    linarith only [q,pow_nonneg a #(A \ I)]
  exact (mul_le_mul_of_nonneg_left r a).trans_eq (by
    rw [← pow_succ',Nat.sub_add_cancel h])

lemma factor_high (a : 0 ≤ δ) (b : δ ≤ 1/2) (w : 2 ≤ #(A \ I)) :
    1/2 ≤ factor δ A I := by
  rw [factor,if_neg (by omega)]
  have h : δ^(#(A \ I)-1) ≤ δ :=
    pow_le_of_le_one a (by linarith) (by omega)
  linarith only [h,b,pow_nonneg a #(A \ I),
    Real.add_one_le_exp (δ ^ #(A \ I) - δ ^ (#(A \ I)-1))]

#print axioms pair_sum
#print axioms weight_insert
#print axioms factor_cost
#print axioms factor_high
end Bounds766.Occupancy
