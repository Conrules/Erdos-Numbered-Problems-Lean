import ErdosGraph3.SparseRankSupport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# A finite Bernoulli sample

The product expansion gives the exact mass of the event that
a specified set survives. We will apply it to individual edges
and to families of edges with bounded support.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

variable {X : Type*} [DecidableEq X] {A I U : Finset X}
  {H : Finset (Finset X)} {p : ℝ}

def prob (p : ℝ) (U I : Finset X) := p ^ #I * (1-p) ^ #(U \ I)

lemma prob_nonneg (a : 0 ≤ p) (b : p ≤ 1) (U I : Finset X) :
    0 ≤ prob p U I := by
  unfold prob
  exact mul_nonneg (pow_nonneg a _) (pow_nonneg (sub_nonneg.mpr b) _)

theorem survive (p : ℝ) (h : A ⊆ U) :
    (∑ I ∈ U.powerset, if A ⊆ I then prob p U I else 0) = p^#A := by
  let q (x : X) := if x ∈ A then 0 else 1-p
  have v : (∏ x ∈ U, (p+q x)) = p^#A := by
    have e (x) : p + q x = if x ∈ A then p else 1 := by
      unfold q
      split <;> ring
    simp_rw [e]
    rw [prod_ite_mem,inter_eq_right.mpr h,prod_const]
  rw [← v,prod_add (fun _ => p) q U]
  apply sum_congr rfl
  intro I _
  rw [prod_const]
  by_cases m : A ⊆ I
  · have e : (∏ x ∈ U \ I, q x) = ∏ _x ∈ U \ I, (1-p) := by
      apply prod_congr rfl
      intro x hx
      exact if_neg fun g => (mem_sdiff.mp hx).2 (m g)
    rw [if_pos m,e,prod_const,prob]
  obtain ⟨x,u,w⟩ := not_subset.mp m
  have z : (∏ x ∈ U \ I, q x) = 0 :=
    prod_eq_zero (mem_sdiff.mpr ⟨h u,w⟩) (if_pos u)
  rw [if_neg m,z,mul_zero]

theorem total_mass (p : ℝ) (U : Finset X) : (∑ I ∈ U.powerset, prob p U I) = 1 := by
  simpa using survive p (empty_subset U)

theorem expected_size (p : ℝ) (U : Finset X) :
    (∑ I ∈ U.powerset, prob p U I * #I) = #U*p := by
  have e (I) (h : I ∈ U.powerset) : prob p U I * #I =
      ∑ x ∈ U, if ({x} : Finset X) ⊆ I then prob p U I else 0 := by
    simp only [singleton_subset_iff]
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp h),
      sum_const,nsmul_eq_mul,mul_comm]
  rw [sum_congr rfl e,sum_comm]
  have w (x) (h : x ∈ U) := survive p (singleton_subset_iff.mpr h)
  rw [sum_congr rfl w]
  simp

def charges (H : Finset (Finset X)) (f : Finset X → ℝ) (I : Finset X) :=
  ∑ A ∈ H, if A ⊆ I then f A else 0

theorem expected_charges (p : ℝ) (f : Finset X → ℝ) (h : ∀ A ∈ H, A ⊆ U) :
    (∑ I ∈ U.powerset, prob p U I * charges H f I) =
      ∑ A ∈ H, p^#A * f A := by
  simp only [charges,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A u => ?_
  rw [← survive p (h A u),Finset.sum_mul]
  apply sum_congr rfl
  intro I _
  split <;> simp

theorem choose_sample (a : 0 ≤ p) (b : p ≤ 1) (U : Finset X) (f : Finset X → ℝ) :
    ∃ I ⊆ U, (∑ J ∈ U.powerset, prob p U J * f J) ≤ f I := by
  obtain ⟨I,h,t⟩ := exists_max_image U.powerset f
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨I,mem_powerset.mp h,?_⟩
  have w := sum_le_sum (s := U.powerset) fun J j =>
    mul_le_mul_of_nonneg_left (t J j) (prob_nonneg a b U J)
  rwa [← Finset.sum_mul,total_mass,one_mul] at w

#print axioms survive
#print axioms total_mass
#print axioms expected_size
#print axioms expected_charges
#print axioms choose_sample
end Bounds766.Rank
