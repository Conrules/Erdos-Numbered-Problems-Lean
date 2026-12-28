import ErdosGraph3.CubeSweepExample

/-!
# Exact edge and square counts for every number of full directions

Choose k of n directions and put in every edge there. All other
directions follow the same parity rule. The resulting ordered
graph has edge density (1+k/n)/2 and square fraction
k(k-1)/(n(n-1)). These examples match the leading coefficient
in erdos_86_ordered_squares as n grows and k/n stays positive.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Sweep

variable {n k : ℕ} {A : Finset (Fin n)} {i j : Fin n} {x : Finset (Fin n)}

def model (A : Finset (Fin n)) := realize (striped_blind A)

theorem model_sub (A : Finset (Fin n)) : model A ≤ cube n := realize_sub _

theorem model_order (A : Finset (Fin n)) : OrderedRule (model A) := by
  rw [OrderedRule,model,realize_rule]
  exact striped_ordered A

theorem model_edges (hn : 2 ≤ n) (A : Finset (Fin n)) :
    4 * ((model A).edgeSet.ncard : ℝ) = (2 : ℝ)^n * (A.card + (n:ℝ)) := by
  rw [← edge_identity (model_sub A),model,realize_rule]
  simp only [striped_bias hn,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp

theorem stripe_two (A : Finset (Fin n)) (i j : Fin n) :
    4 * sqRate (striped A) i j + 4 * sqRate (striped A) j i =
      if i ∈ A then if j ∈ A then 1 - if i = j then (1:ℝ) else 0 else 0 else 0 := by
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp [striped_rate,hi,hj,cube_two_rates]

theorem stripe_mass (A : Finset (Fin n)) :
    8 * pairs (sqRate (striped A)) univ = (A.card : ℝ) * (A.card - (1 : ℝ)) := by
  let q := sqRate (striped A)
  have e : (∑ i, ∑ j, (4*q i j + 4*q j i)) = (A.card : ℝ) * (A.card - (1 : ℝ)) := by
    simp only [q,stripe_two]
    have d (i : Fin n) : (∑ j, if i ∈ A then if j ∈ A then
        1 - if i = j then (1:ℝ) else 0 else 0 else 0) =
        if i ∈ A then (A.card : ℝ) - 1 else 0 := by
      by_cases hi : i ∈ A
      · simp only [if_pos hi,← sum_filter]
        simp [sum_sub_distrib,hi]
      simp [hi]
    simp only [d,← sum_filter]
    simp
    ring
  rw [show (∑ i, ∑ j, (4*q i j + 4*q j i)) = 8 * pairs q univ by
    simp only [sum_add_distrib,← mul_sum,pairs]
    rw [sum_comm (f := fun i j => q j i)]
    ring] at e
  exact e

theorem model_squares (A : Finset (Fin n)) :
    8 * (squareCount (model A) : ℝ) = (2 : ℝ)^n * A.card * (A.card - (1:ℝ)) := by
  rw [← square_identity,model,realize_rule,mul_left_comm,stripe_mass,← mul_assoc]

end Sweep

theorem erdos_86_ordered_examples {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    ∃ H : Graph n, H ≤ cube n ∧ OrderedRule H ∧
      4 * (H.edgeSet.ncard : ℝ) = (2 : ℝ)^n * (k + (n:ℝ)) ∧
      8 * (squareCount H : ℝ) = (2 : ℝ)^n * k * (k - (1:ℝ)) := by
  obtain ⟨A,_,e⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin n)).card by simpa)
  exact ⟨Sweep.model A,Sweep.model_sub A,Sweep.model_order A,
    by rw [Sweep.model_edges hn,e],by rw [Sweep.model_squares,e]⟩

#print axioms Sweep.stripe_mass
#print axioms Sweep.model_squares
#print axioms erdos_86_ordered_examples
end Bounds86
