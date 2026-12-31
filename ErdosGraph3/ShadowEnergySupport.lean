import ErdosGraph3.ShadowEnergyWeights

/-!
# Three bounds for link multiplicities

We control the number of affected columns, the sum of their
multiplicities and the sum of squares of the multiplicities.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

omit [Fintype V] in
lemma System.support_le (b : System G B h κ) (i : V) (S : Finset V) :
    mass (support B i S) ≤ h * mass S := by
  have t : #(support B i S) ≤ ∑ x ∈ S, #(B i x) := card_biUnion_le
  have d (x : V) : #(B i x) ≤ h := by exact_mod_cast b.bound i x
  have a := t.trans (sum_le_sum fun x _ => d x)
  simpa [mass,mul_comm] using (show (#(support B i S):ℝ) ≤ ↑(∑ _ ∈ S, h) by exact_mod_cast a)

lemma System.total_times (b : System G B h κ) (i : V) (S : Finset V) :
    ∑ y, times B i S y ≤ h * mass S := by
  have t := count_weight B i S (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at t
  rw [← t]
  exact (sum_le_sum (fun x _ => b.bound i x)).trans (by simp [mass,mul_comm])

lemma System.square_times (b : System G B h κ) (i : V) (S : Finset V) :
    ∑ y, (times B i S y)^2 ≤ (h:ℝ)^2 * mass S := by
  have p (y : V) : (times B i S y)^2 ≤ h * times B i S y := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (b.times_le i S y) (mass_nn _)
  refine (sum_le_sum (s := univ) (fun y _ => p y)).trans ?_
  rw [← mul_sum,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (b.total_times i S) (by positivity)

#print axioms System.support_le
#print axioms System.total_times
#print axioms System.square_times
end Bounds1178.Energy
