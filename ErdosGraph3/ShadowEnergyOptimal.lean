import ErdosGraph3.ShadowEnergyScore

/-!
# Maximizing the score one column at a time

At the maximizer the quadratic term cancels one copy
of the degree-weighted sum. This remaining linear
expression can be counted through the links.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

lemma best (G : SimpleGraph V) (h κ : ℕ) (u : V → ℝ) (A : Finset V) :
    ∑ x ∈ A, score G h κ u x ≤ ∑ x ∈ A, score G h κ (mean G A) x := by
  rw [total_score,total_score]
  refine sum_le_sum fun y _ => ?_
  rw [← mean_eq G A y]
  linarith only [mul_nonneg (mass_nn A) (sq_nonneg (u y - mean G A y))]

lemma value (G : SimpleGraph V) (h κ : ℕ) (A : Finset V) :
    ∑ x ∈ A, score G h κ (mean G A) x =
      ∑ x ∈ A, ∑ y, unitAt G.Adj x y * (mean G A y - rate h κ) := by
  rw [total_score,sum_comm (s := A)]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul,← show col G A y = ∑ x ∈ A, unitAt G.Adj x y from rfl,← mean_eq]
  ring

omit [Fintype V] in
lemma entry_le (G : SimpleGraph V) (h κ : ℕ) (u : V → ℝ) (x y : V) :
    entry G h κ u x y ≤ 1 := by
  have p : 0 ≤ rate h κ := by unfold rate; positivity
  unfold entry unitAt
  split
  · linarith only [sq_nonneg (u y-1),p]
  · linarith only [sq_nonneg (u y)]

lemma crude (G : SimpleGraph V) (h κ : ℕ) (u : V → ℝ) (A : Finset V) :
    ∑ x ∈ A, score G h κ u x ≤ order V*mass A := by
  have b (x : V) : score G h κ u x ≤ order V :=
    (sum_le_sum (s := univ) fun y _ => entry_le G h κ u x y).trans (by simp [order])
  exact (sum_le_sum (s := A) fun x _ => b x).trans (by simp [mass,mul_comm])

#print axioms best
#print axioms value
#print axioms entry_le
#print axioms crude
end Bounds1178.Energy
