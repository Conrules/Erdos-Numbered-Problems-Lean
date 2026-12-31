import ErdosGraph3.ShadowEnergyCross
import ErdosGraph3.ShadowEnergyMany

/-!
# Counting crossings with multiplicity

When every selected vertex meets the root, their other
endpoints occupy at least as many distinct columns. The
crossing count is a weighted column sum.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

lemma System.total_exact (b : System G B h κ) (a : ∀ x ∈ S, G.Adj i x) :
    ∑ y, times B i S y = h * mass S := by
  have t := count_weight B i S (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at t
  rw [← t]
  have m (x : V) (e : x ∈ S) : (#(B i x):ℝ) = h := by
    change mass (B i x) = _
    rw [b.degree,unitAt,if_pos (a x e),mul_one]
  rw [sum_congr rfl m]
  simp [mass,mul_comm]

lemma System.support_large (b : System G B h κ) (p : 1 ≤ h) (a : ∀ x ∈ S, G.Adj i x) :
    mass S ≤ mass (support B i S) := by
  have ph : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h from p)
  apply (mul_le_mul_iff_right₀ ph).mp
  rw [← b.total_exact a]
  have t : ∑ y, times B i S y = ∑ y ∈ support B i S, times B i S y := by
    exact (sum_subset (subset_univ _) (fun _ _ n => times_zero n)).symm
  rw [t]
  exact (sum_le_sum fun y _ => b.times_le i S y).trans (by simp [mass,mul_comm])

lemma joined_weight (G : SimpleGraph V) (B : V → V → Finset V) (i : V) (S : Finset V) :
    ∑ x ∈ S, ∑ z ∈ S, joined G B i x z = ∑ y, times B i S y * col G S y := by
  simp only [joined,count_weight B i S (unitAt G.Adj _)]
  rw [sum_comm]
  simp only [← mul_sum,col]

#print axioms System.total_exact
#print axioms System.support_large
#print axioms joined_weight
end Bounds1178.Energy
