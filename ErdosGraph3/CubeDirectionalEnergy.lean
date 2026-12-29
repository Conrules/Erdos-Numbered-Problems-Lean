import ErdosGraph3.CubeDirectionalWeighted

/-!
# Squared positive directional biases

The squared positive biases sum to at most one in a coloring
with no monochromatic square. With errors the excess B(B−1)
costs at least 2ⁿ B(B−1)/8 monochromatic faces.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Directional

open Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {n r : ℕ} {i j : Fin n} {g : Rules (Fin n)} {H : Graph n}
  {w : Fin n → ℝ}

def up (g : Rules (Fin n)) (i : Fin n) := max (bias g i) 0

def energy (g : Rules (Fin n)) := ∑ i, up g i ^ 2

theorem energy_bound (b : Blind univ g) :
    energy g * (energy g - 1) ≤ pairs (faces g) univ := by
  have h := bounded b (w := up g) (fun i => le_max_right _ _)
    (fun i => max_le (bias_le _ i) zero_le_one)
  have q : ∑ i, up g i * bias g i = energy g := by
    exact sum_congr rfl fun i _ => by
      rcases le_total (bias g i) 0 with h|h
      · simp [up,max_eq_right h]
      simp [up,max_eq_left h,sq]
  rw [q] at h
  change (energy g)^2 ≤ energy g + _ at h
  linarith only [h]

theorem excess (b : Blind univ g) :
    energy g ≤ 1 + pairs (faces g) univ := by
  linarith only [energy_bound b,sq_nonneg (energy g - 1)]

theorem all_faces (H : Graph n) :
    2^n * pairs (faces (edgeRule H)) univ = 8*(mono H : ℝ) := by
  rw [total_count,← faces_total (edge_blind H),add_sub_cancel_left]

theorem cost (H : Graph n) :
    2^n * (energy (edgeRule H) * (energy (edgeRule H) - 1)) ≤ 8*(mono H : ℝ) := by
  rw [← all_faces]
  exact mul_le_mul_of_nonneg_left (energy_bound (edge_blind H)) (by positivity)

theorem budget (a : mono H = 0) : energy (edgeRule H) ≤ 1 := by
  have h := cost H
  rw [a,Nat.cast_zero,mul_zero] at h
  by_contra! e
  exact (not_lt_of_ge h) (by have := sub_pos.mpr e; have := lt_trans zero_lt_one e; positivity)

end Directional

#print axioms Directional.energy_bound
#print axioms Directional.excess
#print axioms Directional.all_faces
#print axioms Directional.cost
#print axioms Directional.budget
end Bounds86
