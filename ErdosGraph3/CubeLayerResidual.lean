import ErdosGraph3.CubeLayerMinor
import ErdosGraph3.CubeTotal

/-!
# Separating genuine squares from two-way surplus

For i < j subtract the full squares from the smaller positive
surplus, truncating at zero. What remains counts the smaller of
the two positive surpluses of exclusive parallel pairs over holes.
We keep this remainder explicit, with no regularity hypothesis.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Layer

variable {n : ℕ} (H : Graph n)

def squaresAt (k : ℕ) (i j : Fin n) :=
  ((univ.filter (full (edgeRule H) i j)).filter (fun x => x.card = k)).card

def residual := ∑ k ∈ range (n+1), ∑ i, ∑ j,
  (minor (edgeRule H) k i j - squaresAt H k i j)

theorem residual_zero :
    residual H = 0 ↔ ∀ k ∈ range (n+1), ∀ i j : Fin n, i < j →
      doubles (edgeRule H) k i j ≤ holes (edgeRule H) k i j + squaresAt H k i j ∨
      doubles (edgeRule H) k j i ≤ holes (edgeRule H) k j i + squaresAt H k i j := by
  simp only [residual,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_univ,
    forall_const]
  constructor
  · intro h k hk i j lt
    have a := h k hk i j
    rw [minor,if_pos lt,gap,gap] at a
    omega
  · intro h k hk i j
    by_cases a : i < j
    · rw [minor,if_pos a,gap,gap]
      specialize h k hk i j a
      omega
    · simp [minor,a]

theorem squares_split :
    (∑ k ∈ range (n+1), ∑ i, ∑ j, squaresAt H k i j) = squareCount H := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  apply Eq.symm
  apply card_eq_sum_card_fiberwise (f := fun x : Finset (Fin n) => x.card)
  intro x _
  exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ x))

theorem account : mass (edgeRule H) ≤ squareCount H + residual H := by
  rw [← squares_split]
  simp only [mass,residual,← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    by omega

open SimpleGraph
variable {H}

theorem directed_upper (h : H ≤ cube n) (s : OneSided univ (edgeRule H)) :
    4 * (H.edgeSet.ncard : ℝ) ≤ ((n : ℝ) + 2 * Real.sqrt (2*n-1)) * 2^n := by
  have v := s.sum (edge_blind H)
  rw [card_univ,Fintype.card_fin] at v
  rw [← edge_identity h,mul_comm _ ((2 : ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem scaled_graph {D : ℕ} (h : H ≤ cube n) (p : 0 < D) :
    D * (4 * (H.edgeSet.ncard : ℝ) - (n + 2 * Real.sqrt (2*n-1) + 2*D) * 2^n) ≤
      4 * (squareCount H + (residual H : ℝ)) := by
  have u : (mass (edgeRule H) : ℝ) ≤ squareCount H + (residual H : ℝ) := by
    exact_mod_cast account H
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u (by norm_num))
  rw [← edge_identity h]
  apply le_trans _ (scaled _ (edge_blind H) p)
  exact le_of_eq (by ring)

theorem square_free_upper {D : ℕ} (h : H ≤ cube n) (p : 0 < D) (q : ¬cycleGraph 4 ⊑ H) :
    D * (4 * (H.edgeSet.ncard : ℝ) - (n + 2 * Real.sqrt (2*n-1) + 2*D) * 2^n) ≤
      4 * residual H := by
  simpa only [squareCount_zero q,Nat.cast_zero,zero_add] using scaled_graph h p

end Layer

#print axioms Layer.residual_zero
#print axioms Layer.directed_upper
#print axioms Layer.scaled_graph
#print axioms Layer.square_free_upper
end Bounds86
