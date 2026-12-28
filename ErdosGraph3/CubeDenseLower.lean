import ErdosGraph3.CubeDenseRemainder

/-!
# The unrestricted lower bound and characterization of equality

At mean missing degree at most r, use a pair of successive
integers a,a+1. A positive slope makes equality force exact edge
count, two possible missing degrees, and only empty, three-edge
or full squares. None of these conclusions requires an ordered
rule, a degree bound on the rule polynomial, or a test family.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Dense

variable {n m a : ℕ} {f : Rules (Fin n)} {H : Graph n}

variable {r : ℝ}

theorem slope_pos (hn : 2 ≤ n) (h : 4*a ≤ n) : 0 < slope n a := by
  have e : 4*(a:ℝ) ≤ n := by exact_mod_cast h
  have d : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold slope
  linarith

theorem edge_test (h : H ≤ cube n) :
    (2:ℝ)^n * (n - r) ≤ 2 * (H.edgeSet.ncard : ℝ) ↔ mean (edgeRule H) ≤ r := by
  rw [edge_count h,mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^n)]
  exact sub_le_sub_iff_left _

theorem edge_exact (h : H ≤ cube n) :
    2 * (H.edgeSet.ncard : ℝ) = (2:ℝ)^n * (n - r) ↔ mean (edgeRule H) = r := by
  rw [edge_count h,mul_right_inj' (by positivity : (2:ℝ)^n ≠ 0)]
  constructor <;> intro v <;> linarith

theorem square_exact (H : Graph n) :
    8 * (squareCount H : ℝ) = (2:ℝ)^n * bound n a r ↔
      8*pairs (sqRate (edgeRule H)) univ = bound n a r := by
  rw [← square_identity,mul_left_comm,mul_right_inj' (by positivity : (2:ℝ)^n ≠ 0)]

theorem lower (h : H ≤ cube n) (p : 0 ≤ slope n a)
    (e : (2:ℝ)^n * (n - r) ≤ 2 * (H.edgeSet.ncard : ℝ)) :
    (2:ℝ)^n * bound n a r ≤ 8 * (squareCount H : ℝ) := by
  rw [← square_identity,mul_left_comm, gap_formula (edge_blind H) a r]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have g := mul_nonneg p (sub_nonneg.mpr ((edge_test h).mp e))
  linarith only [g,waste_nn a (edgeRule H),residue_sum_nn (edgeRule H)]

theorem equality (h : H ≤ cube n) (p : 0 < slope n a)
    (e : (2:ℝ)^n * (n - r) ≤ 2 * (H.edgeSet.ncard : ℝ)) :
    8 * (squareCount H : ℝ) = (2:ℝ)^n * bound n a r ↔
      2 * (H.edgeSet.ncard : ℝ) = (2:ℝ)^n * (n - r) ∧
      rounded a (edgeRule H) ∧ MissingRule (edgeRule H) := by
  rw [square_exact,edge_exact h,← tight_iff (edge_blind H),← waste_zero,← residue_sum_zero,
    gap_formula (edge_blind H) a r]
  have v := (edge_test h).mp e
  have z := mul_nonneg p.le (sub_nonneg.mpr v)
  have w := waste_nn a (edgeRule H)
  have y := residue_sum_nn (edgeRule H)
  constructor
  · intro u
    refine ⟨?_,by linarith only [u,z,w,y],by linarith only [u,z,w,y]⟩
    exact v.eq_or_lt.resolve_right fun j =>
      (mul_pos p (sub_pos.mpr j)).not_ge (by linarith only [u,w,y])
  rintro ⟨u,a,b⟩
  rw [u,a,b]
  ring

end Dense

#print axioms Dense.lower
#print axioms Dense.equality
end Bounds86
