import ErdosGraph3.SquareThinEquivalent

/-!
# An exact relation between the exponents

The best power in an upper bound for R(C₄,Kₖ), taken as an
infimum over positive exponents, is precisely 1/c(4,3). We
also state the two questions with their quantifiers exposed.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

open Filter
open Bounds627.Scale (logs loglog)
open scoped Topology
variable {k n m p q : ℕ} {a u v ε C : ℝ}

lemma c_pos : 0 < c 4 3 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) four_bounds.2.2.1

theorem exponents : IsGLB {u : ℝ | 0 < u ∧ Upper u} (1 / c 4 3) := by
  have j := c_pos
  constructor
  · intro u w
    obtain ⟨a,h⟩ := w
    rw [div_le_iff₀ j]
    rw [mul_comm]
    exact (div_le_iff₀ a).mp (h.lower a)
  intro v t
  by_contra! l
  obtain ⟨u,a,b⟩ := exists_between l
  have w : 0 < u := lt_trans (by positivity : (0:ℝ) < 1 / c 4 3) a
  have i : 1/u < c 4 3 := by
    rw [div_lt_iff₀ w,mul_comm]
    exact (div_lt_iff₀ j).mp a
  exact b.not_ge (t (show u ∈ {z : ℝ | 0 < z ∧ Upper z} from ⟨w,upper_of_gap w i⟩))

theorem exponent :
    sInf {u : ℝ | 0 < u ∧ Upper u} = 1 / c 4 3 := by
  refine exponents.csInf_eq ⟨3,by norm_num,upper_of_gap (by norm_num) ?_⟩
  exact lt_of_lt_of_le (by norm_num) four_bounds.2.2.1

theorem erdos667_four_iff_erdos159 :
    StrictMonoOn (c 4) (Set.Icc 1 4) ↔
      ∃ (δ : ℝ) (_ : 0 < δ) (C : ℝ), ∀ k : ℕ, 1 ≤ k →
        (Bounds87.graphRamsey (cycleGraph 4) (completeGraph (Fin k)):ℝ) ≤
          C * (k:ℝ)^(2-δ) :=
  four_equivalent
#print axioms exponents
#print axioms exponent
#print axioms erdos667_four_iff_erdos159
end Bounds667.Square
