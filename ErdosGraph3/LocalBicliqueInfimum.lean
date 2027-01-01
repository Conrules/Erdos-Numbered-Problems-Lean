import ErdosGraph3.LocalBicliqueRelation

/-!
# The infimum and the critical comparison

No claim of attaining the optimal exponent is needed here.
Taking an infimum gives the exact formula.
-/

noncomputable section
namespace Bounds667.Pair
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Square (NoTri)
open scoped Classical

open Filter
open Bounds627.Scale (logs loglog)
open scoped Topology
variable {R : ℕ → ℕ} {k n m p q : ℕ} {a u v ε C : ℝ}

variable (P : Relation R p q)
include P

theorem Relation.saving : 1/2 < c p q ↔ Saving R := by
  rw [normalize]
  constructor
  · intro h
    obtain ⟨v,a,b⟩ := exists_between h
    have d : 0 < v := lt_trans (by norm_num) a
    refine ⟨1/v,by positivity,(div_lt_iff₀ d).mpr (by linarith),
      P.inverse (by positivity) ?_⟩
    simpa using b
  rintro ⟨u,a,b,h⟩
  exact lt_of_lt_of_le ((div_lt_div_iff₀ (by norm_num : (0:ℝ) < 2) a).mpr
    (by linarith only [b])) (P.forward h a)

theorem Relation.exponents (j : 0 < c p q) :
    IsGLB {u : ℝ | 0 < u ∧ Rate R u} (1 / c p q) := by
  constructor
  · intro u w
    obtain ⟨a,h⟩ := w
    rw [div_le_iff₀ j,mul_comm]
    exact (div_le_iff₀ a).mp (P.forward h a)
  intro v t
  by_contra! l
  obtain ⟨u,a,b⟩ := exists_between l
  have w : 0 < u := lt_trans (by positivity : (0:ℝ) < 1 / c p q) a
  have i : 1/u < c p q := by
    rw [div_lt_iff₀ w,mul_comm]
    exact (div_lt_iff₀ j).mp a
  exact b.not_ge (t (show u ∈ {z : ℝ | 0 < z ∧ Rate R z} from ⟨w,P.inverse w i⟩))

theorem Relation.exponent (j : 0 < c p q) :
    sInf {u : ℝ | 0 < u ∧ Rate R u} = 1 / c p q := by
  obtain ⟨v,a⟩ := exists_gt (1 / c p q)
  have w : 0 < v := lt_trans (by positivity : (0:ℝ) < 1 / c p q) a
  refine (P.exponents j).csInf_eq ⟨v,w,P.inverse w ?_⟩
  rw [div_lt_iff₀ w,mul_comm]
  exact (div_lt_iff₀ j).mp a
#print axioms Relation.saving
#print axioms Relation.exponents
#print axioms Relation.exponent
end Bounds667.Pair
