import ErdosGraph3.LocalPropagationEstimate

/-!
# Transporting a strict exponent improvement

Increasing the order of the local test by d adds at most d
to the reciprocal of the lower exponent. A strict saving
transfers with the same additive change.
-/

noncomputable section
namespace Bounds667.Propagation
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Flags (Dense shrink)
variable {u v z C : ℝ}

lemma Estimate.extend (l : 0 ≤ u) (h : Estimate p q u) : Estimate (p+1) q (u+1) := by
  obtain ⟨C,f⟩ := h
  refine ⟨C+log 2,fun n i => ?_⟩
  obtain ⟨m,j,_,v,w⟩ := step p q i
  have a : (0:ℝ) < n := by exact_mod_cast i
  have b : (0:ℝ) < m := by exact_mod_cast j
  have r : (0:ℝ) < H p q m := by exact_mod_cast H_pos j
  have t : (0:ℝ) < H (p+1) q n := by exact_mod_cast H_pos i
  have z := mul_le_mul_of_nonneg_left (log_le_log r (by exact_mod_cast v :
    (H p q m:ℝ) ≤ H (p+1) q n)) l
  have y := log_le_log a (show (n:ℝ) ≤ 2*H (p+1) q n*m by exact_mod_cast w)
  rw [log_mul (by positivity) b.ne',log_mul (by norm_num) t.ne'] at y
  linarith only [f m j,z,y]

lemma Estimate.iterate (l : 0 ≤ u) (h : Estimate p q u) (d : ℕ) :
    Estimate (p+d) q (u+d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [Nat.cast_succ,← add_assoc u]
    exact ih.extend (by positivity)

lemma inverse (a : 0 < u) (b : 0 < v) : 1/u < v ↔ 1/v < u := by
  rw [div_lt_iff₀ a,div_lt_iff₀ b,mul_comm]

theorem strict (a : 0 < u) (h : 1/u < c p q) (d : ℕ) :
    1/(u+d) < c (p+d) q := by
  have b : 0 < c p q := (one_div_pos.mpr a).trans h
  obtain ⟨v,i,j⟩ := exists_between ((inverse a b).mp h)
  have l := (one_div_pos.mpr b).trans i
  have t := obtain_estimate l ((inverse l b).mpr i)
  exact (one_div_lt_one_div_of_lt (by positivity) (add_lt_add_left j _)).trans_le
    (exponent (by positivity) (t.iterate l.le d))

#print axioms Estimate.extend
#print axioms Estimate.iterate
#print axioms inverse
#print axioms strict
end Bounds667.Propagation
