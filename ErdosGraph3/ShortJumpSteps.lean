import ErdosGraph3.ShortJumpComparison
import ErdosGraph3.SparseRankSteps

/-!
# Erdős 766. A finite multiplicative jump at eight vertices

Both orders of quantifiers satisfy the bound at the same
explicit threshold (4a)^15 for any positive multiplier a.
For strict increase take a=1, giving n≥1,073,741,824.
Combine with the logarithmic bound to get two consecutive
unbounded ratios either side of the 13-edge count.
-/

noncomputable section
namespace Bounds766.Sampling
open Finset SimpleGraph Bounds766.Growth
open scoped Classical

variable {k l n m p r a b : ℕ}

open Filter
open scoped ENat

theorem erdos_766_eight_step (ha : 0 < a) (h : (4*a)^15 ≤ n) :
    a * forcingNumber n 8 13 < forcingNumber n 8 14 ∧
    (a : ℕ∞) * minExtremalNumber n 8 13 < minExtremalNumber n 8 14 := by
  obtain ⟨H,_,v⟩ := minimum n (k := 8) (l := 13) (by decide)
  have q := scaled ha h
  rw [fixed,← v,ENat.toNat_natCast] at q
  have s : best n 8 13 ≤ extremalNumber n H := by
    exact_mod_cast (variable_le_fixed n _ _).trans v.ge
  have w := Nat.mul_le_mul_left a (Nat.sub_le_iff_le_add.mp s)
  refine ⟨w.trans_lt (q.trans_le (Nat.sub_le ..)),?_⟩
  rw [← v]
  apply lt_of_lt_of_le _ (variable_le_fixed ..)
  exact_mod_cast (Nat.mul_le_mul_left a (Nat.le_succ _)).trans_lt q

theorem erdos_766_eight_jump : Count.Jump 8 13 14 := by
  intro a
  filter_upwards [eventually_ge_atTop ((4*(a+1))^15)] with n hn
  obtain ⟨u,v⟩ := erdos_766_eight_step (Nat.succ_pos a) hn
  exact ⟨(Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt u,
    (mul_le_mul_left (Nat.cast_le.mpr (Nat.le_succ a)) _).trans_lt v⟩

theorem erdos_766_eight_both : Count.Jump 8 12 13 ∧ Count.Jump 8 13 14 :=
  ⟨Rank.erdos_766_pair_step (by decide : 5 ≤ 8),erdos_766_eight_jump⟩

theorem thirteenth (h : 1073741824 ≤ n) :
    minExtremalNumber n 8 13 < minExtremalNumber n 8 14 := by
  simpa using (erdos_766_eight_step (by decide : 0 < 1) h).2

#print axioms erdos_766_eight_step
#print axioms erdos_766_eight_both
#print axioms thirteenth
end Bounds766.Sampling
