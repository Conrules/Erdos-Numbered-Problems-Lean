import ErdosGraph3.CubeDynamicBound
import ErdosGraph3.CubeWindowGraph

/-!
# A local estimate that can be summed over small faces

For each part use the weighted independence bound on its rich
directions. Linearizing the resulting quadratic at a common real
scale z avoids losing all of the small parts. The estimate has no
minimum size requirement for a single part.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

variable {V : Type*} [LinearOrder V] [Fintype V] {I : Finset V}
  {N R : ℕ} {f : Rules V} {w : V → V → ℝ} {z : ℝ}

open Window

omit [LinearOrder V] [Fintype V] in
theorem restricted_pairs {J : Finset V} (t : J ⊆ I) (h : ∀ i j, 0 ≤ w i j) :
    pairs w J ≤ pairs w I := by
  refine (sum_le_sum (s := J) (fun i _ => sum_le_sum_of_subset_of_nonneg
    (f := w i) t (fun j _ _ => h i j))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg t (fun i _ _ => sum_nonneg fun j _ => h i j)

omit [LinearOrder V] in
theorem rich_cost (q : Bounded N R I f w) (h : ∀ i j, 0 ≤ w i j)
    {J : Finset V} (u : J ⊆ I) (p : Rich N J f) :
    (J.card : ℝ)^2 ≤ R * (J.card + 2 * pairs w I) := by
  obtain ⟨K,t,a,c⟩ := ThinSet.extract h J
  have g := q K (t.trans u) (p.restrict t) a
  have v := c.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g) (ThinSet.nn h J))
  rw [ThinSet.mass_eq] at v
  exact v.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (restricted_pairs u h) (by norm_num))) (Nat.cast_nonneg _))

omit [LinearOrder V] in
theorem part_cost (q : Bounded N R I f w) (h : ∀ i j, 0 ≤ w i j) (hz : 2 * (R : ℝ) ≤ z) :
    3*z*((N : ℝ)*(∑ i ∈ I, bias f i) - 11 * I.card) ≤
      2*N*z^2 + 4*(N : ℝ)*R*pairs w I := by
  let p (i : V) := 11 ≤ (N : ℝ)*bias f i
  let J := I.filter p
  have r : Rich N J f := fun _ hi => (mem_filter.mp hi).2
  have b := rich_cost q h (filter_subset p I) r
  have a : 3*z*J.card ≤ 2*z^2 + 4*(R : ℝ)*pairs w I := by
    change (J.card : ℝ)^2 ≤ _ at b
    linarith only [b,sq_nonneg (z - J.card),
      mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) J.card)]
  have c (i : V) (_ : i ∈ I) :
      (N : ℝ) * bias f i ≤ 11 + (N : ℝ) * (if p i then 1 else 0) := by
    by_cases t : p i
    · rw [if_pos t,mul_one]
      linarith [mul_le_mul_of_nonneg_left (bias_le f i) (Nat.cast_nonneg (α := ℝ) N)]
    · rw [if_neg t,mul_zero,add_zero]
      exact le_of_not_ge t
  have e := sum_le_sum c
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
  have d : (N : ℝ)*(∑ i ∈ I, bias f i) - 11 * I.card ≤ N*(J.card : ℝ) := by
    dsimp [J]
    linarith only [e]
  have t : 0 ≤ z := le_trans (by positivity) hz
  exact (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 3*z)).trans (by
    linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) N)])

end Stream

#print axioms Stream.rich_cost
#print axioms Stream.part_cost
end Bounds86
