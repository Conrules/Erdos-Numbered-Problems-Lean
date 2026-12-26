import ErdosGraph3.RainbowBarrier
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A quadratic bound on matrices supported on a graph without a perfect matching

A matrix with constant row and column sums D and this support has
squared Frobenius norm at least 2 D². Its diagonal is unrestricted.
We allow all real entries, a feature used for shifting the diagonal.
-/

noncomputable section
namespace Bounds811
open Finset SimpleGraph
open scoped Classical
variable {A : Type*} [Fintype A] {G : SimpleGraph A} {D : ℝ}

def energy (M : A → A → ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

def fees (S : Finset A) (f : A → ℝ) : ℝ :=
  (∑ j, f j ^ 2) + ∑ j ∈ S, f j ^ 2

theorem fees_nonneg (S : Finset A) (f : A → ℝ) : 0 ≤ fees S f :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

omit [Fintype A] in
theorem two_weights (B S : Finset A) (f : A → ℝ) :
    2*((∑ j ∈ B, f j)+(∑ j ∈ S, f j))^2 ≤
      (2*(#B:ℝ)+#S)*((∑ j ∈ B, f j^2)+2*∑ j ∈ S, f j^2) := by
  let k := 2*(#B:ℝ)+#S
  let t := (∑ j ∈ B, f j)+(∑ j ∈ S, f j)
  have one : ∑ j ∈ B, (k^2*f j^2-4*k*t*f j+4*t^2) ≥ 0 :=
    sum_nonneg fun j _ => by nlinarith only [sq_nonneg (k*f j-2*t)]
  have two : ∑ j ∈ S, (2*k^2*f j^2-4*k*t*f j+2*t^2) ≥ 0 :=
    sum_nonneg fun j _ => by nlinarith only [sq_nonneg (k*f j-t)]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at one two
  by_cases kp : 0 < k
  · apply le_of_mul_le_mul_left _ kp
    unfold k t at *
    linarith only [one,two]
  · have a := Nat.cast_nonneg (α := ℝ) #B
    have c := Nat.cast_nonneg (α := ℝ) #S
    unfold k at kp
    have e : (#B:ℝ) = 0 := by linarith
    have g : (#S:ℝ) = 0 := by linarith
    rw [card_eq_zero.mp (Nat.cast_eq_zero.mp e),card_eq_zero.mp (Nat.cast_eq_zero.mp g)]
    simp

theorem fee_bound {B S : Finset A} (off : Disjoint B S)
    {f : A → ℝ} (row : ∑ j, f j = D) (outside : ∀ j, j ∉ B ∪ S → f j = 0) :
    2*D^2 ≤ (2*(#B:ℝ)+#S)*fees S f := by
  have a : ∑ j ∈ B ∪ S, f j = D :=
    (sum_subset (subset_univ _) (fun j _ => outside j)).trans row
  have c : ∑ j ∈ B ∪ S, f j^2 = ∑ j, f j^2 :=
    sum_subset (subset_univ _) (fun j _ hj => by rw [outside j hj]; norm_num)
  rw [sum_union off] at a c
  rw [← a,fees,← c]
  convert two_weights B S f using 1
  ring

def Supported (G : SimpleGraph A) (M : A → A → ℝ) : Prop :=
  ∀ i j, i ≠ j → M i j ≠ 0 → G.Adj i j

theorem block_fee (h : Barrier G) {M : A → A → ℝ} (supp : Supported G M)
    (rows : ∀ i, ∑ j, M i j = D) {B : Finset A} (hb : B ∈ h.parts) :
    2*D^2 ≤ ((#h.cut:ℝ)+2)*∑ i ∈ B, fees h.cut (M i) := by
  have a : ∑ _i ∈ B, 2*D^2 ≤
      ∑ i ∈ B, (2*(#B:ℝ)+#h.cut)*fees h.cut (M i) := by
    refine sum_le_sum fun i hi => fee_bound (h.off B hb) (rows i) ?_
    intro j hout
    by_contra ne
    have ij : i ≠ j := fun eq => hout (mem_union_left _ (eq ▸ hi))
    exact hout (h.separated B hb i hi j (supp i j ij ne))
  rw [sum_const,nsmul_eq_mul,← mul_sum] at a
  have one : (1:ℝ) ≤ #B := by exact_mod_cast (card_pos.mpr (h.inhabited B hb))
  have q : 2*(#B:ℝ)+#h.cut ≤ (#B:ℝ)*((#h.cut:ℝ)+2) := by
    linarith only [mul_le_mul_of_nonneg_right one (Nat.cast_nonneg (α := ℝ) #h.cut)]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le one)
  rw [← mul_assoc (#B:ℝ) ((#h.cut:ℝ)+2)]
  exact a.trans (mul_le_mul_of_nonneg_right q (sum_nonneg fun i _ => fees_nonneg _ _))

end Bounds811
