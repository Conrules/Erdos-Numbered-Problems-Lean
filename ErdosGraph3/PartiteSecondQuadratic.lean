import ErdosGraph3.BalancedSecondAsymptotic

/-!
# The two-column base case

With a marked row in a matrix avoiding an all-ones square of
side two, each remaining row has at most one entry in the
marked columns. This gives the classical quadratic inequality.
-/

noncomputable section
namespace Bounds1158.Second
open Finset Filter Bounds1158.Matrix Bounds714.Second
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k l : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma row_one (f : Free P R C 1 2) (m : i ∈ R) : #(row P C i) ≤ 1 := by
  by_contra! w
  obtain ⟨D,b,z⟩ := exists_subset_card_eq (show 2 ≤ #(row P C i) from w)
  have q := f D (b.trans inter_subset_left) z
  have e : i ∈ R.filter (fun i => D ⊆ P i) :=
    mem_filter.mpr ⟨m,b.trans inter_subset_right⟩
  exact (not_lt_of_ge (card_pos.mpr ⟨i,e⟩)) q

theorem rectangle_two (f : Free P R C 2 2) :
    (entries P R C:ℝ)^2 ≤ (#C:ℝ) * (entries P R C + #R*((#R:ℝ)-1)) := by
  have b (i) (m : i ∈ R) :
      (entries P (R.erase i) (row P C i):ℝ) ≤ 0*#(row P C i) + ((#R:ℝ)-1) := by
    have j := sum_le_sum (s := R.erase i) (fun k l => row_one (f.delete m) l)
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem m] at j
    have p : 1 ≤ #R := card_pos.mpr ⟨i,m⟩
    rw [zero_mul,zero_add,← Nat.cast_one (R := ℝ),← Nat.cast_sub p]
    exact Nat.cast_le.mpr j
  simpa only [zero_add,one_mul] using quadratic b

theorem pair_two (n : ℕ) :
    (2*(boxNumber n 2 2:ℝ))^2 ≤ (n:ℝ) *
      (2*(boxNumber n 2 2:ℝ) + (n:ℝ)*(n-1:ℝ)) := by
  obtain ⟨A,w,h,j⟩ := achieves n 2 (by decide : 0 < 2)
  have b := rectangle_two (boxes_two h)
  rw [two_count w,j,Nat.cast_mul,Nat.cast_ofNat] at b
  simpa [level] using b

#print axioms row_one
#print axioms rectangle_two
#print axioms pair_two
end Bounds1158.Second
