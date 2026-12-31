import ErdosGraph3.GapBlockPowers

/-!
# Erdős 812: intervals of length two and three

In every sufficiently late triple of consecutive steps,
at least one increment exceeds C times the square of its
index. In every pair at least one increment exceeds C
times any fixed power below two with nonnegative exponent.
These conclusions leave the one-step question open.
-/

noncomputable section
namespace RamseyGaps.Blocks
open Finset Filter Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {k l m n s t d : ℕ} {x y : ℝ}

theorem three (t : 0 < y) :
    ∀ᶠ k : ℕ in atTop, ∃ j, k ≤ j ∧ j < k+3 ∧
      y * (j:ℝ)^2 < (diag (j+1):ℝ) - diag j := by
  have h := dense_gaps (by decide : 2 ≤ 3) (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num [power]) t
  simpa only [jump,rpow_two] using h

theorem two (p : 0 ≤ x) (q : x < 2) (t : 0 < y) :
    ∀ᶠ k : ℕ in atTop, ∃ j, k ≤ j ∧ j < k+2 ∧
      y * (j:ℝ)^x < (diag (j+1):ℝ) - diag j := by
  exact dense_gaps (le_refl 2) p (by simpa [power] using q) t

lemma count_hits {D : ℕ → Prop} [DecidablePred D] (f : ∀ k ≥ m, ∃ j, k ≤ j ∧ j < k+d ∧ D j)
    (a : m ≤ n) : (n-m)/d ≤ #((range n).filter D) := by
  let C := range ((n-m)/d)
  have i (k : ℕ) : ∃ j, m+d*k ≤ j ∧ j < m+d*k+d ∧ D j :=
    f _ (by omega)
  choose g l h b using i
  have e : C.image g ⊆ (range n).filter D := by
    intro j r
    obtain ⟨k,p,rfl⟩ := mem_image.mp r
    have t : d*(k+1) ≤ n-m :=
      (Nat.mul_le_mul_left _ (show k+1 ≤ (n-m)/d from mem_range.mp p)).trans
        (Nat.mul_div_le _ _)
    rw [mul_add,mul_one] at t
    exact mem_filter.mpr ⟨mem_range.mpr (by have := h k;omega),b k⟩
  have u {i j : ℕ} (r : i < j) : g i < g j := by
    have p := Nat.mul_le_mul_left d (Nat.succ_le_of_lt r)
    rw [Nat.mul_succ] at p
    have := h i
    have := l j
    omega
  have q : Function.Injective g := fun i j t =>
    le_antisymm (le_of_not_gt fun p => (u p).ne t.symm) (le_of_not_gt fun p => (u p).ne t)
  have w := card_le_card e
  rwa [card_image_of_injective _ q,show C = range ((n-m)/d) from rfl,card_range] at w
#print axioms three
#print axioms two
#print axioms count_hits
end RamseyGaps.Blocks
