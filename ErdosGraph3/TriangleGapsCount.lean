import ErdosGraph3.TriangleGapsAverage

/-!
# Counting large normalized jumps

Bound an arbitrary set of exceptional indices, allowing a
fixed initial segment on which there is no restriction.
-/

noncomputable section
namespace Bounds544
open Finset Real Filter RamseyGaps
open scoped Classical

variable {k l m n r a b d N M : ℕ} {c h t x y ε : ℝ} {A : Finset ℕ}

theorem count_le (p : 2 ≤ n) (u : A ⊆ Icc 2 n) (z : ∀ k ∈ A, h ≤ cost k) :
    (#A:ℝ) * h ≤ 2*n-2 := by
  have w := sum_le_sum z
  rw [sum_const,nsmul_eq_mul] at w
  exact w.trans ((sum_le_sum_of_subset_of_nonneg u fun _ i _ =>
    cost_nonneg (mem_Icc.mp i).1).trans (weighted p))

lemma part (p : 2 ≤ n) (q : 2 ≤ m) (u : A ⊆ range n)
    (z : ∀ k ∈ A, m ≤ k → h ≤ cost k) (b : 0 < h) :
    (#A:ℝ) ≤ m + 2*n/h := by
  let B := A \ range m
  have y : B ⊆ Icc 2 n := by
    intro k i
    obtain ⟨a,t⟩ := mem_sdiff.mp i
    exact mem_Icc.mpr ⟨q.trans (le_of_not_gt (mt mem_range.mpr t)),(mem_range.mp (u a)).le⟩
  have r := count_le (h := h) p y (fun k i => z k (mem_sdiff.mp i).1
    (le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp i).2)))
  have e : (#B:ℝ) ≤ 2*n/h := (le_div_iff₀ b).mpr (by linarith only [r])
  have w : #A ≤ m + #B := by
    have s := card_sdiff_add_card_inter A (range m)
    have j := card_le_card (inter_subset_right : A ∩ range m ⊆ range m)
    rw [card_range] at j
    unfold B
    omega
  exact le_trans (by exact_mod_cast w : (#A:ℝ) ≤ m + (#B:ℝ)) (by gcongr)

#print axioms count_le
#print axioms part
end Bounds544
