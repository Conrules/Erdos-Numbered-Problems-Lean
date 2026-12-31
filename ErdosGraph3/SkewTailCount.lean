import ErdosGraph3.SkewTailWeight

/-!
# An entropy bound for the forbidden patterns

Include all small subsets and the complements of all small subsets.
The endpoint α = 0 corresponds to the two monochromatic patterns.
-/

noncomputable section
namespace Bounds563.Tail
open Finset Real Bounds563.Entropy RamseyGaps
open scoped Classical

variable {V : Type} {B S T U : Finset V} {x y : V}
  {m n k b d : ℕ} {α p q c : ℝ}

theorem tail (B : Finset V) (a : 0 ≤ α) (b : α ≤ 1/2) :
    (#(small α B):ℝ) ≤ exp ((#B:ℝ) * binEntropy α) := by
  rcases a.eq_or_lt with rfl|u
  · have j : small 0 B ⊆ {∅} := by
      intro T i
      have s := (mem_small.mp i).2
      simp at s
      simp [s]
    simpa using (Nat.cast_le (α := ℝ)).mpr (card_le_card j)
  have v : 0 < 1-α := by linarith
  have j : small α B ⊆ B.powerset := filter_subset _ _
  have l := (sum_le_sum fun T i => pattern_probability (T := T) (B := B) u b i).trans
    (sum_le_sum_of_subset_of_nonneg j (fun _ _ _ => by positivity))
  rw [total,sum_const,nsmul_eq_mul,neg_mul,exp_neg,←div_eq_mul_inv,div_le_iff₀
    (by positivity),one_mul] at l
  exact l

def bad (α : ℝ) (B : Finset V) :=
  small α B ∪ (small α B).image (B \ ·)

lemma count_bad (B : Finset V) (a : 0 ≤ α) (b : α ≤ 1/2) :
    (#(bad α B):ℝ) ≤ 2 * exp ((#B:ℝ) * binEntropy α) := by
  have h : #(bad α B) ≤ #(small α B) + #(small α B) :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  rw [two_mul]
  exact (Nat.cast_le.mpr h).trans (by rw [Nat.cast_add];exact add_le_add (tail B a b) (tail B a b))

lemma both (v : T ∩ B ∉ bad α B) :
    α * #B < (#(T ∩ B):ℝ) ∧ α * #B < (#(B \ T):ℝ) := by
  constructor
  · exact lt_of_not_ge fun h => v
      (mem_union.mpr (.inl (mem_small.mpr ⟨inter_subset_right,h⟩)))
  apply lt_of_not_ge
  intro h
  exact v (mem_union.mpr (.inr (mem_image.mpr
    ⟨B \ T,mem_small.mpr ⟨sdiff_subset,h⟩,by rw [sdiff_sdiff_self_left,inter_comm]⟩)))
#print axioms tail
#print axioms count_bad
#print axioms both
end Bounds563.Tail
