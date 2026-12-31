import ErdosGraph3.ShadowGoodmanVariance

/-!
# Positive parts of sample sums are rectangle tests

One sampled row takes values −1, 1 and 0 on three
rectangles. We keep track of an arbitrary additive shift
so that this partition can be used recursively.
-/

noncomputable section
namespace Bounds1178.Goodman
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z i : V}
  {L s : ℝ} {A B : Finset V} {g : V → V → ℝ} {k : ℕ}

def score (G : SimpleGraph V) (g : V → V → ℝ) (s : ℝ) (A B : Finset V) : ℝ :=
  ∑ y ∈ A, ∑ z ∈ B, sign G y z * max (s + g y z) 0

def Test (G : SimpleGraph V) (L : ℝ) (k : ℕ) (g : V → V → ℝ) : Prop :=
  ∀ s A B, -(max (s+(k:ℝ)) 0 * 3^k * L) ≤ score G g s A B

lemma test_zero (h : Cut G L) : Test G L 0 (fun _ _ => 0) := by
  intro s A B
  simp only [score,add_zero, Nat.cast_zero,pow_zero,mul_one,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right (h A B) (le_max_right s 0)]

lemma split_y (G : SimpleGraph V) (g : V → V → ℝ) (s : ℝ) (A B : Finset V)
    (i : V) :
    score G g s A B = score G g s (A.filter (G.Adj i)) B +
      score G g s (A.filter fun y => ¬G.Adj i y) B := by
  exact (sum_filter_add_sum_filter_not A (G.Adj i) _).symm

lemma split_z (G : SimpleGraph V) (g : V → V → ℝ) (s : ℝ) (A B : Finset V)
    (i : V) :
    score G g s A B = score G g s A (B.filter (G.Adj i)) +
      score G g s A (B.filter fun z => ¬G.Adj i z) := by
  rw [score,score,score,← sum_add_distrib]
  exact sum_congr rfl fun y _ => (sum_filter_add_sum_filter_not B (G.Adj i) _).symm

lemma shift {d : ℝ} (h : ∀ y ∈ A, ∀ z ∈ B, row G i y z = d) :
    score G (step G g i) s A B = score G g (s+d) A B := by
  refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  rw [step,h y hy z hz,show s + (g y z+d) = s+d+g y z by ring]

lemma three_parts (G : SimpleGraph V) (g : V → V → ℝ) (i : V) (s : ℝ)
    (A B : Finset V) :
    score G (step G g i) s A B =
      score G g (s + -1) (A.filter (G.Adj i)) (B.filter (G.Adj i)) +
      score G g (s + 1) (A.filter (G.Adj i)) (B.filter fun z => ¬G.Adj i z) +
      score G g (s + 0) (A.filter fun y => ¬G.Adj i y) B := by
  rw [split_y G _ s A B i,split_z G _ s (A.filter (G.Adj i)) B i]
  congr 1
  · congr 1
    · exact shift fun y a z b => by
        simp [row,unitAt,sign,(mem_filter.mp a).2,(mem_filter.mp b).2]
        norm_num
    · exact shift fun y a z b => by
        simp [row,unitAt,sign,(mem_filter.mp a).2,(mem_filter.mp b).2]
  · exact shift fun y a _ _ => by simp [row,unitAt,(mem_filter.mp a).2]

#print axioms test_zero
#print axioms three_parts
end Bounds1178.Goodman
