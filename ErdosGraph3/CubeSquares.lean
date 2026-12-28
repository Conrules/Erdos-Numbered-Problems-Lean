import ErdosGraph3.CubeEdits

/-!
# From square rates to actual counts

For any two distinct axes only one ordering is used. The lower
word fixes the remaining bits and determines a unique geometric
square. Only the edges of the square are tested.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph
variable {n : ℕ} {H : Graph n}

/-- Count full coordinate squares, choosing the increasing order of
the two axes and the vertex where both bits are zero. -/
def squareCount (H : Graph n) : ℕ :=
  ∑ i, ∑ j, (univ.filter (full (edgeRule H) i j)).card

theorem rate_count (H : Graph n) (i j : Fin n) :
    (2 : ℝ)^n * sqRate (edgeRule H) i j =
      ((univ.filter (full (edgeRule H) i j)).card : ℝ) := by
  rw [sqRate,scale_mean]
  simp only [ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem square_identity (H : Graph n) :
    (2 : ℝ)^n * pairs (sqRate (edgeRule H)) univ = squareCount H := by
  simp only [pairs,mul_sum,rate_count,squareCount,Nat.cast_sum]

theorem squareCount_zero (h : ¬ cycleGraph 4 ⊑ H) : squareCount H = 0 := by
  have e (i j : Fin n) : (univ.filter (full (edgeRule H) i j)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨lt,ni,nj,a,b,c,d⟩ := (mem_filter.mp hx).2
    exact edge_square_free h _ (mem_univ i) _ (mem_univ j) lt x ni nj a b c d
  simp [squareCount,e]

theorem cycle_of_positive_squares (h : 0 < squareCount H) : cycleGraph 4 ⊑ H := by
  by_contra q
  exact h.ne' (squareCount_zero q)

#print axioms square_identity
#print axioms cycle_of_positive_squares
end Bounds86
