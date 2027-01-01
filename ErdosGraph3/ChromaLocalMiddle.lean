import ErdosGraph3.ChromaLocalClose

/-!
# Gain away from both endpoints

Write n = k + 1 + t and u = 2k − n. The guaranteed
average degree is at least k + tu/n. If t ≥ 2 and
both t and u exceed 4a, this is at least k + a.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

lemma gain (h : Critical G S k) (w : #S = k+1+t) (r : 2 ≤ t)
    (l : 4*a ≤ t) (q : 4*a ≤ 2*k-(#S:ℝ)) :
    (#S:ℝ)*((k+a)/2) ≤ mass G S := by
  have g : (#S:ℝ)*(k+t) ≤ 2*(mass G S:ℝ) + 2*t*(t+1) := by
    exact_mod_cast Separator.near_complete h w
  have v : (#S:ℝ) = k+1+t := by exact_mod_cast w
  have b : (2:ℝ) ≤ t := by exact_mod_cast r
  rcases le_or_gt 0 a with p|p
  · have s : (#S:ℝ) ≤ 3*t + (2*k-#S) := by linarith only [v,b]
    have i := mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α := ℝ) t)
    have j := mul_le_mul_of_nonneg_right l (show 0 ≤ 2*(k:ℝ)-#S by linarith only [q,p])
    have m := mul_le_mul_of_nonneg_left s p
    have e := congrArg (fun y : ℝ => y*t) v
    linarith only [i,j,m,g,e]
  have a' : (#S:ℝ)*k ≤ 2*(mass G S:ℝ) := by exact_mod_cast h.core_edges
  linarith only [a',mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (#S)) p.le]

variable [Fintype V]

theorem middle (h : Critical G S k) (w : #S = k+1+t) (r : 2 ≤ t)
    (l : 4*a ≤ t) (q : 4*a ≤ 2*k-(#S:ℝ)) :
    ((k:ℝ)+a)/2 * log 2 - log 2 / #S ≤ log (diagonalGraphRamsey G) :=
  dense_log S (Nat.zero_lt_of_lt h.long) (gain h w r l q)

#print axioms gain
#print axioms middle
end Bounds87.Dense
