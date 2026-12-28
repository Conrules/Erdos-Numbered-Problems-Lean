import ErdosGraph3.CubeFlagsEvaluate
import ErdosGraph3.CubeDenseCurve

/-!
# A general certificate for cube edge and square counts

Each valid representation yields A times the probability of
a filled square, with replacement, at least B times the edge
density minus C. The diagonal is paid exactly by the edge count.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Flags

variable {n L A B C : ℕ} {T : Test} {l : Factors} {H : Graph n} {p : ℝ}

open Bounds86.Dense

theorem paid (r : Represents T L A B C l) (v : Valid T L) (hn : 0 < n)
    {g : Rules (Fin n)} (h : Blind univ g) :
    B * (n:ℝ) * (n - mean g) ≤ A * pairs (whole g) univ + C * (n:ℝ)^2 := by
  have a := Flags.lower v h
  rw [Fintype.card_fin] at a
  have b : 0 ≤ triples (gain l g) := sum_nonneg fun i _ => gain_nn _ _ i
  have u : 0 ≤ 2 * (n:ℝ) * ((A:ℝ) * pairs (whole g) univ -
      B * n * (n - mean g) + C * n^2) := by
    rw [← triple_eq r]
    exact add_nonneg (sub_nonneg.mpr a) b
  have s := nonneg_of_mul_nonneg_right u (by positivity : (0:ℝ) < 2*n)
  linarith only [s]

theorem count (r : Represents T L A B C l) (v : Valid T L) (hn : 0 < n) (h : H ≤ cube n) :
    2*B*n*H.edgeSet.ncard ≤ A*(8*squareCount H + 2*H.edgeSet.ncard) + C*n^2*2^n := by
  have u := paid r v hn (edge_blind H)
  rw [← square_sum (edge_blind H)] at u
  have t : 2*(B:ℝ)*n*H.edgeSet.ncard ≤
      A*(8*(squareCount H : ℝ) + 2*H.edgeSet.ncard) + C*(n:ℝ)^2*2^n := by
    rw [← square_identity,show 2*(B:ℝ)*n*H.edgeSet.ncard =
      B*n*(2*(H.edgeSet.ncard:ℝ)) by ring,edge_count h]
    linarith only [mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ 2^n)]
  exact_mod_cast t

theorem density (r : Represents T L A B C l) (v : Valid T L) (hn : 0 < n) (h : H ≤ cube n)
    (ba : A ≤ B*n) (e : p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    (2:ℝ)^n * (((B:ℝ)*p - C)*n^2 - A*p*n) ≤ A*8*(squareCount H : ℝ) := by
  have u := paid r v hn (edge_blind H)
  rw [← square_sum (edge_blind H)] at u
  have t := mul_nonneg (sub_nonneg.mpr (show (A:ℝ) ≤ B*n by exact_mod_cast ba))
    (sub_nonneg.mpr ((edge_shift hn h).mp e))
  rw [← square_identity,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [t,u]

end Flags

#print axioms Flags.paid
#print axioms Flags.count
#print axioms Flags.density
end Bounds86
