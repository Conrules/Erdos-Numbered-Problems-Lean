import ErdosGraph3.CubeDenseExact

/-!
# The universal lower curve from the degree identity

If the edge density is at least p ≥ 1/2 then the number of
squares, multiplied by eight and divided by 2^n, is at least
(3p² - 2p)n² - pn. This numerical estimate is useful in the
dense range. Here it follows before integer rounding.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Dense

variable {n m a : ℕ} {f : Rules (Fin n)} {H : Graph n}

variable {p η : ℝ}

def curve (p : ℝ) := 3*p^2-2*p

theorem edge_shift (hn : 0 < n) (h : H ≤ cube n) :
    p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) ↔ mean (edgeRule H) ≤ (1-p)*n := by
  rw [← edge_test h,show (2:ℝ)^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hn]]
  constructor <;> intro e <;> linarith only [e]

theorem slope_real (hn : 0 < n) (hp : 1/2 ≤ p) :
    0 ≤ 4*(n:ℝ) - 1 - 6*((1-p)*n) := by
  have e : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [e,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) n)]

theorem lower_rate (hn : 0 < n) (h : H ≤ cube n) (hp : 1/2 ≤ p)
    (e : p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    curve p * n^2 - p*n ≤ 8*pairs (sqRate (edgeRule H)) univ := by
  let g := edgeRule H
  have t := mul_nonneg (slope_real hn hp) (sub_nonneg.mpr ((edge_shift hn h).mp e))
  have v : mean g ^ 2 ≤ second g := (uniform _).sq _
  rw [count (edge_blind H)]
  unfold curve
  dsimp [g] at v
  linarith only [t,v,sq_nonneg (mean (edgeRule H) - (1-p)*n),residue_sum_nn (edgeRule H)]

theorem lower_curve (hn : 0 < n) (h : H ≤ cube n) (hp : 1/2 ≤ p)
    (e : p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    (2:ℝ)^n * (curve p * n^2 - p*n) ≤ 8*squareCount H := by
  rw [← square_identity,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (lower_rate hn h hp e) (by positivity)

theorem from_rate {v : ℝ} (H : Graph n) :
    (2:ℝ)^n * (v*n*((n:ℝ)-1)) ≤ 8*squareCount H ↔
      v*squareCount (cube n) ≤ (squareCount H : ℝ) := by
  have w := congrArg (fun y => v*y) (all_squares n)
  constructor <;> intro e <;> linarith only [w,e]

theorem lower_band (hn : 0 < n) (h : H ≤ cube n) (hp : 1/2 ≤ p)
    (e : p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) (l : 1 ≤ η*((n:ℝ)-1)) :
    (curve p - η)*squareCount (cube n) ≤ (squareCount H : ℝ) := by
  apply (from_rate H).mp
  refine le_trans ?_ (lower_curve hn h hp e)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a : p - curve p ≤ 1 := by
    unfold curve
    linarith only [sq_nonneg (p-1/2)]
  linarith only [mul_le_mul_of_nonneg_right (a.trans l) (Nat.cast_nonneg (α := ℝ) n)]

end Dense

#print axioms Dense.edge_shift
#print axioms Dense.lower_rate
#print axioms Dense.lower_curve
#print axioms Dense.lower_band
end Bounds86
