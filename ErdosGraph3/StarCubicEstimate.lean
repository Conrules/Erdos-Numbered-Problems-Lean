import ErdosGraph3.StarCubicSmall

/-!
# Reducing the second mixed trace to linear order

There are at most m+1 defect components when m−3 is
nonsquare. The first estimate counts the complete ones.
The second uses that a vertex seeing two of them must lie
in a component of bounded size. A quadratic majorant and
a count of two-edge paths control the exceptional vertices.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

namespace Frame
variable (h : Frame G m)

include h

lemma solids_loose (l : 3 < m) (u : ¬ IsSquare (m-3)) :
    (#(solids G):ℝ) ≤ 4*((m:ℝ)+1) := by
  have t : ∑ x, (if Solid G x then (1:ℝ) else 0) ≤
      ∑ x, 4 * (#(cell G x):ℝ)⁻¹ := by
    apply sum_le_sum
    intro x _
    split
    next q =>
      rw [solid_cell q,h.block_size]
      norm_num
    positivity
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at t
  exact t.trans (mul_le_mul_of_nonneg_left (components h l u) (by norm_num))

lemma pointwise (x : V) :
    200 * hit G (solids G) x ≤ 200 + hit G (solids G) x ^ 2 +
      160000 * (#(cell G x):ℝ)⁻¹ := by
  by_cases k : 16 < #(cell G x)
  · linarith only [h.remote x k,sq_nonneg (hit G (solids G) x),inv_pos.mpr (cell_pos G x)]
  have i : (#(cell G x):ℝ) ≤ 16 := by exact_mod_cast le_of_not_gt k
  have v := (inv_le_inv₀ (by norm_num) (cell_pos G x)).mpr i
  norm_num at v
  linarith only [v,sq_nonneg (hit G (solids G) x - 100)]

theorem solids_bound (l : 8192 ≤ m) (u : ¬ IsSquare (m-3)) :
    4*(#(solids G):ℝ) ≤ 5*m := by
  have t := sum_le_sum (s := univ) (fun x _ => h.pointwise x)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    h.toNear.hits,← mul_sum] at t
  rw [h.size] at t
  push_cast at t
  have e := components h (by omega) u
  have b := h.solids_loose (by omega) u
  have y := h.toNear.hit_square (solids G)
  have w : (8192:ℝ) ≤ m := by exact_mod_cast l
  have v := mul_le_mul b (add_le_add_left b (m:ℝ)) (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+1 by positivity)
  linarith only [t,e,y,v,w,mul_nonneg (sub_nonneg.mpr w) (Nat.cast_nonneg (α := ℝ) m)]

theorem sharp_second (l : 8192 ≤ m) (u : ¬ IsSquare (m-3)) :
    2*second G ≤ 5*m := by
  linarith only [h.second_trace,h.solids_bound l u]
end Frame
#print axioms Frame.solids_loose
#print axioms Frame.solids_bound
#print axioms Frame.sharp_second
end Bounds552.Cubic
