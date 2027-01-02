import ErdosGraph3.StarCubicEstimate

/-!
# A quadratic cost for repeated incidences

Apply 7(h−1) ≤ h(h−1)+9 at vertices of small components.
Counting ordered pairs of neighbours gives an estimate
already effective at m=92.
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

lemma local_cost (x : V) :
    7*(hit G (solids G) x-1) ≤ hit G (solids G) x*(hit G (solids G) x-1) +
      144*(#(cell G x):ℝ)⁻¹ := by
  by_cases k : 16 < #(cell G x)
  · have v := h.remote x k
    have r : 0 ≤ hit G (solids G) x := by rw [hit_card]; positivity
    linarith only [v,mul_nonneg r (sub_nonneg.mpr v),
      mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr v),
      sq_nonneg (hit G (solids G) x-1),inv_pos.mpr (cell_pos G x)]
  have i : (#(cell G x):ℝ) ≤ 16 := by exact_mod_cast le_of_not_gt k
  have v := (inv_le_inv₀ (by norm_num) (cell_pos G x)).mpr i
  norm_num at v
  linarith only [v,sq_nonneg (hit G (solids G) x - 4)]

theorem few (l : 92 ≤ m) (u : ¬ IsSquare (m-3)) :
    5*(#(solids G):ℝ) ≤ 8*m := by
  have t := sum_le_sum (s := univ) (fun x _ => h.local_cost x)
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one,
    h.toNear.hits,sum_add_distrib,← mul_sum] at t
  have g := h.thin.pairs (solids G) univ
  have k := components h (by omega) u
  have b := h.solids_loose (by omega) u
  have p : (92:ℝ) ≤ m := by exact_mod_cast l
  rw [h.size] at t
  push_cast at t
  by_contra! f
  have e := mul_nonneg (sub_nonneg.mpr f.le) (sub_nonneg.mpr b)
  have w := mul_le_mul_of_nonneg_right f.le (Nat.cast_nonneg (α := ℝ) m)
  linarith only [t,g,k,e,w,p,f,
    mul_nonneg (sub_nonneg.mpr p) (Nat.cast_nonneg (α := ℝ) m)]

theorem tight (l : 92 ≤ m) (u : ¬ IsSquare (m-3)) :
    5*second G ≤ 16*m := by
  linarith only [h.few l u,h.second_trace]
end Frame
#print axioms Frame.few
#print axioms Frame.tight
end Bounds552.Cubic
