import ErdosGraph3.ErdosRadoLog

/-!
# Propagating a constant through iterated logarithms

Taking a further logarithm sends any bounded additive loss to zero
as the smaller argument tends to infinity. The estimates here are
one-sided and do not assume that any Ramsey growth rate converges.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86
open scoped Classical

open Filter Real Topology
variable {i j k m n r : ℕ} {x y a b d : ℝ}

variable {f g : ℕ → ℝ}

lemma squeeze_log (u : 0 < x) (v : 0 < y) (h : x ≤ y+d) :
    log x ≤ log y + d/y := by
  have l := log_le_sub_one_of_pos (div_pos u v)
  rw [log_div u.ne' v.ne'] at l
  have b : x/y ≤ 1+d/y := by
    rw [←div_self v.ne',←add_div]
    exact div_le_div_of_nonneg_right h v.le
  linarith only [l,b]

lemma smooth (p : Tendsto f atTop atTop) (q : Tendsto g atTop atTop)
    (h : ∀ᶠ k in atTop, f k ≤ g k+d) (u : 0 < a) :
    ∀ᶠ k in atTop, log (f k) ≤ log (g k)+a := by
  have t : Tendsto (fun k => d/g k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop q
  filter_upwards [p.eventually (eventually_gt_atTop 0),q.eventually (eventually_gt_atTop 0),
    h,t.eventually (gt_mem_nhds u)] with k i j l v
  exact (squeeze_log i j l).trans (add_le_add le_rfl v.le)

lemma iter_top (p : Tendsto f atTop atTop) (m : ℕ) :
    Tendsto (fun k => log^[m] (f k)) atTop atTop := by
  induction m with
  | zero => exact p
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact tendsto_log_atTop.comp ih

lemma smooth_many (p : Tendsto f atTop atTop) (q : Tendsto g atTop atTop)
    (h : ∀ᶠ k in atTop, f k ≤ g k+d) (u : 0 < a) (m : ℕ) :
    ∀ᶠ k in atTop, log^[m+1] (f k) ≤ log^[m+1] (g k)+a := by
  induction m with
  | zero => exact smooth p q h u
  | succ m ih =>
    have t := smooth (iter_top p (m+1)) (iter_top q (m+1)) ih u
    simpa only [Function.iterate_succ_apply' _ (m+1)] using t

#print axioms smooth
#print axioms smooth_many
end Bounds562.Rado
