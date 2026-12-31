import ErdosGraph3.HyperRamseyProfile

/-!
# A common lower bound for growing and fixed uniformities

The coefficient depends continuously on the limiting fraction
of the target occupied by one edge. In particular every sublinear
uniformity sequence retains the same normalized constant 1/e.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

open Topology

lemma profile_limit (h : x < 1) : ContinuousAt profile x := by
  have s : 1-x ≠ 0 := (sub_pos.mpr h).ne'
  unfold profile
  fun_prop

theorem varying (s : ℕ → ℕ) (p : ∀ᶠ k in atTop, 0 < s k)
    (h : Tendsto (fun k => (s k:ℝ)/k) atTop (𝓝 x)) (u : x < 1)
    (b : a < profile x) : ∀ᶠ k in atTop, a < normalized (s k) k := by
  have v := h.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at v
  have w := (profile_limit u).tendsto.comp h
  filter_upwards [p,v.eventually (gt_mem_nhds u),
    w.eventually (lt_mem_nhds b),eventually_gt_atTop (0:ℕ)] with k e t l g
  change (s k:ℝ)/k + 1/k < 1 at t
  rw [←add_div,div_lt_one (by positivity)] at t
  have j : s k + 1 < k := by exact_mod_cast t
  exact lt_trans l (density_bound e (by omega))

theorem sublinear (s : ℕ → ℕ) (p : ∀ᶠ k in atTop, 0 < s k)
    (h : Tendsto (fun k => (s k:ℝ)/k) atTop (𝓝 0)) (b : a < 1/exp 1) :
    ∀ᶠ k in atTop, a < normalized (s k) k :=
  varying s p h (by norm_num) (by simpa [profile] using b)

theorem fixed (pr : 0 < r) (b : a < 1/exp 1) :
    ∀ᶠ k in atTop, a < normalized r k :=
  sublinear (fun _ => r) (Eventually.of_forall (fun _ => pr))
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) b

#print axioms profile_limit
#print axioms varying
#print axioms sublinear
#print axioms fixed
end Bounds562
