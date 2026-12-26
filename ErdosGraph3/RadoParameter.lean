import ErdosGraph3.RadoBipartite
import Mathlib.Tactic.NormNum

/-!
# Parameter choice in the bipartite inequality

Let rho be the larger solution to rho = 2 + log rho.
Any s >= 3 with 2 + log s <= s will do. Below we record a
rational choice very slightly above rho by bounding exp(s-2)
from below with fourteen terms of its power series.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset Real
open scoped Classical
variable {V : Type} {G : V → V → Prop} {A B R : Finset V} {x : V} {t s y : ℝ}

def coeff : ℝ := 3.146193221

set_option maxHeartbeats 2000000 in
theorem coeff_log : 2 + log coeff ≤ coeff := by
  have p : 0 < coeff := by norm_num [coeff]
  rw [add_comm,← le_sub_iff_add_le,Real.log_le_iff_le_exp p]
  apply le_trans _ (Real.sum_le_exp_of_nonneg (show 0 ≤ coeff-2 by norm_num [coeff]) 14)
  norm_num [coeff,Finset.sum_range_succ,Nat.factorial]

theorem ratio (a : Independent G A) (b : Independent G B) (d : Disjoint A B)
    (ht : 0 < t) (small : t ≤ 1) (hs : 3 ≤ s) (ls : 2 + log s ≤ s) :
    2 * (Z G (A ∪ B) t * log (Z G (A ∪ B) t)) ≤
    s*(1+2*t)*Y G (A ∪ B) t := by
  have sp : 0 < s := by linarith
  have lp : 0 < s-1-t := by linarith
  have q : 1+t+log s ≤ (s-1-t)*(1+2*t) := by
    have h : 0 ≤ s-2-t := by linarith
    linarith only [ls,mul_nonneg ht.le h]
  apply le_of_mul_le_mul_left _ lp
  have u := mul_nonneg sp.le (Y_nonneg G (A ∪ B) ht.le)
  linarith only [bipartite a b d ht sp,mul_le_mul_of_nonneg_left q u]

theorem ratio_rim (nt : ¬ Triangle G) (neigh : ∀ y ∈ R, Touch G x y)
    (ht : 0 < t) (small : t ≤ 1) (hs : 3 ≤ s) (ls : 2 + log s ≤ s) :
    2 * (Z G R t * log (Z G R t)) ≤ s*(1+2*t)*Y G R t := by
  obtain ⟨A,B,e,d,a,b⟩ := split_neighbours nt x neigh
  rw [← e]
  exact ratio a b d ht small hs ls

theorem local_test (nt : ¬ Triangle G) (neigh : ∀ y ∈ R, Touch G x y)
    (ht : 0 < t) (small : t ≤ 1) (hs : 3 ≤ s) (ls : 2 + log s ≤ s) (hy : 0 < y) :
    (1+log y)*(t + Z G R t) ≤ (1+log y + y/t)*t + (s*(1+2*t)/2)*Y G R t := by
  have r := ratio_rim nt neigh ht small hs ls
  have p := tangent (Z_pos G R ht) hy
  linarith only [r,p,div_mul_cancel₀ y ht.ne']

#print axioms coeff_log
#print axioms local_test
end Bounds112.HardCore
