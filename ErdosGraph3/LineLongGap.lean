import ErdosGraph3.LineGrowth

/-!
# The support gap at all sufficiently large diameters

Let k be the number of steps defining the support and 2j the
least even integer at least k. As soon as 5 ≤ j, L = 1 works.
The same inequality holds for every L fitting the two block
conditions, including choices on the order of j / log j.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

theorem growth_ratio {j k i L b : ℕ} (hw : W.Realizes k) (hi : 2*j=k+i)
    (g : Growth j L b) (hr : r ≤ 17/50) (he : 30*16^j*gap r ≤ (L:ℝ)) :
    ((1+1/(L:ℝ))/16)*B.diagSq ≤ B.M C.K := by
  have l : (1:ℝ) ≤ L := by exact_mod_cast g.positive
  have e : 30*((4:ℝ)^j)^2*gap r ≤ L := by
    rw [← pow_mul,mul_comm j,pow_mul,show (4:ℝ)^2=16 by norm_num]
    exact he
  have a := small_product l g.allowable B.budget_nn e
  have m := B.trade hw hi g.start (Nat.cast_nonneg L) g.allowable
  have h := bias_minimum l hr e m
  exact ratio_minimum l B.budget_nn a h B.star_gram (B.diag_upper hr)

theorem growth_lower {j k i L b : ℕ} (hw : W.Realizes k) (hi : 2*j=k+i)
    (g : Growth j L b) (hr : r ≤ 17/50) (he : 30*16^j*gap r ≤ (L:ℝ)) :
    120*(L:ℝ) ≤ 16^j*B.rate j := by
  have z := B.rate_power (by positivity) (B.growth_ratio hw hi g hr he) j
  have n := B.diag_lower (show gap r ≤ 1/100 by unfold gap; linarith only [hr])
  have a := mul_le_mul g.factor n (by norm_num) (by positivity)
  have e := mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ 16^j by positivity)
  linarith only [a,e]

include B in
theorem gap_growth {j k i L b : ℕ} (hw : W.Realizes k) (hi : 2*j=k+i)
    (heven : i ≤ 1) (g : Growth j L b) (hr : r ≤ 17/50) :
    (L:ℝ) < 30*16^j*gap r := by
  by_contra! he
  have a := B.growth_lower hw hi g hr he
  have h := mul_le_mul_of_nonneg_left (B.rate_upper hw hi hr)
    (show (0:ℝ) ≤ 16^j by positivity)
  have m : (1:ℝ) ≤ L := by exact_mod_cast g.positive
  linarith only [h,a,m,he,parity_factor hi heven]

end Screen

#print axioms Screen.growth_ratio
#print axioms Screen.growth_lower
#print axioms Screen.gap_growth
end Bounds934
