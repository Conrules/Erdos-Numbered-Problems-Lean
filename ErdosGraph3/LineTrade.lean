import ErdosGraph3.LineLongUpper

/-!
# Trade-off between the error budget and the mean square bias

Set A = 4^j and b = u/A. If the error budget is small compared
with u/A², the mean square bias must be large. This argument
holds at any even time at least the support time.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

theorem trade_scalar {A e r w u b v d : ℝ}
    (ha : 0 < A) (he : 0 ≤ e) (hu : 0 ≤ u) (hb : u = b*A)
    (hl : 1-r - 4*w - d*e ≤ A*(2*v+(9/2)*e))
    (hh : b*v ≤ (9/4)*b^2*w + 3*e)
    (hd : d+(9/2)*A ≤ 6*A)
    (hc : 24*u ≤ A) :
    u*(1-r) ≤ u*(4+(9/2)*u)*w+(25/4)*A^2*e := by
  have i := mul_le_mul_of_nonneg_left hl hu
  have h := mul_le_mul_of_nonneg_left hh (sq_nonneg A)
  have a := mul_le_mul_of_nonneg_right hd (mul_nonneg hu he)
  have c := mul_le_mul_of_nonneg_right hc (mul_nonneg ha.le he)
  rw [hb] at i a c ⊢
  linarith only [i,h,a,c]

theorem time_cost (j : ℕ) (hj : 5 ≤ j) :
    5*(4*(j:ℝ)+2)+(9/4)*(4*j+2)^2+(9/2)*4^j ≤ 6*4^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h : (5:ℝ) ≤ j := by exact_mod_cast hj
    rw [Nat.cast_succ,pow_succ (4:ℝ) j]
    linarith only [h,ih,sq_nonneg ((j:ℝ)-5)]

theorem trade {j k i : ℕ} (hw : W.Realizes k) (hi : 2*j=k+i)
    (hj : 5 ≤ j) {u : ℝ} (hu : 0 ≤ u) (hc : 24*u ≤ 4^j) :
    u*(1-r) ≤ u*(4+(9/2)*u)*B.spread + (25/4)*(4^j)^2*gap r := by
  have ha : (0:ℝ) < 4^j := by positivity
  have hb : u/4^j ≤ 1/24 := by rw [div_le_iff₀ ha]; linarith only [hc]
  exact trade_scalar ha B.budget_nn hu (div_mul_cancel₀ u ha.ne').symm
    (B.long_lower j) (B.long_upper hw hi (by positivity) hb)
    (time_cost j hj) hc

end Screen

#print axioms Screen.time_cost
#print axioms Screen.trade
end Bounds934
