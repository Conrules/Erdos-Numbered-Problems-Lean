import ErdosGraph3.LineFineHit
import ErdosGraph3.LineFineMask

/-!
# Variance bounds at short and long times

The sharper mask and affinity estimates are useful at the first
few even moments. They also improve the coefficient at all
sufficiently large diameters.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

theorem fine_each (hr : r ≤ 17/50) (j : ℕ) (x u v : V) :
    1-B.size x + (4*j+2)*B.patternGain x u v - (41/20)*B.bias x u v ^ 2 -
      ((9/2)*(4*j+2)^2)*B.maskErr x ≤
    4^j * ((9/8)*(C.energy (C.go j (C.mix (B.pair x u v))) -
      (9/4)*B.bias x u v ^ 2) + (81/4)*B.maskErr x) := by
  have a : 33/50 ≤ C.a.E (B.alive x) := by
    rw [B.alive_row]
    linarith only [B.size_hi x,hr]
  have h := C.fine_individual (B.pair x u v) (B.alive x) (B.alive_sq x)
    (B.pair_support x u v) (B.alive_hi x) (B.pair_energy_le x u v) a j
  rw [B.pair_energy] at h
  exact h

theorem fine_mean (hr : r ≤ 17/50) (j : ℕ) :
    1-B.s + (4*j+2)*C.star B.patternGain - (41/20)*B.spread -
      ((9/2)*(4*j+2)^2)*C.a.E B.maskErr ≤
    4^j * ((9/8)*B.testVar j + (81/4)*C.a.E B.maskErr) := by
  have h := C.star_mono (B.fine_each hr j)
  rw [C.star_sub,C.star_sub,C.star_add,C.star_root,Law.sub,Law.const,
    B.mean_size,C.star_left,C.star_left,C.star_left,C.star_root,C.star_left,
    C.star_add,C.star_left,C.star_sub,C.star_left,C.star_left,C.star_root] at h
  exact h

theorem fine_lower (hr : r ≤ 17/50) (j : ℕ) :
    1-r - (41/20)*B.spread - (5*(4*j+2)+(9/2)*(4*j+2)^2)*gap r ≤
      4^j * ((9/8)*B.testVar j + (81/4)*gap r) := by
  have a := mul_le_mul_of_nonneg_left B.pattern_gain (show (0:ℝ) ≤ 4*j+2 by positivity)
  have b := mul_le_mul_of_nonneg_left B.mask_mean (sq_nonneg (4*(j:ℝ)+2))
  have c := mul_le_mul_of_nonneg_left B.mask_mean (show (0:ℝ) ≤ 4^j by positivity)
  linarith only [B.fine_mean hr j,a,b,c,B.δ_eq,B.δ_lo]

theorem fine_upper {j k i : ℕ} (hw : W.Realizes k) (hi : 2*j=k+i)
    {b : ℝ} (hb : 0 ≤ b) (hc : b ≤ 1/24) :
    b*B.testVar j ≤ (3/2)*b^2*B.spread + 3*gap r := by
  have h := B.fine_hit i hb hc
  have h' := B.fine_hit (i+1) hb hc
  have g := mul_nonneg (mul_nonneg hb B.budget_nn) B.spread_nn
  have p := mul_nonneg (sq_nonneg b) B.spread_nn
  have n := B.budget_nn
  have a : (2*r)*(b*B.testVar j) ≤ b^2*B.spread+2*gap r := by
    rw [testVar,B.hit_form hw hi]
    unfold gap at h h' g ⊢
    linarith only [h,h',g]
  have rlo : 1/3 ≤ r := by unfold gap at n; linarith only [n]
  by_cases he : 0 ≤ b*B.testVar j
  · have y := mul_le_mul_of_nonneg_right rlo he
    linarith only [a,y]
  linarith only [he,p,n]

def shortCost (j : ℕ) : ℝ := 5*(4*j+2)+(9/2)*(4*j+2)^2+(81/4)*4^j

theorem fine_trade {j k i : ℕ} (hw : W.Realizes k) (hi : 2*j=k+i)
    (hr : r ≤ 17/50) {u : ℝ} (hu : 0 ≤ u) (hc : 24*u ≤ 4^j) :
    u*(33/50) ≤ u*(41/20+(27/16)*u)*B.spread +
      (u*shortCost j + (27/8)*16^j)*gap r := by
  have ha : (0:ℝ) < 4^j := by positivity
  let b := u/4^j
  have e : u=b*4^j := (div_mul_cancel₀ _ ha.ne').symm
  have hb : b ≤ 1/24 := by unfold b; rw [div_le_iff₀ ha]; linarith only [hc]
  have m := mul_le_mul_of_nonneg_left (B.fine_lower hr j) hu
  have y := mul_le_mul_of_nonneg_left (B.fine_upper hw hi
    (show 0 ≤ b by unfold b; positivity) hb) (sq_nonneg ((4:ℝ)^j))
  have a := mul_le_mul_of_nonneg_left hr hu
  rw [e] at a m ⊢
  unfold shortCost
  rw [show (16:ℝ)^j=(4^j)^2 by rw [← pow_mul,mul_comm j,pow_mul]; norm_num]
  linarith only [m,y,a]

end Screen

#print axioms Screen.fine_lower
#print axioms Screen.fine_upper
#print axioms Screen.fine_trade
end Bounds934
