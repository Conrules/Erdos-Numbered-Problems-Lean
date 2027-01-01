import ErdosGraph3.RamseyEquivalentJump

/-!
# Two-sided comparison for each fixed uniformity

Use the comparison at the actual upper target. For r at least
four the lower target is floor((k+1-2(r-4))/2). In particular a
linear triple lower bound with slope c gives a higher lower bound
of slope c/2 up to a constant that can depend on r and c.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86 Filter Real Topology Asymptotics
open scoped Classical

variable {i j k m n r : ℕ} {x y a b d : ℝ}
  {f g : ℕ → ℕ}

def halfTarget (r k : ℕ) := (k+1-2*(r-4))/2

lemma half_top (r : ℕ) : Tendsto (halfTarget r) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (2*m+2*r)] with k h
  unfold halfTarget
  omega

theorem sandwich (p : 4 ≤ r) (e : 0 < a) :
    ∀ᶠ k in atTop, L 3 (halfTarget r k)-a ≤ L r k ∧ L r k ≤ L 3 k+log 3+a := by
  have t := chain p (half_top r) tendsto_id (by
    filter_upwards [eventually_ge_atTop (2*r)] with k y
    change 2*halfTarget r k-1+2*(r-4) ≤ k
    unfold halfTarget
    omega) e
  filter_upwards [t,transfer (by omega : 3 ≤ r) e] with k x y
  exact ⟨sub_le_iff_le_add.mpr x,y⟩

theorem scale (p : 4 ≤ r) (e : 0 < a) (u : ∀ᶠ k in atTop, a*k ≤ L 3 k) (v : 0 < b) :
    ∀ᶠ k in atTop, (a/2)*k-a*(r-4:ℝ)-b ≤ L r k := by
  filter_upwards [sandwich p v,(half_top r).eventually u] with k w t
  have h : (k:ℝ)+8 ≤ 2*halfTarget r k + 2*r := by
    exact_mod_cast (show k+8 ≤ 2*halfTarget r k + 2*r by unfold halfTarget; omega)
  linarith only [w.1,t,mul_le_mul_of_nonneg_left h e.le]

theorem sufficient (p : 3 ≤ r) (h : Double) : Slope r := by
  rcases p.eq_or_lt with o|o
  · subst r
    exact double_iff_slope.mp h
  obtain ⟨c,e,u⟩ := double_iff_slope.mp h
  have cp : 0 < c/4 := by positivity
  refine ⟨_,cp,?_⟩
  filter_upwards [scale o e u zero_lt_one,absorb cp (c*(r-4:ℝ)+1)] with k x y
  linarith only [x,y]

#print axioms sandwich
#print axioms scale
#print axioms sufficient
end Bounds562.Rado
