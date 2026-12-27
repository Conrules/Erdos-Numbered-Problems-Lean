import ErdosGraph3.LineScreen

/-!
# Weighted local error away from the two-step support

The last inequality is the weighted estimate used below. If
a is the mean of l and r and b is half their absolute difference,
a+b ≤ 1 implies 4ab ≤ 1. This controls the cubic mixed term
and saves a factor of two in the weighted mean-square bound.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

private theorem one_side {l r u : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ll : l ≤ 1) (rr : r ≤ 1) (lu : l ≤ u) (ru : r ≤ u) :
    let g := 3*((l+r)/2)-1-2*l*r
    let h := 3/2*u - (1/4)*(l+r) - 1/2
    g ≤ u-1/2 ∧
    g + (1/2)*((l-1/2)^2+(r-1/2)^2) ≤ h ∧
    g + (l*(l-1/2)^2+r*(r-1/2)^2) ≤ h := by
  dsimp only
  let a := (l+r)/2
  let b := |l-r|/2
  have eq : a^2-b^2 = l*r := by
    unfold a b
    rw [div_pow,div_pow,sq_abs]
    ring
  have hb : 0 ≤ b := by unfold b; positivity
  have h1 : a+b ≤ 1 := by
    unfold a b
    rcases le_total l r with h|h
    · rw [abs_of_nonpos (by linarith : l-r ≤ 0)]
      linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ l-r)]
    linarith
  have h2 : b ≤ 1/2 := by
    unfold b
    have : |l-r| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  have h3 : a+b ≤ u := by
    unfold a b
    rcases le_total l r with h|h
    · rw [abs_of_nonpos (by linarith : l-r ≤ 0)]
      linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ l-r)]
    linarith
  have cap : 4*a*b ≤ 1 := by
    have z : 0 ≤ a+b := by unfold a; positivity
    linarith only [sq_nonneg (a-b),pow_le_pow_left₀ z h1 2]
  have bs := mul_le_mul_of_nonneg_left h2 hb
  have ha : a ≤ 1 := by linarith
  have one : 3*a-1-2*l*r ≤ u-1/2 := by
    linarith only [eq,h3,bs,sq_nonneg (a-1/2)]
  have e : (1/2)*((l-1/2)^2+(r-1/2)^2) = (a-1/2)^2 + b^2 := by
    unfold a at eq ⊢
    linarith only [eq]
  have f : l*(l-1/2)^2+r*(r-1/2)^2 = 2*a*(a-1/2)^2+(6*a-2)*b^2 := by
    have k := congrArg (fun x => (6*a-2)*x) eq
    unfold a at k ⊢
    linarith only [k]
  have ax : a = (l+r)/2 := rfl
  rw [e,f]
  refine ⟨one,?_,?_⟩
  · linarith only [eq,h3,bs,sq_nonneg (a-1/2),ax]
  have h4 := mul_le_mul_of_nonneg_right cap hb
  have h5 := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (a-1/2))
  linarith only [eq,h3,h4,h5,ax]

theorem local_error {l r u t : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (ll : l ≤ 1) (rr : r ≤ 1)
    (lu : l ≤ u) (ru : r ≤ u) (bin : t = 0 ∨ t = 1) :
    let g := (1-t)*(3*((l+r)/2)-1-2*l*r)
    let h := 3/2*u - (1/4)*(l+r) - (1/2)*(1-t)
    let e := 3*(l-(1-t)/2)
    let e' := 3*(r-(1-t)/2)
    g + t*l ≤ u-(1/2)*(1-t) ∧
    g + (1/18)*(e^2+e'^2) ≤ h ∧
    g + t*l + (1/9)*((1-t)*l*e^2+(1-t)*r*e'^2) ≤ h := by
  dsimp only
  rcases bin with h|h
  · rw [h]
    obtain ⟨a,b,c⟩ := one_side hl hr ll rr lu ru
    exact ⟨by linarith only [a],by linarith only [b],by linarith only [c]⟩
  rw [h]
  have a := mul_le_mul_of_nonneg_left ll hl
  have b := mul_le_mul_of_nonneg_left rr hr
  refine ⟨by linarith only [lu],?_,?_⟩
  · linarith only [a,b,lu,ru]
  linarith only [lu,ru]

#print axioms local_error
end Bounds934
