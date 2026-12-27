import ErdosGraph3.LineStarGram

/-!
# Diagonal bounds for the centred support

The diagonal is one plus three times the row mass. These bounds
hold for any support time once r is between 1/3 and 17/50.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

theorem centre_range (x y : V) : -1 ≤ B.F x y ∧ B.F x y ≤ 2 := by
  unfold F
  constructor <;> linarith only [B.lo x y,B.hi x y]

theorem centre_sq (x y : V) : B.F x y ^ 2 = 1+3*B.S x y := by
  rcases B.binary x y with h|h <;> norm_num [F,h]

theorem gram_self (x : V) : B.Z x x = 1+3*B.size x := by
  unfold Z
  simp_rw [← pow_two,B.centre_sq]
  rw [Law.add,Law.const,Law.left,size]

theorem diag_upper (hr : r ≤ 17/50) : B.diagSq ≤ 4+9*gap r := by
  apply C.a.le
  intro x
  rw [B.gram_self]
  have h := pow_le_pow_left₀ (B.size_lo x) (B.size_hi x) 2
  have l := B.budget_nn
  unfold gap at l ⊢
  have d := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r-1/3 by linarith only [l])
  linarith only [d,h,B.size_hi x,l]

theorem diag_lower (hg : gap r ≤ 1/100) : 15/4 ≤ B.diagSq := by
  have h (x : V) : 12*B.size x ≤ B.Z x x ^ 2 := by
    rw [B.gram_self]
    linarith only [sq_nonneg (3*B.size x-1)]
  have m := C.a.mono h
  rw [Law.left,B.mean_size] at m
  have t := B.budget
  unfold gap at t hg
  unfold diagSq
  linarith only [m,t,hg,B.δ_eq,B.q_lo]

theorem gram_cap (hr : r ≤ 17/50) (x y : V) : B.Z x y ^ 2 ≤ 5 := by
  have l (u : V) : B.Z u u ≤ 21/10 := by
    rw [B.gram_self]
    linarith only [B.size_hi u,hr]
  have e (b : ℝ) (hb : b^2 = 1) : 0 ≤ B.Z x x+2*b*B.Z x y+B.Z y y := by
    unfold Z
    rw [← Law.left,← Law.add,← Law.add]
    apply C.a.nnE
    intro z
    have m := congrArg (fun t => t * (B.F y z)^2) hb
    linarith only [m,sq_nonneg (B.F x z+b*B.F y z)]
  have a : |B.Z x y| ≤ 21/10 := abs_le.mpr
    ⟨by linarith only [l x,l y,e 1 (by norm_num)],by linarith only [l x,l y,e (-1) (by norm_num)]⟩
  have m := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at m
  linarith only [m]

end Screen

#print axioms Screen.gram_self
#print axioms Screen.diag_upper
#print axioms Screen.diag_lower
#print axioms Screen.gram_cap
end Bounds934
