import ErdosGraph3.LineCertificate
import ErdosGraph3.LineGrowth
import Mathlib.Tactic.FieldSimp

/-!
# Arithmetic for a larger saving at long times

For j ≥ 7 the unscaled terms in the variance comparison have
small cost relative to 4^j. We can afford an error budget
L/(5·16^j) by taking the scale u = 4L.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

theorem economies {j : ℕ} (hj : 7 ≤ j) :
    512*(j:ℝ) ≤ 4^j ∧ Screen.shortCost j ≤ 21*4^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num [Screen.shortCost]
  | succ j hj ih =>
    obtain ⟨a,b⟩ := ih
    have t : (7:ℝ) ≤ j := by exact_mod_cast hj
    unfold Screen.shortCost at b ⊢
    rw [Nat.cast_succ,pow_succ (4:ℝ) j]
    constructor
    · linarith only [t,a]
    linarith only [t,b,sq_nonneg ((j:ℝ)-7)]

theorem budget_eq (j L D : ℕ) (hd : 0 < D) :
    (D:ℝ)*16^j * budgetAt j L D = L := by
  rw [budgetAt,mul_div_cancel₀ _ (by positivity)]

theorem short_products {u A e : ℝ} (hu : 1 ≤ u) (ha : 512*u ≤ A)
    (he : 0 ≤ e) (et : 5*A^2*e = u) :
    2560*A*e ≤ 1 ∧ 10000*u*e ≤ 1 ∧ e ≤ 1/1000 := by
  have hp : 0 < A := by linarith only [ha,hu]
  have t : 2560*A*e ≤ 1 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [ha,et]
  have c := mul_le_mul_of_nonneg_right ha he
  have h := mul_le_mul_of_nonneg_right hu he
  refine ⟨t,?_,?_⟩ <;> linarith only [t,c,h,he]

theorem force_wide {u A e x : ℝ} (hu : 1 ≤ u)
    (he : 0 ≤ e) (et : 5*A^2*e = u) (h : 2560*A*e ≤ 1)
    (hx : x ≤ 21*A) :
    4*u*(41/20+(27/16)*(4*u))*(1/(19*u)) +
      (4*u*x+(27/8)*A^2)*e ≤ 4*u*(33/50) := by
  have p : 0 < u := by linarith only [hu]
  have q := mul_le_mul_of_nonneg_right hx (mul_nonneg p.le he)
  have t := mul_le_mul_of_nonneg_left h p.le
  have a : 4*u*(41/20+(27/16)*(4*u))*(1/(19*u)) =
      (4/19)*(41/20+(27/16)*(4*u)) := by field_simp
  rw [a]
  linarith only [q,t,et,hu]

#print axioms economies
#print axioms budget_eq
#print axioms short_products
#print axioms force_wide
end Bounds934
