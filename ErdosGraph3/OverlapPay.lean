import ErdosGraph3.OverlapDrift

/-!
# Charging for the newly occupied site

A centred change f may be accompanied by a nonnegative extra charge g.
Pay six times the average extra charge in the exponent. The elementary
estimate works with one-sided control on f.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

lemma exp_extra {x y : ℝ} (h : x ≤ 1) (p : 0 ≤ y) (q : y ≤ 1) :
    exp (x+y) ≤ exp x + 6*y := by
  have a : exp x ≤ 3 :=
    (Real.exp_le_exp.mpr h).trans ((exp_upper le_rfl).trans (by norm_num))
  have b : exp y ≤ 1 + 2*y := by nlinarith [exp_upper q]
  rw [exp_add]
  linarith only [mul_le_mul_of_nonneg_left b (exp_pos x).le,mul_le_mul_of_nonneg_right a p]

namespace Law
variable {V : Type*} {B : Finset V} {P : Law B} {f g u : V → ℝ} {b c δ : ℝ}

lemma extra (hf : ∀ z ∈ B, f z ≤ 1) (hg : ∀ z ∈ B, 0 ≤ g z ∧ g z ≤ 1)
    (hc : 0 ≤ c) (inc : P.avg (fun z => exp (f z)) ≤ exp c)
    (pay : 6*P.avg g ≤ δ) : P.avg (fun z => exp (f z + g z)) ≤ exp (c + δ) := by
  have e : P.avg (fun z => exp (f z + g z)) ≤
      P.avg (fun z => exp (f z) + 6*g z) :=
    P.mono fun z hz => exp_extra (hf z hz) (hg z hz).1 (hg z hz).2
  have p : 0 ≤ P.avg g := sum_nonneg fun z hz => mul_nonneg (P.nonneg z hz) (hg z hz).1
  have dp : 0 ≤ δ := by linarith
  rw [P.add,P.mul] at e
  rw [exp_add]
  linarith only [e,inc,pay,mul_le_mul_of_nonneg_left (add_one_le_exp δ) (exp_pos c).le,
    mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr hc) dp]

lemma pay (inc : P.avg (fun z => exp (f z)) ≤ exp c)
    (charge : ∀ z ∈ B, u z ≤ b - c + f z) :
    P.avg (fun z => exp (u z)) ≤ exp b := by
  calc
    _ ≤ P.avg (fun z => exp (b - c) * exp (f z)) := by
      apply P.mono
      intro z hz
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (charge z hz)
    _ ≤ exp (b - c) * exp c := by rw [P.mul]; exact mul_le_mul_of_nonneg_left inc (exp_pos _).le
    _ = _ := by rw [← Real.exp_add,sub_add_cancel]

end Law

#print axioms Law.extra
#print axioms Law.pay
end Bounds567.Packing
