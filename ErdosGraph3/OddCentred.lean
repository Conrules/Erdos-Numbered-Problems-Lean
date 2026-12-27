/-
Adapted for Lean 4.33 from the work of Cinna Davis and contributors.
https://itsdavis.com/solved-conjectures/results/erdos-609-short-odd-cycles/
https://github.com/1337isnot1337/solved-conjectures/blob/72c892f97425dbcf7a530ef2821029882df6e763/lean/Conjectures/Erdos609ShortOddCycles/Dimension.lean
Upstream blob a8c46626cef9fdf60c854e567cdd3e03402d8433

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import ErdosGraph3.OddMixed

/-!
# Removing the diagonal before taking absolute values

For any Gram correction with zero off-diagonal blocks, the
cross terms for nonempty colour sets give exactly the negative
of the original cross term. Polarization estimates the former
in terms of two products of local costs.
-/

namespace Bounds609
open Matrix Finset

variable {ι I V : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]
  (P : ι → V → Matrix I I ℝ) (hPs : ∀ i x, (P i x)ᵀ = P i x)
  (hPi : ∀ i x, P i x * P i x = P i x)
  (α β : ι → V → Matrix I I ℝ) (r d : ι → V → ℝ)
  (hα : ∀ i x, Bnd (α i x) (r i x)) (hβ : ∀ i x, Bnd (β i x) (r i x))
  (hr : ∀ i x, 0 ≤ r i x) (hd : ∀ i x, 0 ≤ d i x)
  (hab : ∀ i x, Bnd (P i x * (α i x)ᵀ * β i x * P i x) ((d i x)^2))
  (Ωs : Finset I) (hΩ : 0 < Ωs.card)
  (htr : ∀ i x, ∑ a ∈ Ωs, P i x a a = (Ωs.card : ℝ) / 2)
  (hoff : ∀ x y, x ≠ y → Lf P α β x y = 0)
  (htot : ∀ x, (∏ i, (1 + 2*r i x) - 1) + (∏ i, (1 + 2*d i x) - 1) ≤ 99/100)

def cross (w : V → (ι → I) → ℝ) (S : Finset ι) : ℝ :=
  (∑ x, piece P α S x (w x)) ⬝ᵥ (∑ x, piece P β S x (w x)) -
    ∑ x, piece P α S x (w x) ⬝ᵥ piece P β S x (w x)

include hPs hPi

theorem cross_eq (hz : ∀ x y, x ≠ y → Lf P α β x y = 0)
    (w : V → (ι → I) → ℝ) (hw : ∀ x, Pk P x *ᵥ w x = w x) :
    ∑ S ∈ ({∅}ᶜ : Finset (Finset ι)), cross P α β w S =
        ∑ x, w x ⬝ᵥ w x - (∑ x, w x) ⬝ᵥ (∑ x, w x) := by
  have ht : ∑ S, cross P α β w S = 0 := by
    unfold cross piece
    rw [sum_sub_distrib,← sum_expand P hPs hPi α β hz w hw,sub_eq_zero,sum_comm]
    exact sum_congr rfl fun x _ => pair_expand P hPs hPi α β x x _ _ (hw x) (hw x)
  rw [Fintype.sum_eq_add_sum_compl (∅ : Finset ι)] at ht
  have h0 : cross P α β w ∅ =
      (∑ x, w x) ⬝ᵥ (∑ x, w x) - ∑ x, w x ⬝ᵥ w x := by
    simp only [cross,piece,Qs_empty P hPs hPi,As_empty,one_mulVec,hw]
  rw [h0] at ht
  linarith

include hα hβ hr hd hab hΩ htr

theorem cross_estimate {c : ℝ} (hc : 2 ≤ c) (hval : Valid P c)
    (w : V → (ι → I) → ℝ) (hw : ∀ x, Pk P x *ᵥ w x = w x) (S : Finset ι) :
    |cross P α β w S| ≤ c/2 * ∑ x,
      ((∏ i ∈ S, 2*r i x) + (∏ i ∈ S, 2*d i x)) * (w x ⬝ᵥ w x) := by
  have hpt := partial_trace P Ωs hΩ htr c hval S
  let C := 2 ^ S.card * c
  have hC : 2 ≤ C := hc.trans (le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
  let U := fun x => piece P α S x (w x)
  let W := fun x => piece P β S x (w x)
  let a := fun x => (∏ i ∈ S, r i x) * (w x ⬝ᵥ w x)
  let b := fun x => (∏ i ∈ S, d i x) * (w x ⬝ᵥ w x)
  have hm := sum_proj_bound P hPs hPi S (show 0 < C by linarith) hpt
      (fun x => U x + -W x)
  have hp := sum_proj_bound P hPs hPi S (show 0 < C by linarith) hpt
      (fun x => U x + W x)
  simp only [U,W,mulVec_add,mulVec_neg,piece_fixed P hPs hPi] at hm hp
  refine (polar_bound U W a b hC (fun x => QA_bnd P hPs hPi α r hα hr S x (w x))
    (fun x => QA_bnd P hPs hPi β r hβ hr S x (w x))
    (fun x => mixed_diagonal P hPs hPi α β d hd hab S x (w x) (hw x)) hp hm).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hb : 0 ≤ b x := mul_nonneg (prod_nonneg fun i _ => hd i x) (dot_self_nonneg _)
  simp only [prod_mul_distrib,prod_const]
  dsimp [a,b,C] at *
  linarith only [hb]

include hoff htot
theorem centred_estimate {c : ℝ} (hc : 2 ≤ c) (hval : Valid P c)
    (w : V → (ι → I) → ℝ) (hw : ∀ x, Pk P x *ᵥ w x = w x) :
    |∑ x, w x ⬝ᵥ w x - (∑ x, w x) ⬝ᵥ (∑ x, w x)| ≤
      c/2 * (99/100) * ∑ x, w x ⬝ᵥ w x := by
  rw [← cross_eq P hPs hPi α β hoff w hw]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun S _ =>
    cross_estimate P hPs hPi α β r d hα hβ hr hd hab Ωs hΩ htr hc hval w hw S).trans ?_
  rw [← Finset.mul_sum,sum_comm,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← Finset.sum_mul,sum_add_distrib,sum_ne_empty_prod (fun i => 2*r i x),
    sum_ne_empty_prod (fun i => 2*d i x)]
  exact mul_le_mul_of_nonneg_right (htot x) (dot_self_nonneg _)

#print axioms centred_estimate
end Bounds609
