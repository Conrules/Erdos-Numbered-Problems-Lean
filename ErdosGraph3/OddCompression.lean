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
import ErdosGraph3.OddCentred

/-!
# A dimension criterion with a mixed-action hypothesis

The centred estimate improves any frame bound `c ≥ 2` to
`1 + c/2`. Once the iterates are close enough to two, the
strict margin in the estimate excludes a nonzero kernel.
Sufficient conditions are total cost at most 1/3 at each
vertex and a local mixed product at most 1/32 of the cost.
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

include hPs hPi hα hβ hr hd hab hΩ htr hoff htot

theorem centred_bootstrap {c : ℝ} (hc : 2 ≤ c) (hval : Valid P c) :
    Valid P (1 + c/2) := by
  intro v
  set z : V → (ι → I) → ℝ := fun x => Pk P x *ᵥ v with hzdef
  have hz : ∀ x, Pk P x *ᵥ z x = z x := by
    intro x; simp only [hzdef, mulVec_mulVec, Pk_idem P hPs hPi]
  set Z := ∑ x, z x ⬝ᵥ z x with hZ
  set u := ∑ x, z x with hu
  have hZv : ∑ x, v ⬝ᵥ (Pk P x *ᵥ v) = Z := by
    simp only [hZ, hzdef, proj_dot (Pk_symm P hPs hPi _) (Pk_idem P hPs hPi _)]
  have hZu : Z = v ⬝ᵥ u := by
    rw [← hZv, hu, dotProduct_sum]
  have h := centred_estimate P hPs hPi α β r d hα hβ hr hd hab Ωs hΩ htr hoff htot hc hval z hz
  change |Z - u ⬝ᵥ u| ≤ c/2 * (99/100) * Z at h
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun x _ => dot_self_nonneg (z x)
  have huu : u ⬝ᵥ u ≤ (1 + c/2) * Z := by
    nlinarith only [(abs_le.mp h).1, mul_nonneg (show 0 ≤ c by linarith) hZ0]
  have hC : 0 < 1 + c/2 := by linarith
  have h2 := two_mul_dot_le v u hC
  have h3 : u ⬝ᵥ u / (1 + c/2) ≤ Z := by
    rw [div_le_iff₀ hC]; linarith
  rw [hZv]
  linarith

theorem centred_kernel (w : V → (ι → I) → ℝ)
    (hw : ∀ x, Pk P x *ᵥ w x = w x) (hsum : ∑ x, w x = 0) :
    ∀ x, w x = 0 := by
  -- an initial frame bound
  set K : ℝ := Fintype.card V + 1 with hK
  have hK0 : 0 < K := by positivity
  have hval0 : Valid P K := by
    intro v
    have : ∀ x, v ⬝ᵥ (Pk P x *ᵥ v) ≤ v ⬝ᵥ v := by
      intro x
      rw [← proj_dot (Pk_symm P hPs hPi x) (Pk_idem P hPs hPi x)]
      simpa using bnd_proj (Pk_symm P hPs hPi x) (Pk_idem P hPs hPi x) v
    refine (Finset.sum_le_sum fun x _ => this x).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hK]
    nlinarith [dot_self_nonneg v]
  have hiter : ∀ m : ℕ, Valid P (2 + K / 2 ^ m) := by
    intro m
    induction m with
    | zero => exact hval0.mono (by simp)
    | succ m ih =>
      have hc : 2 ≤ 2 + K / 2 ^ m := le_add_of_nonneg_right (by positivity)
      apply (centred_bootstrap P hPs hPi α β r d hα hβ hr hd hab Ωs hΩ htr hoff htot hc ih).mono
      rw [pow_succ,← div_div]
      linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (100 * K) (by norm_num : (1 : ℝ) < 2)
  have hc : 2 + K / 2 ^ m ≤ 201/100 := by
    have hu : K / 2 ^ m ≤ 1/100 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ m)]
      linarith
    linarith
  have hh := centred_estimate P hPs hPi α β r d hα hβ hr hd hab Ωs hΩ htr hoff htot (by norm_num : (2:ℝ) ≤ 201/100)
    ((hiter m).mono hc) w hw
  rw [hsum,dotProduct_zero,sub_zero] at hh
  have hW0 : 0 ≤ ∑ x, w x ⬝ᵥ w x := sum_nonneg fun x _ => dot_self_nonneg (w x)
  rw [abs_of_nonneg hW0] at hh
  have hW : ∑ x, w x ⬝ᵥ w x = 0 := by linarith
  intro x
  exact dotProduct_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun x _ => dot_self_nonneg (w x)).mp hW x (mem_univ x))

end Bounds609

namespace Bounds609
open Matrix Finset
variable {ι I V : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]

theorem card_le_centred (adj : ι → V → V → Prop)
    (hcover : ∀ x y, x ≠ y → ∃ i, adj i x y) (Ωs : Finset I) (hΩ : 0 < Ωs.card)
    (P α β : ι → V → Matrix I I ℝ) (r : ι → V → ℝ)
    (hPs : ∀ i x, (P i x)ᵀ = P i x) (hPi : ∀ i x, P i x * P i x = P i x)
    (hPsupp : ∀ i x a b, a ∉ Ωs → P i x a b = 0)
    (htr : ∀ i x, ∑ a ∈ Ωs, P i x a a = (Ωs.card : ℝ) / 2)
    (hedge : ∀ i x y, adj i x y → P i x * (α i x)ᵀ * β i y * P i y = P i x * P i y)
    (hα : ∀ i x, Bnd (α i x) (r i x)) (hβ : ∀ i x, Bnd (β i x) (r i x))
    (hr0 : ∀ i x, 0 ≤ r i x) (hr : ∀ x, ∑ i, r i x ≤ 1 / 3)
    (hab : ∀ i x, Bnd (P i x * (α i x)ᵀ * β i x * P i x) ((r i x/32)^2)) :
    Fintype.card V ≤ 2 ^ Fintype.card ι := by
  classical
  set α' : ι → V → Matrix I I ℝ := fun i x => -α i x with hα'def
  have hα' : ∀ i x, Bnd (α' i x) (r i x) := fun i x => (hα i x).neg
  have hoff : ∀ x y, x ≠ y → Lf P α' β x y = 0 := by
    intro x y hxy
    obtain ⟨i, hi⟩ := hcover x y hxy
    refine kron_eq_zero i ?_
    simp only [hα'def, transpose_neg, Matrix.mul_neg, Matrix.neg_mul, hedge i x y hi,
      neg_add_cancel]
  have hd : ∀ i x, 0 ≤ r i x/32 := fun i x => div_nonneg (hr0 i x) (by norm_num)
  have hab' : ∀ i x, Bnd (P i x * (α' i x)ᵀ * β i x * P i x) ((r i x/32)^2) := by
    intro i x
    simpa only [hα'def, transpose_neg, Matrix.mul_neg, Matrix.neg_mul] using (hab i x).neg
  have htot : ∀ x, (∏ i, (1 + 2*r i x) - 1) +
      (∏ i, (1 + 2*(r i x/32)) - 1) ≤ 99/100 := by
    intro x
    have hs : ∑ i, 2 * r i x ≤ 2 / 3 := by rw [← Finset.mul_sum]; linarith [hr x]
    have ht : ∑ i, 2 * (r i x / 32) ≤ 1 / 48 := by
      rw [← Finset.mul_sum, ← Finset.sum_div]; linarith [hr x]
    have hh := prod_refined _ (fun i => by linarith [hr0 i x]) hs (by norm_num)
    have hu := prod_refined _ (fun i => by linarith [hr0 i x]) ht (by norm_num)
    refine (add_le_add (sub_le_sub_right hh 1) (sub_le_sub_right hu 1)).trans ?_
    norm_num
  exact card_le_of_kernel Ωs hΩ P hPs hPi hPsupp htr
    (centred_kernel P hPs hPi α' β r (fun i x => r i x/32) hα' hβ hr0 hd hab' Ωs hΩ htr hoff htot)

#print axioms card_le_centred
end Bounds609
