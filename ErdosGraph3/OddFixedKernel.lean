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
import ErdosGraph3.OddWordDiagonal
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Stability of the frame up to total local cost 2/5

The bootstrap is independent of the construction of the
contractions. The new threshold comes from the fixed-matrix
estimate and the small diagonal term.
-/

namespace Bounds609.Fixed
open Matrix Finset

variable {ι I V : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]
  (P : ι → V → Matrix I I ℝ) (hPs : ∀ i x, (P i x)ᵀ = P i x)
  (hPi : ∀ i x, P i x * P i x = P i x)
  (control : ∀ c : ℝ, 2 ≤ c → Valid P c → ∀ w : V → (ι → I) → ℝ,
    (∀ x, Pk P x *ᵥ w x = w x) →
    |∑ x, w x ⬝ᵥ w x - (∑ x, w x) ⬝ᵥ (∑ x, w x)| ≤
      c * (499/1000) * ∑ x, w x ⬝ᵥ w x)

include hPs hPi control

theorem improve {c : ℝ} (hc : 2 ≤ c) (hval : Valid P c) :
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
  have h := control _ hc hval z hz
  change |Z - u ⬝ᵥ u| ≤ c * (499/1000) * Z at h
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun x _ => dot_self_nonneg (z x)
  have huu : u ⬝ᵥ u ≤ (1 + c/2) * Z := by
    nlinarith only [(abs_le.mp h).1, mul_nonneg (show 0 ≤ c by linarith) hZ0]
  have hC : 0 < 1 + c/2 := by linarith
  have h2 := two_mul_dot_le v u hC
  have h3 : u ⬝ᵥ u / (1 + c/2) ≤ Z := by
    rw [div_le_iff₀ hC]; linarith
  rw [hZv]
  linarith

theorem trivial_kernel (w : V → (ι → I) → ℝ)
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
      apply (improve P hPs hPi control hc ih).mono
      rw [pow_succ,← div_div]
      linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1000 * K) (by norm_num : (1 : ℝ) < 2)
  have hc : 2 + K / 2 ^ m ≤ 2001/1000 := by
    have hu : K / 2 ^ m ≤ 1/1000 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ m)]
      linarith
    linarith
  have hh := control _ (by norm_num : (2:ℝ) ≤ 2001/1000)
    ((hiter m).mono hc) w hw
  rw [hsum,dotProduct_zero,sub_zero] at hh
  have hW0 : 0 ≤ ∑ x, w x ⬝ᵥ w x := sum_nonneg fun x _ => dot_self_nonneg (w x)
  rw [abs_of_nonneg hW0] at hh
  have hW : ∑ x, w x ⬝ᵥ w x = 0 := by linarith
  intro x
  exact dotProduct_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun x _ => dot_self_nonneg (w x)).mp hW x (mem_univ x))

omit hPs hPi control [DecidableEq ι] in
theorem fit (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (ht : ∑ i, r i ≤ 2/5) :
    ((∏ i, (1 + r i)) - 1) + ((∏ i, (1 + r i/32)) - 1)/2 ≤ 499/1000 := by
  have he : Real.exp (2/5) ≤ 1.492 := by
    have h : Real.exp (2/5)^5 ≤ (2.71829:ℝ)^2 := by
      rw [← Real.exp_nat_mul,show (↑(5:ℕ):ℝ)*(2/5) = ↑(2:ℕ)*1 by norm_num,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    by_contra! h'
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.492) h'.le 5]
  have h1 : ∏ i, (1 + r i) ≤ 1.492 := by
    refine le_trans (b := ∏ i, Real.exp (r i)) ?_ ?_
    · exact prod_le_prod (fun i _ => by linarith [hr i])
        (fun i _ => by rw [add_comm]; exact Real.add_one_le_exp _)
    rw [← Real.exp_sum]
    exact (Real.exp_le_exp.mpr ht).trans he
  have h2 : ∑ i, r i / 32 ≤ 1/80 := by rw [← sum_div]; linarith
  have h3 := prod_one_add_le univ (fun i => r i / 32)
    (fun i => div_nonneg (hr i) (by norm_num)) (by linarith)
  have h4 : 1 / (1 - ∑ i, r i / 32) ≤ 80/79 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

omit control in
include hPs hPi in
theorem card_le [Nonempty I] {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (htr : ∀ i x, (P i x).trace = (Fintype.card I : ℝ)/2)
    (H : ι → Θ → Matrix I I ℝ) (a b : ι → V → Θ → ℝ)
    (hb : ∀ i t, Bnd (H i t) 1)
    (hs : ∀ i x, (∑ j, a i x j ^ 2) = ∑ j, b i x j ^ 2)
    (hR : ∀ i x, Bnd (insertion H a b i x x) (((∑ j, a i x j ^ 2)/32) ^ 2))
    (edge : ∀ x y, x ≠ y → ∃ i,
      P i x * insertion H a b i x y * P i y = P i x * P i y)
    (ht : ∀ x, (∑ i, ∑ j, a i x j ^ 2) ≤ 2/5) :
    Fintype.card V ≤ 2 ^ Fintype.card ι := by
  have hr (i : ι) (x : V) : 0 ≤ ∑ j, a i x j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine card_le_of_kernel univ (by rw [card_univ]; exact Fintype.card_pos) P hPs hPi (by simp) ?_ ?_
  · simpa only [trace,Matrix.diag,card_univ] using htr
  refine trivial_kernel P hPs hPi fun c hc hval w hw => ?_
  exact estimate P hPs hPi H a b (fun i x => (∑ j, a i x j ^ 2)/32) hb hs
    (fun i x => div_nonneg (hr i x) (by norm_num)) hR edge
    (fun x => fit _ (fun i => hr i x) (ht x)) hc hval w hw

#print axioms card_le
#print axioms trivial_kernel
#print axioms fit
end Bounds609.Fixed
