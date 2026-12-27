import ErdosGraph3.OddWordCost

/-!
# The diagonal part of the fixed-matrix expansion

When the left and right coefficients overlap only weakly at a
vertex, only a small diagonal error has to be added to the cost.
-/

namespace Bounds609.Fixed
open Matrix Finset
noncomputable section
variable {ι I V Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

theorem diagonal (R : ι → Matrix I I ℝ) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hR : ∀ i, Bnd (R i) (d i ^ 2)) (u : (ι → I) → ℝ) :
    |u ⬝ᵥ (kron (fun i => 1 - R i) *ᵥ u) - u ⬝ᵥ u| ≤
    ((∏ i, (1 + d i)) - 1) * (u ⬝ᵥ u) := by
  let K := fun (S : Finset ι) => kron fun i => if i ∈ S then -R i else 1
  have hz : K ∅ = 1 := by simp [K,kron_one]
  have he : kron (fun i => 1 - R i) = ∑ S : Finset ι, K S := by
    rw [show (fun i => 1 - R i) = (fun i => -R i + 1) by funext i; abel]
    exact kron_add (fun i => -R i) (fun _ => 1)
  rw [he,Matrix.sum_mulVec,dotProduct_sum,Fintype.sum_eq_add_sum_compl (∅ : Finset ι),
    hz,one_mulVec,add_sub_cancel_left,← sum_ne_empty_prod,Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun S _ => ?_
  have hk : Bnd (K S) ((∏ i ∈ S, d i)^2) := by
    rw [← prod_pow]
    exact bnd_kron S _ _ (fun i hi => by simp [hi])
      (fun i hi => by simpa [hi] using (hR i).neg) (fun i _ => sq_nonneg _)
  exact hk.form (prod_nonneg fun i _ => hd i) u

variable [Fintype V] [DecidableEq V] [Fintype Θ] [DecidableEq Θ]
  (P : ι → V → Matrix I I ℝ) (hPs : ∀ i x, (P i x)ᵀ = P i x)
  (hPi : ∀ i x, P i x * P i x = P i x)
  (H : ι → Θ → Matrix I I ℝ) (a b : ι → V → Θ → ℝ) (d : ι → V → ℝ)
  (hb : ∀ i t, Bnd (H i t) 1)
  (hs : ∀ i x, (∑ j, a i x j ^ 2) = ∑ j, b i x j ^ 2)
  (hd : ∀ i x, 0 ≤ d i x)
  (hR : ∀ i x, Bnd (insertion H a b i x x) (d i x ^ 2))
  (edge : ∀ x y, x ≠ y → ∃ i,
    P i x * insertion H a b i x y * P i y = P i x * P i y)
  (htot : ∀ x, ((∏ i, (1 + ∑ j, a i x j ^ 2)) - 1) +
    ((∏ i, (1 + d i x)) - 1)/2 ≤ 499/1000)

include hPs hPi hb hs hd hR edge htot in
theorem estimate {c : ℝ} (hc : 2 ≤ c) (hval : Valid P c)
    (w : V → (ι → I) → ℝ) (hw : ∀ x, Pk P x *ᵥ w x = w x) :
    |∑ x, w x ⬝ᵥ w x - (∑ x, w x) ⬝ᵥ (∑ x, w x)| ≤
      c * (499/1000) * ∑ x, w x ⬝ᵥ w x := by
  have h := correction_bound P hPs hPi H a b hb hs (show 0 < c by linarith) hval w hw
  rw [collapse P hPs H a b w hw edge] at h
  refine (abs_sub_le _ (∑ x, w x ⬝ᵥ (joint H a b x x *ᵥ w x)) _).trans ?_
  rw [abs_sub_comm (∑ x, w x ⬝ᵥ w x),← sum_sub_distrib]
  refine (add_le_add (abs_sum_le_sum_abs _ _) h).trans ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hu := diagonal (fun i => insertion H a b i x x) (fun i => d i x)
    (fun i => hd i x) (fun i => hR i x) (w x)
  refine (add_le_add_left hu _).trans ?_
  have h1 : 1 ≤ ∏ i, (1 + d i x) :=
    one_le_prod (fun i _ => by linarith [hd i x])
  have h2 := mul_le_mul_of_nonneg_left (htot x) (show 0 ≤ c by linarith)
  have h3 := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr h1)
  have h4 := dot_self_nonneg (w x)
  linarith only [mul_le_mul_of_nonneg_right h2 h4,mul_le_mul_of_nonneg_right h3 h4]

#print axioms estimate
end
end Bounds609.Fixed
