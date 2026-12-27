import ErdosGraph3.OddWords

/-!
# The off-diagonal estimate without a partial trace

All terms except the blank word have aggregate cost
at most c · (∏ᵢ(1+rᵢ)−1), pointwise in the vertex.
The diagonal is treated separately.
-/

namespace Bounds609.Fixed
open Matrix Finset
noncomputable section
variable {ι I V Θ : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V] [Fintype Θ] [DecidableEq Θ]
  (P : ι → V → Matrix I I ℝ) (hPs : ∀ i x, (P i x)ᵀ = P i x)
  (hPi : ∀ i x, P i x * P i x = P i x)
  (H : ι → Θ → Matrix I I ℝ) (a b : ι → V → Θ → ℝ)
  (hb : ∀ i t, Bnd (H i t) 1)
  (hs : ∀ i x, (∑ j, a i x j ^ 2) = ∑ j, b i x j ^ 2)
  {c : ℝ} (hc : 0 < c) (hval : Valid P c)
  (w : V → (ι → I) → ℝ) (hw : ∀ x, Pk P x *ᵥ w x = w x)

omit [DecidableEq V] [DecidableEq I] [Fintype I] in
include hs in
theorem sum_cost (u : V → ℝ) :
    (∑ t ∈ ({blank}ᶜ : Finset (Word ι Θ)), ∑ x,
      (coeff a t x ^ 2 + coeff b t x ^ 2) / 2 * u x) =
      ∑ x, ((∏ i, (1 + ∑ j, a i x j ^ 2)) - 1) * u x := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul,← sum_div,sum_add_distrib,weight,weight]
  simp_rw [hs]
  ring

include hPs hPi hb hs hc hval hw in
theorem correction_bound :
    |(∑ x, ∑ y, w x ⬝ᵥ (joint H a b x y *ᵥ w y)) - (∑ x, w x) ⬝ᵥ (∑ x, w x)| ≤
      c * ∑ x, ((∏ i, (1 + ∑ j, a i x j ^ 2)) - 1) * (w x ⬝ᵥ w x) := by
  rw [pack w (coeff a) (coeff b) (action H) _ (expand H a b),
      Fintype.sum_eq_add_sum_compl (blank : Word ι Θ)]
  have hg (d : ι → V → Θ → ℝ) : gather w (coeff d blank) = ∑ x, w x := by
    simp [gather,coeff_blank]
  rw [hg,hg,action_blank,one_mulVec,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun t _ => term_bound P hPs hPi hc hval w hw
    (coeff a t) (coeff b t) (action_bnd H hb t)).trans_eq ?_
  rw [← mul_sum,sum_cost a b hs]

omit [DecidableEq V] [DecidableEq Θ] in
include hPs hw in
theorem collapse (edge : ∀ x y, x ≠ y → ∃ i,
    P i x * insertion H a b i x y * P i y = P i x * P i y) :
    (∑ x, ∑ y, w x ⬝ᵥ (joint H a b x y *ᵥ w y)) =
    ∑ x, w x ⬝ᵥ (joint H a b x x *ᵥ w x) := by
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single x _ (by simp)]
  intro y _ hy
  obtain ⟨i,hi⟩ := edge x y (Ne.symm hy)
  have hz : Pk P x * joint H a b x y * Pk P y = 0 := by
    unfold joint Pk
    rw [kron_mul,kron_mul]
    apply kron_eq_zero i
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hi,sub_self]
  have hv : w x ⬝ᵥ ((Pk P x * joint H a b x y * Pk P y) *ᵥ w y) = 0 := by
    rw [hz,zero_mulVec,dotProduct_zero]
  rw [← mulVec_mulVec,hw,← mulVec_mulVec,dotProduct_mulVec] at hv
  have hpx : (Pk P x)ᵀ = Pk P x := kron_symm fun i => hPs i x
  have hu : w x ᵥ* Pk P x = w x := by
    rw [← hpx,vecMul_transpose,hw]
  rw [hu] at hv
  exact hv

#print axioms correction_bound
#print axioms collapse
end
end Bounds609.Fixed
