import ErdosGraph3.OddMixed

/-!
# Inserting fixed contractions in tensor frame estimates

The matrices in the expansion will depend on the summation
index, but not on the vertex. For each index we can first
sum the scalar multiples of the original projected vectors
and only then apply the matrix. No partial trace is needed.
-/

namespace Bounds609.Fixed
open Matrix Finset
noncomputable section
variable {ι I V : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]
  (P : ι → V → Matrix I I ℝ) (hPs : ∀ i x, (P i x)ᵀ = P i x)
  (hPi : ∀ i x, P i x * P i x = P i x)
  {c : ℝ} (hc : 0 < c) (hval : Valid P c)
  (w : V → (ι → I) → ℝ) (hw : ∀ x, Pk P x *ᵥ w x = w x)

def gather (a : V → ℝ) := ∑ x, a x • w x

include hPs hPi hc hval hw in
theorem gather_bound (a : V → ℝ) :
    gather w a ⬝ᵥ gather w a ≤ c * ∑ x, a x ^ 2 * (w x ⬝ᵥ w x) := by
  have hq : ∀ v, ∑ x, v ⬝ᵥ (Qs P ∅ x *ᵥ v) ≤ c * (v ⬝ᵥ v) := by
    intro v
    simpa only [Qs_empty P hPs hPi] using hval v
  have h := sum_proj_bound P hPs hPi ∅ hc hq (fun x => a x • w x)
  simp only [Qs_empty P hPs hPi,mulVec_smul,hw,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,← mul_assoc,← sq] at h
  exact h

include hPs hPi hc hval hw in
theorem term_bound (a b : V → ℝ) {M : Matrix (ι → I) (ι → I) ℝ} (hm : Bnd M 1) :
    |gather w a ⬝ᵥ (M *ᵥ gather w b)| ≤
      c * ∑ x, (a x ^ 2 + b x ^ 2) / 2 * (w x ⬝ᵥ w x) := by
  refine (abs_dot_le_one _ _).trans ?_
  have h₁ := gather_bound P hPs hPi hc hval w hw a
  have h₂ := gather_bound P hPs hPi hc hval w hw b
  have h₃ := hm (gather w b)
  rw [one_mul] at h₃
  refine (div_le_div_of_nonneg_right (add_le_add h₁ (h₃.trans h₂)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [← mul_add,← sum_add_distrib,mul_div_assoc,Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro x _
  ring

variable {K : Type*} [Fintype K] [DecidableEq K]

omit [DecidableEq I] [DecidableEq V] [DecidableEq K] in
theorem pack (a b : K → V → ℝ) (M : K → Matrix (ι → I) (ι → I) ℝ)
    (R : V → V → Matrix (ι → I) (ι → I) ℝ)
    (hR : ∀ x y, R x y = ∑ t, (a t x * b t y) • M t) :
    (∑ x, ∑ y, w x ⬝ᵥ (R x y *ᵥ w y)) =
      ∑ t, gather w (a t) ⬝ᵥ (M t *ᵥ gather w (b t)) := by
  simp only [hR,Matrix.sum_mulVec,dotProduct_sum]
  rw [show (∑ x, ∑ y, ∑ t, w x ⬝ᵥ (((a t x * b t y) • M t) *ᵥ w y)) =
      ∑ t, ∑ x, ∑ y, w x ⬝ᵥ (((a t x * b t y) • M t) *ᵥ w y) by
    conv_lhs => arg 2; ext x; rw [sum_comm]
    rw [sum_comm]]
  refine sum_congr rfl fun t _ => ?_
  rw [gather,gather,sum_dotProduct]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec_sum,dotProduct_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [smul_mulVec,smul_dotProduct,mulVec_smul,dotProduct_smul,dotProduct_smul]
  simp only [smul_eq_mul,mul_assoc]

#print axioms gather_bound
#print axioms term_bound
#print axioms pack
end
end Bounds609.Fixed
