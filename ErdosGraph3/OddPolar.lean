import ErdosGraph3.OddDimension

/-!
# A centred estimate for the non-diagonal pairs in problem 609

For a family of two sets of vectors U, V in the corresponding
projection ranges, estimate the norm of the sum of U+V and of
U−V. Subtracting the diagonal inside this argument gives the
coefficient C/2−1 on the local mixed inner products and C/2 on
the local energies. This keeps the saving when the two families
are nearly orthogonal at each vertex.
-/

namespace Bounds609
open Matrix Finset

variable {J X : Type*} [Fintype J] [Fintype X]

theorem polar_square (u v : J → ℝ) :
    (u+v) ⬝ᵥ (u+v) = u ⬝ᵥ u + v ⬝ᵥ v + 2*(u ⬝ᵥ v) := by
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm v u]
  ring

theorem polar_cross (u v : J → ℝ) :
    4 * (u ⬝ᵥ v) ≤ (u+v) ⬝ᵥ (u+v) := by
  rw [polar_square]
  linarith [two_mul_dot_le u v (by norm_num : (0:ℝ) < 1)]

theorem polar_upper (U V : X → J → ℝ) (a : X → ℝ) {C : ℝ} (hc : 2 ≤ C)
    (hU : ∀ x, U x ⬝ᵥ U x ≤ a x) (hV : ∀ x, V x ⬝ᵥ V x ≤ a x)
    (hp : (∑ x, (U x + V x)) ⬝ᵥ (∑ x, (U x + V x)) ≤
      C * ∑ x, (U x + V x) ⬝ᵥ (U x + V x)) :
    (∑ x, U x) ⬝ᵥ (∑ x, V x) - (∑ x, U x ⬝ᵥ V x) ≤
      C/2 * (∑ x, a x) + (C/2-1) * (∑ x, U x ⬝ᵥ V x) := by
  have ha := sum_le_sum (s := univ) (fun x _ => hU x)
  have hb := sum_le_sum (s := univ) (fun x _ => hV x)
  simp only [sum_add_distrib,polar_square,← mul_sum] at hp
  have hq := polar_cross (∑ x, U x) (∑ x, V x)
  rw [polar_square] at hq
  linarith only [hp,hq,mul_le_mul_of_nonneg_left ha (show 0 ≤ C by linarith),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ C by linarith)]

theorem polar_bound (U V : X → J → ℝ) (a d : X → ℝ) {C : ℝ} (hc : 2 ≤ C)
    (hU : ∀ x, U x ⬝ᵥ U x ≤ a x) (hV : ∀ x, V x ⬝ᵥ V x ≤ a x)
    (hd : ∀ x, |U x ⬝ᵥ V x| ≤ d x)
    (hp : (∑ x, (U x + V x)) ⬝ᵥ (∑ x, (U x + V x)) ≤
      C * ∑ x, (U x + V x) ⬝ᵥ (U x + V x))
    (hm : (∑ x, (U x + -V x)) ⬝ᵥ (∑ x, (U x + -V x)) ≤
      C * ∑ x, (U x + -V x) ⬝ᵥ (U x + -V x)) :
    |(∑ x, U x) ⬝ᵥ (∑ x, V x) - (∑ x, U x ⬝ᵥ V x)| ≤
      C/2 * (∑ x, a x) + (C/2-1) * (∑ x, d x) := by
  have ht := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun x _ => hd x)
  have h₁ := polar_upper U V a hc hU hV hp
  have h₂ := polar_upper U (fun x => -V x) a hc hU (by simpa using hV) hm
  simp only [sum_neg_distrib,dotProduct_neg] at h₂
  have he : 0 ≤ C/2-1 := by linarith
  rw [abs_le] at ht ⊢
  constructor
  · linarith only [h₂,mul_le_mul_of_nonneg_left ht.1 he]
  · exact h₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht.2 he) _)

#print axioms polar_bound
end Bounds609
