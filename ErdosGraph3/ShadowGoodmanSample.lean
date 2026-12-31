import ErdosGraph3.ShadowGoodmanEnergy
import ErdosGraph3.ShadowGoodmanScore

/-!
# Approximating the mixed product by rectangle tests

A deterministic sample of k rows controls the mean
squared error. The positive part of the sampled sum has
a signed cut lower bound costing at most k · 3^k tests.
-/

noncomputable section
namespace Bounds1178.Goodman
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z i : V}
  {L s : ℝ} {A B : Finset V} {g : V → V → ℝ} {k : ℕ}

lemma Test.increment (p : 0 ≤ L) (a : Test G L k g) (i : V) :
    Test G L (k+1) (step G g i) := by
  intro s A B
  have h (d : ℝ) (hd : d ≤ 1) (Y Z : Finset V) :
      -(max (s+((k+1:ℕ):ℝ)) 0 * 3^k * L) ≤ score G g (s+d) Y Z := by
    apply le_trans _ (a (s+d) Y Z)
    have u : s+d+(k:ℝ) ≤ s+((k+1:ℕ):ℝ) := by push_cast; linarith only [hd]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (max_le_max u le_rfl) (by positivity)) p)
  rw [three_parts]
  refine le_trans ?_ (add_le_add
    (add_le_add (h (-1) (by norm_num) _ _) (h 1 le_rfl _ _)) (h 0 zero_le_one _ _))
  rw [pow_succ]
  exact le_of_eq (by ring)

variable [Fintype V] [Nonempty V]

theorem sample (h : Cut G L) (p : 0 ≤ L) (k : ℕ) :
    ∃ g : V → V → ℝ, Test G L k g ∧ energy G k g ≤ k * (size V)^4 := by
  induction k with
  | zero => exact ⟨fun _ _ => 0,test_zero h,by simp [energy,err]⟩
  | succ k ih =>
    obtain ⟨g,a,b⟩ := ih
    obtain ⟨i,j⟩ := select_row b
    exact ⟨_,a.increment p i,j⟩

#print axioms Test.increment
#print axioms sample
end Bounds1178.Goodman
