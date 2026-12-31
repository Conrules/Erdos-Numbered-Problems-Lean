import ErdosGraph3.BalancedSecondContraction

/-!
# Propagating the signed correction

The quadratic term contracts as t/(t+1), while the linear
term averages to exactly twice the negative normalized density.
Both facts are needed to avoid an error in the second term.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

abbrev averaged (P : α → Finset β) (R : Finset α) (C : Finset β)
    (x : ℝ) (r t : ℕ) (F : ℝ → ℝ) :=
  avg x r R (fun i => F (sizes P C x t i))

lemma potential_alt (t : ℕ) (A : ℝ) :
    potential t A = 2/(t:ℝ)*A^2 - 2*A + (2-2/(t:ℝ)) := by unfold potential; ring

lemma ratio (p : 2 ≤ t) : 2/(t:ℝ) ≤ 1 := by
  have u : (2:ℝ) ≤ t := by exact_mod_cast p
  exact (div_le_iff₀ (by linarith : (0:ℝ) < t)).mpr (by linarith)

lemma avg_weight (f : Free P R C (t+1) r) (h : t ≤ r)
    (u : 1 ≤ x) (d : (#R:ℝ) ≤ x^r) :
    averaged P R C x r t (weight r) ≤ high r * weight r (width x (t+1) #C) := by
  unfold averaged weight
  rw [avg_add]
  exact (add_le_add (avg_const (by linarith : 0 < x) d zero_le_one) le_rfl).trans
    (control f h u d)

lemma avg_potential (p : 2 ≤ t) (u : 0 < x) (d : (#R:ℝ) ≤ x^r)
    (P : α → Finset β) (C : Finset β) :
    averaged P R C x r t (potential t) ≤ 2/(t:ℝ)*moment P R C x r t 2 -
      2*density x r (t+1) (entries P R C) + (2-2/(t:ℝ)) := by
  simp only [averaged,potential_alt]
  rw [avg_add,avg_sub,avg_mul,avg_mul,first]
  exact add_le_add le_rfl (avg_const u d (by linarith [ratio p]))

lemma potential_step (p : 2 ≤ t)
    (e : v ≤ 2/(t:ℝ)*M - 2*a + (2-2/(t:ℝ)))
    (l : M ≤ ((t:ℝ)*A^2+1)/(t+1:ℝ) + D) (g : 0 ≤ D) :
    v ≤ potential (t+1) A - 2*(a-A) + D := by
  have z : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have j : potential (t+1) A - 2*(a-A) =
      2/(t:ℝ)*(((t:ℝ)*A^2+1)/(t+1:ℝ)) - 2*a + (2-2/(t:ℝ)) := by
    rw [potential,Nat.cast_succ]
    field_simp
    ring
  rw [j]
  linarith only [e,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2/(t:ℝ)),
    mul_le_mul_of_nonneg_right (ratio p) g]

#print axioms avg_weight
#print axioms avg_potential
#print axioms potential_step
end Bounds714.Second
