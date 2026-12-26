import ErdosGraph3.RadoStep

/-!
# A uniform growth factor for all transitive tournament sizes

The criterion below can be used at finite n. A single feasible B
works simultaneously at every step. Keep both the order P and the
maximum degree 2P/B as induction invariants. This avoids constants
depending on the length of the induction.
-/

noncomputable section
namespace Bounds112
open Finset HardCore Real

structure Test (n B L y s : ℝ) : Prop where
  base : 1 ≤ B
  scale : 1 ≤ L
  point : 1 ≤ y
  c : 3 ≤ s
  log_c : 2 + log s ≤ s
  step : y*L*(1+2*n/B) + s*(1+2/L)*n ≤ (1+log y)*(B-1)

namespace Test
variable {V : Type} {G : V → V → Prop} {S : Finset V} {k : ℕ}
  {n B L y s P v : ℝ}

theorem grow (h : Test n B L y s) (hk : (k : ℝ) ≤ n) (hp : (k : ℝ) ≤ P)
    (o : (1+log y)*(v-k) ≤ k * (y*L*(1+2*P/B) + s*(1+2/L)*P)) :
    v ≤ P * B := by
  have bn := h.base
  have lp := h.scale
  have py := h.point
  have cs := h.c
  have pn := (Nat.cast_nonneg k).trans hp
  have ly := log_nonneg py
  have r := mul_le_mul_of_nonneg_left h.step pn
  have a := mul_le_mul_of_nonneg_right hp (show 0 ≤ y*L by positivity)
  have b := mul_le_mul_of_nonneg_right hk (show 0 ≤ y*L*(2*P/B) by positivity)
  have c := mul_le_mul_of_nonneg_right hk (show 0 ≤ s*(1+2/L)*P by positivity)
  simp only [div_eq_mul_inv] at o r b c
  apply le_of_mul_le_mul_left _ (show 0 < 1+log y by positivity)
  linarith only [o,r,a,b,c,mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+log y by positivity)]

theorem power (h : Test n B L y s) (hk : (k : ℝ) ≤ n) (j : ℕ) :
    ∀ S : Finset V, Avoid G k (j+2) S →
      (#S : ℝ) ≤ k * B^j ∧ Sparse G S (2*(k*B^j)/B) := by
  have hb := h.base
  have bp : 0 < B := by linarith
  induction j with
  | zero =>
    intro S a
    refine ⟨?_,a.base_degree (by positivity)⟩
    rw [pow_zero,mul_one]
    exact Nat.cast_le.mpr (a.cap S (Subset.refl _) a.base)
  | succ j ih =>
    intro S a
    have p : (k : ℝ) ≤ k * B^j :=
      le_mul_of_one_le_right (Nat.cast_nonneg k) (one_le_pow₀ hb)
    have d : Sparse G S (2*(k*B^j)) := a.degree_bound (fun R r => (ih R r).1)
    have o := a.step ih (by positivity) (by positivity) h.scale h.point h.c h.log_c
    rw [pow_succ,← mul_assoc (k : ℝ),← mul_assoc (2 : ℝ),mul_div_cancel_right₀ _ bp.ne']
    exact ⟨h.grow hk p o,d⟩

end Test

#print axioms Test.grow
#print axioms Test.power
end Bounds112
