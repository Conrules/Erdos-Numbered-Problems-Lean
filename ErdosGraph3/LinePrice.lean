import ErdosGraph3.LineSavings

/-!
# Translating a rational certificate to the graph density

The saving 2L/(D·16^j) is compared with 1/(400·4^(t-1))
in the denominator of the bound on the number of edges.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

def price (j L D : ℕ) : ℝ :=
  ((D:ℝ)*16^j + 2*L)/(3*((D:ℝ)*16^j))

theorem price_gap (j L D : ℕ) (hd : 0 < D) : gap (price j L D) = budgetAt j L D := by
  unfold gap price budgetAt
  field_simp
  ring

theorem saving_excludes {V : Type*} [Fintype V] {C : Chain V} {W : Density C}
    {j L D k : ℕ} (hd : 0 < D) (s : Saving j L D)
    (hw : W.Realizes k) (h₀ : k ≤ 2*j) (h₁ : 2*j ≤ k+1)
    (B : Screen C (price j L D) W) : False := by
  obtain ⟨u,w,a,m⟩ := s
  have h := B.witness_gap hw (show 2*j=k+(2*j-k) by omega)
    (show 2*j-k ≤ 1 by omega) m
  rw [price_gap _ _ _ hd] at h
  exact (lt_irrefl _) h

theorem price_threshold {j L D m d t : ℕ} (hd : 0 < D)
    (h : 3*(D*16^j)*d^t ≤ 2*(D*16^j+2*L)*m) :
    (d:ℝ)^t ≤ price j L D * (2*(m:ℝ)) := by
  unfold price
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have e : (3:ℝ)*(D*16^j)*d^t ≤ 2*(D*16^j+2*L)*m := by exact_mod_cast h
  linarith only [e]

theorem saving_compare {t D L : ℕ} (ht : 1 ≤ t) (hd : 0 < D) (hb : D ≤ 36) :
    ((50:ℝ)*L/9)*(1/(400*4^(t-1))) ≤ (2*L:ℝ)/(D*16^(t/2)) := by
  have a : (16:ℝ)^(t/2) ≤ 4*4^(t-1) := by
    rw [show (16:ℝ) = 4^2 by norm_num,← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have m := mul_le_mul (show (D:ℝ) ≤ 36 by exact_mod_cast hb) a (by positivity) (by norm_num)
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) L)]
#print axioms price_gap
#print axioms saving_excludes
#print axioms price_threshold
#print axioms saving_compare
end Bounds934
