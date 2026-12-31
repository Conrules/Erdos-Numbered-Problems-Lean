import ErdosGraph3.ShadowCliqueUpper

/-!
# Large uniformity with the fourth power normalization

The order tends to infinity after the uniformity is fixed.
In particular, r⁴ times the edge density is at most 3/2
plus an arbitrarily small error for all large r and
sufficiently large n depending on r.
-/

noncomputable section
namespace Bounds1178.Cliques
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks Bounds1178.Rows
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : Finset (Finset V)} {e f : Finset V} {h n : ℕ} {i x y : V}
  {W : V → V → ℝ} {s b δ ε : ℝ}

lemma scale {r : ℝ} (p : 3 ≤ r) :
    r^4 * leading r ≤ 3/2 + 9/r := by
  have a : 0 < r := by linarith
  have b : 0 < r-1 := by linarith
  have d : 0 < r-2 := by linarith
  have t : 0 ≤ 11*r^2 - 24*r + 12 := by linarith only [sq_nonneg (r-3),p]
  have v := mul_nonneg (sub_nonneg.mpr p) t
  unfold leading
  field_simp
  linarith only [v]

theorem large_uniformity (u : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), Avoids r H →
      (r:ℝ)^4 * #H ≤ (3/2+ε)*(n:ℝ)^2 := by
  obtain ⟨R,l⟩ := exists_nat_gt (9 / (ε/2))
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop 3] with r e p
  have m : 3 ≤ (r:ℝ) := by exact_mod_cast p
  have a : 0 < (r:ℝ) := by linarith
  have z : 9 / (r:ℝ) ≤ ε/2 := (div_le_iff₀ a).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε/2)).mp (l.le.trans (Nat.cast_le.mpr e)))
  have b : (r:ℝ)^4 * (leading r + ε/2 / (r:ℝ)^4) ≤ 3/2+ε := by
    rw [mul_add,mul_div_cancel₀ _ (by positivity)]
    linarith only [scale m,z]
  filter_upwards [four_edges p (by positivity : 0 < ε/2/(r:ℝ)^4)] with n q
  intro H h
  refine (mul_le_mul_of_nonneg_left (q H h) (by positivity : 0 ≤ (r:ℝ)^4)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right b (sq_nonneg _)

#print axioms scale
#print axioms large_uniformity
end Bounds1178.Cliques
