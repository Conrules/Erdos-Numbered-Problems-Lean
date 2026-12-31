import ErdosGraph3.ShadowAngleScale

/-!
# Erdős 1178: scaled upper bound for arbitrary systems

For fixed k ≥ 4 the coefficient of n²/r⁴ is at most
(k−3)/2+3(k−3)/(k−1)+o(1) as r grows, with the
order threshold depending on r. At k = 5 this is
5/2 instead of 3. This does not prove o(n²) at fixed r.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

open Trim

theorem uniform_bound (p : 4 ≤ k) (q : 2*loss k+3 ≤ r) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H →
      (r:ℝ)^4 * #H ≤ (asymptotic k + ((k:ℝ)-3)*((9+68*loss k)/↑(r-loss k : ℕ))
        + ε)*(n:ℝ)^2 := by
  have i : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  filter_upwards [upper p (by omega : loss k+3 ≤ r)
    (by positivity : 0 < ε/(r:ℝ)^4)] with n w
  intro H b
  refine (mul_le_mul_of_nonneg_left (w H b) (by positivity : 0 ≤ (r:ℝ)^4)).trans ?_
  rw [← mul_assoc,mul_add,mul_div_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (add_le_add (scaled p q) le_rfl) (sq_nonneg _)

theorem large_r (p : 4 ≤ k) (u : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
      AvoidsK r k H → (r:ℝ)^4 * #H ≤ (asymptotic k+ε)*(n:ℝ)^2 := by
  have w : 0 < ε/2 := by positivity
  obtain ⟨N,l⟩ := exists_nat_gt (((k:ℝ)-3)*(9+68*(loss k:ℝ))/(ε/2))
  filter_upwards [eventually_ge_atTop (N+loss k),eventually_ge_atTop (2*loss k+3)]
    with r i j
  have t : (N:ℝ) ≤ ↑(r-loss k : ℕ) := Nat.cast_le.mpr (by omega)
  have y : 0 < (↑(r-loss k : ℕ):ℝ) := by exact_mod_cast (show 0 < r-loss k by omega)
  have g := (div_le_iff₀ w).mp (l.le.trans t)
  have q : ((k:ℝ)-3)*((9+68*loss k)/↑(r-loss k : ℕ)) ≤ ε/2 := by
    rw [← mul_div_assoc,div_le_iff₀ y,mul_comm (ε/2)]
    exact g
  filter_upwards [uniform_bound p j w] with n v
  intro H b
  refine (v H b).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith only [q]

theorem five_edges (u : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
      AvoidsK r 5 H → (r:ℝ)^4 * #H ≤ (5/2+ε)*(n:ℝ)^2 := by
  have t := large_r (by decide : 4 ≤ 5) u
  rwa [show asymptotic 5 = 5/2 by norm_num [asymptotic,ratio]] at t

#print axioms uniform_bound
#print axioms large_r
#print axioms five_edges
end Bounds1178.Angles
