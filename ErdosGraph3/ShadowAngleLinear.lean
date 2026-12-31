import ErdosGraph3.ShadowAngleEstimate

/-!
# A strict improvement for every k ≥ 5

The worst case k−3 is now replaced by 3(k−3)/(k−1)
in the aggregate triangle term. The original pointwise
constraint is used only in the quadratic energy estimate.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def improved (h κ : ℕ) := critical h κ (level h κ) / volume h

lemma improved_nn (h κ : ℕ) : 0 ≤ improved h κ :=
  div_nonneg (critical_nn h κ (level_nn _ _)) (volume_pos h).le

lemma strict_gain (h : ℕ) (p : 2 ≤ κ) : improved h κ < κ * factor h := by
  rw [← standard,improved]
  refine div_lt_div_of_pos_right ?_ (volume_pos h)
  have u := side_pos h
  unfold critical level
  exact div_lt_div_of_pos_right (add_lt_add_left
    (mul_lt_mul_of_pos_right (strict_ratio p) (inv_pos.mpr u)) _) (by positivity)

lemma perturb (h κ : ℕ) (ε : ℝ) :
    critical h κ (level h κ + ε/2 * (side h+1) * volume h) / volume h + ε/2 =
    improved h κ + ε := by
  have i := side_pos h
  have j := volume_pos h
  unfold improved critical
  field_simp
  ring

theorem linear (t : 1 ≤ h) (κ : ℕ) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), Sparse H h (κ+3) →
      Linear H h → (#H:ℝ) ≤ (improved h κ + ε)*(n:ℝ)^2 := by
  let δ := ε/2 * (side h+1) * volume h
  have i := side_pos h
  have j := volume_pos h
  have y : 0 < δ := by unfold δ; positivity
  have q : 0 < δ*(volume h)^2*ε := by positivity
  obtain ⟨N,w⟩ := exists_nat_gt (side h * remainder κ / (δ*(volume h)^2*ε))
  have r := count_bound t (add_nonneg (level_nn h κ) y.le) κ (by positivity : 0 < ε/2)
  filter_upwards [r,eventually_ge_atTop N,eventually_ge_atTop 1] with n b m l
  intro H a k
  by_cases z : ε*(n:ℝ)^2 ≤ (#H:ℝ)
  · have eq : Energy.order (Fin n) = (n:ℝ) := by simp [Energy.order]
    have g := (div_le_iff₀ q).mp (w.le.trans (Nat.cast_le.mpr m))
    have v := dense_cap a k (by rw [eq]; exact_mod_cast (show 0 < n from l))
      u y (by rw [eq,mul_comm (δ*(volume h)^2*ε)]; exact g) (by rw [eq]; exact z)
    rw [← perturb h κ ε]
    exact b H a k v
  · apply le_trans (le_of_not_ge z)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (improved_nn h κ)) (sq_nonneg _)

#print axioms improved_nn
#print axioms strict_gain
#print axioms perturb
#print axioms linear
end Bounds1178.Angles
