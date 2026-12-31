import ErdosGraph3.ShadowManyBalance

/-!
# A general bound for linear systems with no (kh+3,k)-configuration

With k = κ+3 the coefficient is κ times the new four-edge
coefficient. The intermediate count_bound allows any
stronger estimate on the triangle count.
-/

noncomputable section
namespace Bounds1178.Many
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks
open scoped Classical

open Rows Cliques

variable {V : Type} [Fintype V] {H E F : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {W : V → V → ℝ} {b c ε δ : ℝ}

theorem in_shadow (t : 1 ≤ h) (l : 0 ≤ c) (p : critical h κ c < b) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
      Sparse H h (κ+3) → Linear H h → Cap H h c → total (graph H) < b*(n:ℝ)^2 := by
  let d := (side h+1)*(b-critical h κ c)*b^2
  have s := side_pos h
  have u := (critical_nn h κ l).trans_lt p
  have v : 0 < b-critical h κ c := sub_pos.mpr p
  have q : 0 < d := by unfold d; positivity
  have zc : 0 < cost h b := by unfold cost; positivity
  let δ := d/2 / cost h b
  have z : 0 < δ := by unfold δ; positivity
  have j : 0 < d - cost h b * δ := by
    rw [show cost h b*δ = d/2 from mul_div_cancel₀ _ zc.ne']
    linarith only [q]
  obtain ⟨N,w⟩ := exists_nat_gt ((side h)^2 / (d - cost h b * δ))
  filter_upwards [approximate_system (κ := κ) t z,eventually_ge_atTop N,eventually_ge_atTop 1]
    with n f y r
  intro H a k ac
  obtain ⟨W,o⟩ := f _ _ (controls a k)
  have eq : Energy.order (Fin n) = (n:ℝ) := by simp [Energy.order]
  have m : 0 < Energy.order (Fin n) := by rw [eq]; exact_mod_cast (show 0 < n from r)
  rw [← eq]
  apply exclude_dense a.shape k ac o m l p
  have B := (div_lt_iff₀ j).mp (w.trans_le (Nat.cast_le.mpr y))
  rw [eq]
  rwa [mul_comm (n:ℝ)] at B

theorem count_bound (t : 1 ≤ h) (l : 0 ≤ c) (κ : ℕ) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
      Sparse H h (κ+3) → Linear H h → Cap H h c →
      (#H:ℝ) ≤ (critical h κ c / volume h + ε)*(n:ℝ)^2 := by
  have y := volume_pos h
  have p : critical h κ c < volume h * (critical h κ c / volume h + ε) := by
    rw [mul_add,mul_div_cancel₀ _ y.ne']
    exact lt_add_of_pos_right _ (mul_pos y u)
  filter_upwards [in_shadow t l p] with n f
  intro H a k ac
  have w := f H a k ac
  rw [total_eq,weight_eq a.shape k,mul_assoc (volume h)] at w
  exact ((mul_lt_mul_iff_right₀ y).mp w).le

lemma standard (h κ : ℕ) :
    critical h κ (κ*(side h)⁻¹) / volume h = κ*factor h := by
  unfold critical factor threshold Energy.rate
  rw [Nat.cast_one]
  ring

theorem linear (t : 1 ≤ h) (κ : ℕ) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), Sparse H h (κ+3) →
      Linear H h → (#H:ℝ) ≤ (κ*factor h + ε)*(n:ℝ)^2 := by
  have := side_pos h
  have v := count_bound t (show 0 ≤ (κ:ℝ)*(side h)⁻¹ by positivity) κ u
  simp only [standard] at v
  filter_upwards [v] with n f
  exact fun H a k => f H a k (basic_cap a k)

#print axioms in_shadow
#print axioms count_bound
#print axioms standard
#print axioms linear
end Bounds1178.Many
