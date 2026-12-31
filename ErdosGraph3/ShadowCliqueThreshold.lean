import ErdosGraph3.ShadowCliqueBalance

/-!
# An improved density threshold for the shadow

The threshold depends only on the uniformity. For any
larger trial value choose a fixed approximation error
and exclude that trial value for every large enough order.
-/

noncomputable section
namespace Bounds1178.Cliques
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks Bounds1178.Rows
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : Finset (Finset V)} {e f : Finset V} {h n : ℕ} {i x y : V}
  {W : V → V → ℝ} {s b δ ε : ℝ}

lemma exclude (a : Free H h) (k : Linear H h)
    (w : Estimates (graph H) h 1 δ W) (m : 0 < Energy.order V) (p : threshold h < b)
    (q : (side h)^2 < ((side h+1)*(b-threshold h)*b^2 - cost h b*δ)*Energy.order V) :
    total (graph H) < b*(Energy.order V)^2 := by
  by_contra! r
  have t := (threshold_pos h).trans p
  have u := balance a k w m t.le r
  have s := side_pos h
  have d : 0 < b-threshold h := sub_pos.mpr p
  have g := mul_le_mul_of_nonneg_left (large m t.le r).2
    (show 0 ≤ (side h+1)*(b-threshold h) by positivity)
  have z := mul_lt_mul_of_pos_right q (pow_pos m 2)
  linarith only [u,g,z]

theorem shadow (t : 1 ≤ h) (p : threshold h < b) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
      Free H h → Linear H h → total (graph H) < b*(n:ℝ)^2 := by
  let d := (side h+1)*(b-threshold h)*b^2
  have s := side_pos h
  have u := (threshold_pos h).trans p
  have v : 0 < b-threshold h := sub_pos.mpr p
  have q : 0 < d := by unfold d; positivity
  have c : 0 < cost h b := by unfold cost; positivity
  let δ := d/2 / cost h b
  have z : 0 < δ := by unfold δ; positivity
  have j : 0 < d - cost h b * δ := by
    rw [show cost h b*δ = d/2 from mul_div_cancel₀ _ c.ne']
    linarith only [q]
  obtain ⟨N,l⟩ := exists_nat_gt ((side h)^2 / (d - cost h b * δ))
  filter_upwards [approximate_system (κ := 1) t z,eventually_ge_atTop N,eventually_ge_atTop 1]
    with n f y r
  intro H a k
  obtain ⟨W,w⟩ := f _ _ (system a k)
  have o : Energy.order (Fin n) = (n:ℝ) := by simp [Energy.order]
  have m : 0 < Energy.order (Fin n) := by rw [o]; exact_mod_cast (show 0 < n from r)
  rw [← o]
  apply exclude a k w m p
  have B := (div_lt_iff₀ j).mp (l.trans_le (Nat.cast_le.mpr y))
  rw [o]
  rwa [mul_comm (n:ℝ)] at B

#print axioms exclude
#print axioms shadow
end Bounds1178.Cliques
