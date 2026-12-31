import ErdosGraph3.EvenStarCost

/-!
# Uniform lower bounds for eight and ten

For each fixed d = 4, 5 and all sufficiently large k, the
coefficient may be any constant strictly below
  2 ((d^(4/5) − 1)/d)^(5/4).
This estimate does not restrict k to a field subsequence.
-/

noncomputable section
namespace Bounds555.Star
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {V W C : Type} {d k m n q : ℕ}

open Filter Real
open scoped Topology

variable {a b c : ℝ}

theorem lower [NeZero d] (z : 2 ≤ d) (u : d ≤ 5) (w : c < bound d) :
    ∀ᶠ k : ℕ in atTop, c*(k:ℝ)^((5:ℝ)/4) < (ramsey d k:ℝ) := by
  have y : c/2 < (gain d)^((power 4)⁻¹) := by unfold bound at w; linarith
  obtain ⟨x,l,r⟩ := exists_between (max_lt y (Real.rpow_pos_of_pos (gain_pos z) _))
  obtain ⟨e,p⟩ := max_lt_iff.mp l
  have b := power_pos (by decide : 0 < 4)
  have a := Real.rpow_lt_rpow p.le r b
  rw [← Real.rpow_mul (gain_pos z).le,inv_mul_cancel₀ b.ne',Real.rpow_one] at a
  let f (k : ℕ) := x*(k:ℝ)^((power 4)⁻¹)
  have t : Tendsto f atTop atTop :=
    ((tendsto_rpow_atTop (inv_pos.mpr b)).comp tendsto_natCast_atTop_atTop).const_mul_atTop p
  have i : Tendsto (fun k => ⌊f k⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp t
  have h := budget z u ((inv_lt_inv₀ (gain_pos z) (by positivity)).mpr a)
  rw [show (5:ℝ)/4 = (power 4)⁻¹ by norm_num [power]]
  filter_upwards [i.eventually h] with k g
  obtain ⟨s,j,v⟩ := g
  have o := available (k := k) (by decide : 0 < 4) p
    (Nat.floor_le (show 0 ≤ f k by unfold f;positivity)) v
  have m := (j.mono le_rfl o).lt z
  have b₁ : c*(k:ℝ)^((power 4)⁻¹) ≤ 2*f k := by
    unfold f
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have b₂ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (f k)) (by norm_num : (0:ℝ) < 2)
  exact b₁.trans_lt (b₂.trans_le (by exact_mod_cast m.le))

theorem eight (w : c < bound 4) :
    ∀ᶠ k : ℕ in atTop, c*(k:ℝ)^((5:ℝ)/4) < (ramsey 4 k:ℝ) :=
  lower (by decide) (by decide) w

theorem ten (w : c < bound 5) :
    ∀ᶠ k : ℕ in atTop, c*(k:ℝ)^((5:ℝ)/4) < (ramsey 5 k:ℝ) :=
  lower (by decide) (by decide) w
#print axioms lower
#print axioms eight
#print axioms ten
end Bounds555.Star
