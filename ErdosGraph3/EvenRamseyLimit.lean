import ErdosGraph3.EvenRamseyBounds

/-!
# The leading coefficient for four-cycles

Take a prime just below the number of colours and leave
the remaining colours unused. The finite upper bound gives
the matching limit.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

open Filter Real
open scoped Topology

theorem lower_all {c : ℝ} (u : c < 1) :
    ∀ᶠ k : ℕ in atTop, c*(k:ℝ)^2 ≤ (ramsey 2 k:ℝ) := by
  have i : c < factor 1 1 1 2 := by simpa [factor]
  have g := powers (G := fun k => ramsey 2 k) (by decide) (by decide) (fun p h k w => by
    have e := square_lower ((isPrimePow_nat_iff p).mpr ⟨p,1,h,by decide,pow_one p⟩)
    simp only [one_mul,pow_one] at w ⊢
    exact (show p^2 ≤ ramsey 2 p by omega).trans (ramsey_mono le_rfl w)) i
  simpa using g

theorem square_limit :
    Tendsto (fun k : ℕ => (ramsey 2 k:ℝ)/(k:ℝ)^2) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro c i
    obtain ⟨x,y,z⟩ := exists_between i
    filter_upwards [lower_all z,eventually_gt_atTop (0:ℕ)] with k h b
    exact y.trans_le ((le_div_iff₀ (by positivity)).mpr h)
  intro c i
  have v : Tendsto (fun k : ℕ => (c-1)*k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr i)
  filter_upwards [v.eventually (eventually_gt_atTop 1),eventually_ge_atTop (3:ℕ)] with k u a
  have b : (ramsey 2 k:ℝ) ≤ (k:ℝ)^2 + k := by exact_mod_cast square_upper a
  have y : (0:ℝ) < k := by positivity
  rw [div_lt_iff₀ (by positivity)]
  linarith only [b,mul_lt_mul_of_pos_right u y]

#print axioms lower_all
#print axioms square_limit
end Bounds555
