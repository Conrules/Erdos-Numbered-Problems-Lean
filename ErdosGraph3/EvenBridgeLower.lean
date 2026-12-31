import ErdosGraph3.EvenBridgeBases

/-!
# A uniform lower bound for the six-cycle Ramsey number

The cost bound of 1.654 n^(2/3) gives a coefficient
at least 0.470107 in front of k^(3/2). The conclusion
holds for all sufficiently large k.
-/

noncomputable section
namespace Bounds555.Bridge
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {a b k m n p q r s B N : ℕ} {x y z : ℝ}

open Filter Real
open scoped Topology

lemma invert (g : (1654/1000:ℝ)^3*x^2 ≤ 1) (v : 0 < x) :
    (1654/1000:ℝ) ≤ (x^(power 2))⁻¹ := by
  apply (le_inv_comm₀ (by norm_num) (by positivity)).mpr
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast v.le,
    show power 2*↑(3:ℕ) = ↑(2:ℕ) by norm_num [power],Real.rpow_natCast]
  norm_num at g ⊢
  linarith

theorem lower (g : (1654/1000:ℝ)^3*x^2 ≤ 1) (v : 0 < x) :
    ∀ᶠ k : ℕ in atTop, x*(k:ℝ)^((3:ℝ)/2) < (ramsey 3 k:ℝ) := by
  rw [show (3:ℝ)/2 = (power 2)⁻¹ by norm_num [power]]
  let f (k : ℕ) := x*(k:ℝ)^((power 2)⁻¹)
  have t : Tendsto f atTop atTop :=
    ((tendsto_rpow_atTop (inv_pos.mpr (power_pos (by decide : 0 < 2)))).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop v
  have y : Tendsto (fun k => ⌊f k⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp t
  filter_upwards [y.eventually budget] with k h
  obtain ⟨s,j,l⟩ := h
  have r := l.trans (mul_le_mul_of_nonneg_right (invert g v) (mass_nn _))
  have p := available (k := k) (by decide : 0 < 2) v
    (Nat.floor_le (show 0 ≤ f k by unfold f;positivity)) r
  have z := (j.mono le_rfl p).lt (by decide)
  exact (Nat.lt_floor_add_one (f k)).trans_le (by exact_mod_cast z.le)

theorem six :
    ∀ᶠ k : ℕ in atTop, (470107:ℝ)/1000000*(k:ℝ)^((3:ℝ)/2) < (ramsey 3 k:ℝ) :=
  lower (by norm_num) (by norm_num)
#print axioms invert
#print axioms lower
#print axioms six
end Bounds555.Bridge
