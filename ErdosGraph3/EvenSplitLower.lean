import ErdosGraph3.EvenSplitCost
import ErdosGraph3.EvenSplitInvert

/-!
# Ramsey lower bounds for every large palette

Apply the binary splitting strategy of Li and Lih to the
finite field constructions, retaining the geometric constant.
See also arXiv:1610.00372, proof of Proposition 2.1.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d]

open Filter Real
open scoped Topology
variable {a b c x y : ℝ}

theorem ScaleFamily.lower (h : ScaleFamily d m) (z : 2 ≤ d)
    (u : 0 < m) (w : c < weight m) :
    ∀ᶠ k : ℕ in atTop, c*(k:ℝ)^((power m)⁻¹) < (ramsey d k:ℝ) := by
  obtain ⟨x,l,y⟩ := exists_between (max_lt w (weight_pos u))
  obtain ⟨e,p⟩ := max_lt_iff.mp l
  let f (k : ℕ) := x*(k:ℝ)^((power m)⁻¹)
  have t : Tendsto f atTop atTop :=
    ((tendsto_rpow_atTop (inv_pos.mpr (power_pos u))).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop p
  have a : Tendsto (fun k => ⌊f k⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp t
  filter_upwards [a.eventually (h.budget z u (allowance u p y))] with k b
  obtain ⟨r,i,j⟩ := b
  have v := available (k := k) u p (Nat.floor_le (show 0 ≤ f k by unfold f;positivity)) j
  have s := (i.mono le_rfl v).lt z
  apply lt_of_le_of_lt (show c*(k:ℝ)^((power m)⁻¹) ≤ f k from
    mul_le_mul_of_nonneg_right e.le (by positivity))
  exact (Nat.lt_floor_add_one (f k)).trans_le (by exact_mod_cast s.le)

theorem six {c : ℝ} (w : c < weight 2) :
    ∀ᶠ k : ℕ in atTop, c*(k:ℝ)^((3:ℝ)/2) < (ramsey 3 k:ℝ) := by
  rw [show (3:ℝ)/2 = (power 2)⁻¹ by norm_num [power]]
  exact six_family.lower (by decide) (by decide) w

theorem eight {c : ℝ} (w : c < weight 4) :
    ∀ᶠ k : ℕ in atTop, c*(k:ℝ)^((5:ℝ)/4) < (ramsey 4 k:ℝ) := by
  rw [show (5:ℝ)/4 = (power 4)⁻¹ by norm_num [power]]
  exact eight_family.lower (by decide) (by decide) w

theorem ten {c : ℝ} (w : c < weight 4) :
    ∀ᶠ k : ℕ in atTop, c*(k:ℝ)^((5:ℝ)/4) < (ramsey 5 k:ℝ) := by
  rw [show (5:ℝ)/4 = (power 4)⁻¹ by norm_num [power]]
  exact ten_family.lower (by decide) (by decide) w

#print axioms ScaleFamily.lower
#print axioms six
#print axioms eight
#print axioms ten
end Bounds555
