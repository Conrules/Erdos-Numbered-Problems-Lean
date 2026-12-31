import ErdosGraph3.EvenPolarityField
import ErdosGraph3.EvenSplitLower

/-!
# Sublinear cost of colouring the individual parts

The elementary binary split estimate is enough inside each
part. Given ε>0 it needs at most εn colours on n vertices
for all sufficiently large n.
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

variable {ε : ℝ}

lemma below_one (m : ℕ) : power m < 1 := by
  rw [power,div_lt_one (by positivity)]
  exact_mod_cast Nat.lt_succ_self m

theorem ScaleFamily.leftover (h : ScaleFamily d m)
    (z : 2 ≤ d) (u : 0 < m) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, Admits d n k ∧ (k:ℝ) ≤ ε*n := by
  let a := expense m + 1
  have y : expense m < a := by unfold a;linarith
  have g : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)-power m)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr (below_one m))).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.budget z u y,(g.const_mul_atTop e).eventually (eventually_ge_atTop a),
    eventually_gt_atTop (0:ℕ)] with n w l b
  obtain ⟨k,p,i⟩ := w
  refine ⟨k,p.mono (by omega) le_rfl,i.trans ?_⟩
  have v := mul_le_mul_of_nonneg_right l (show 0 ≤ (n:ℝ)^(power m) by positivity)
  rwa [mul_assoc,← Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_one] at v

lemma power_limit (u : 0 < m) :
    Tendsto (fun q : ℕ => q^m) atTop atTop := by
  refine tendsto_atTop.2 (fun a => ?_)
  filter_upwards [eventually_ge_atTop a] with q b
  exact b.trans (Nat.le_self_pow u.ne' _)

#print axioms below_one
#print axioms ScaleFamily.leftover
#print axioms power_limit
end Bounds555
