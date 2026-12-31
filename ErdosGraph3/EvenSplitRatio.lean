import ErdosGraph3.EvenScaleGoal
import ErdosGraph3.EvenRamseyNumber

/-!
# Coefficients for repeated binary splitting

For exponent α=m/(m+1) the palette costs at successive
scales form a geometric sum. A fixed slack in the coefficient
allows rounding every scale to a slightly larger prime.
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

def power (m : ℕ) : ℝ := (m:ℝ)/(↑(m+1:ℕ))
def expense (m : ℕ) : ℝ := ((2:ℝ)^(power m)-1)⁻¹
def weight (m : ℕ) : ℝ := ((2:ℝ)^(power m)-1)^((power m)⁻¹)

lemma power_pos (u : 0 < m) : 0 < power m := by unfold power; positivity

lemma gap_pos (u : 0 < m) : 0 < (2:ℝ)^(power m)-1 :=
  sub_pos.mpr (one_lt_rpow (by norm_num) (power_pos u))

lemma expense_pos (u : 0 < m) : 0 < expense m := inv_pos.mpr (gap_pos u)

lemma weight_pos (u : 0 < m) : 0 < weight m :=
  Real.rpow_pos_of_pos (gap_pos u) _

lemma choose_ratio (u : 0 < m) (w : expense m < a) :
    ∃ b : ℝ, 1 < b ∧ b^m+a < a*2^(power m) := by
  have g : 1 < a*((2:ℝ)^(power m)-1) := by
    apply (div_lt_iff₀ (gap_pos u)).mp
    rw [one_div]
    exact w
  have l : (1:ℝ)^m + a < a*2^(power m) := by rw [one_pow]; linarith
  have h : Continuous (fun t : ℝ => t^m+a) := by fun_prop
  have z : Tendsto (fun t : ℝ => t^m+a) (𝓝[>] (1:ℝ)) (𝓝 ((1:ℝ)^m+a)) :=
    h.continuousWithinAt
  obtain ⟨b,i,j⟩ := (eventually_mem_nhdsWithin.and (z.eventually (gt_mem_nhds l))).exists
  exact ⟨b,i,j⟩

#print axioms power_pos
#print axioms gap_pos
#print axioms expense_pos
#print axioms weight_pos
#print axioms choose_ratio
end Bounds555
