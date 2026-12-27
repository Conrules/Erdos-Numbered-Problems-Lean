import ErdosGraph3.LineLongGap
import Mathlib.Tactic.FieldSimp

/-!
# Converting the gap to an edge threshold

At the chosen parameter the budget is exactly L/(30·16^j).
Equality at the final edge threshold is already impossible.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

def critical (j L : ℕ) : ℝ := (15*16^j+L)/(45*16^j)

namespace Growth
variable {j L b : ℕ} (g : Growth j L b)
include g

theorem critical_cap : critical j L ≤ 17/50 := by
  have a := g.allowable
  have e : (4:ℝ)^j ≤ 16^j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  unfold critical
  rw [div_le_iff₀ (by positivity)]
  linarith only [a,e,show (0:ℝ) ≤ L by positivity]

omit g in
theorem critical_gap (j L : ℕ) :
    30*16^j*gap (critical j L) = (L:ℝ) := by
  have h : (16:ℝ)^j ≠ 0 := by positivity
  unfold gap critical
  field_simp
  ring

theorem exclude {V : Type*} [Fintype V] {C : Chain V} {W : Density C}
    {k : ℕ} (hw : W.Realizes k) (h₀ : k ≤ 2*j) (h₁ : 2*j ≤ k+1)
    (B : Screen C (critical j L) W) : False := by
  have e := B.gap_growth hw (show 2*j=k+(2*j-k) by omega)
    (show 2*j-k ≤ 1 by omega) g g.critical_cap
  rw [critical_gap] at e
  exact (lt_irrefl _) e

end Growth

theorem critical_pos (j L : ℕ) : 0 < critical j L := by unfold critical; positivity

theorem density_threshold {j L m d t : ℕ}
    (h : 45*16^j*d^t ≤ 2*(15*16^j+L)*m) :
    (d:ℝ)^t ≤ critical j L * (2*(m:ℝ)) := by
  unfold critical
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have e : (45:ℝ)*16^j*d^t ≤ 2*(15*16^j+L)*m := by exact_mod_cast h
  linarith only [e]
#print axioms Growth.critical_cap
#print axioms Growth.critical_gap
#print axioms Growth.exclude
#print axioms density_threshold
end Bounds934
