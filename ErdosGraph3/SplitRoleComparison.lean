import ErdosGraph3.SplitRoleEntropy
import ErdosGraph3.SplitRoleRepeated

/-!
# From a failed test to an actual low-cost law

Projection costs a factor two and a quarter of the allowed exception.
Each duplication is then paid for by the number of copies. At the
end the finite variational estimate uses the entire product of these
numbers as a coefficient of the logarithmic budget.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

open Split

/-- One projected comparison. The initial projection and the exact
factorizations for copying are data. No output mass estimate is
assumed. The event P enforces all retained hard conditions. -/
structure Trial (L τ z : ℝ) where
  X : Type
  fin : Fintype X
  ν : @Law X fin
  P : X → Prop
  g : X → ℝ
  u : X → ℝ
  k : ℕ
  x : ℝ
  y : ℝ
  gn : ∀ i, 0 ≤ g i
  projection : z ≤ 2*x + τ/4
  copies : Chain L k x y
  final : letI := fin
          y ≤ part ν g (fun i => P i ∧ log (g i) + u i < L)

attribute [instance] Trial.fin

variable {τ L z A : ℝ} {m : ℕ}

def Trial.discount (t : Trial L τ z) (A : ℝ) :=
    ∃ σ : Law t.X, allowed σ t.ν t.P ∧ cost σ t.ν t.u < L + A

theorem Trial.move (t : Trial L τ z) (pt : 0 < τ) (ut : τ ≤ 1) (step : t.k ≤ m)
    (budget : (m:ℝ) * log (8/τ) ≤ A) (big : τ < z) : t.discount A := by
  have input : 2*(τ/8) ≤ t.x := by linarith [t.projection]
  have p := t.copies.propagate (by positivity : 0 ≤ τ/8) input
  have b : exp (-A) ≤ (τ/8)^m := by
    rw [← Real.exp_log (show 0 < (τ/8)^m by positivity),exp_le_exp,Real.log_pow,
      show τ/8 = (8/τ)⁻¹ by rw [inv_div],log_inv]
    linarith
  have j := pow_le_pow_of_le_one (by positivity : 0 ≤ τ/8) (by linarith : τ/8 ≤ 1) step
  have f : exp (-A) ≤ t.y := (b.trans j).trans ((show (τ/8)^t.k ≤ 2 * (τ/8)^t.k by
    linarith [show 0 ≤ (τ/8)^t.k by positivity]).trans p)
  obtain ⟨σ,h,k⟩ := cheap (u := t.u) t.gn (f.trans t.final) (fun _ a _ _ => a.2)
  exact ⟨σ,fun i g => ⟨(h i g).1,(h i g).2.1⟩,k⟩

#print axioms Trial.move
end Bounds562.Role
