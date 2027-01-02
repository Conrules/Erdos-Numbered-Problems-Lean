import ErdosGraph3.SplitRoleEntropy

/-!
# An entropy bound for the retained joint measure

A strict lower bound on the mass gives a strict upper bound for the
cost of a feasible trial, even if the pointwise score cap is attained.
Only the support of positive weighted mass matters.
-/

noncomputable section
namespace Bounds562.Star.Attach
open Finset SimpleGraph Real
open scoped Classical

open Split Role

variable {X : Type} [Fintype X] {σ : Law X} {P : X → Prop} {g u : X → ℝ} {a d : ℝ}

theorem tilt (gn : ∀ x, 0 ≤ g x) (p : exp (-d)/8 < part σ g P)
    (h : ∀ x, P x → 0 < g x → 0 < σ x → log (g x) + u x ≤ a) :
    ∃ ρ : Law X, allowed ρ σ P ∧ (∀ x, 0 < ρ x → 0 < g x) ∧
      Role.cost ρ σ u < a + d + log 8 := by
  have b : 0 < exp (-d)/8 := by positivity
  have m := b.trans p
  have y := log_lt_log b p
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at y
  refine ⟨restrictedLaw σ P gn m,?_,?_,cost_lt ?_⟩
  · intro x hx
    have j := valid gn m hx
    exact ⟨j.2.2.1,j.1⟩
  · exact fun x hx => (valid gn m hx).2.1
  intro x hx
  obtain ⟨i,j,k,l⟩ := valid gn m hx
  rw [l]
  linarith only [h x i j k,y]

#print axioms tilt
end Bounds562.Star.Attach
