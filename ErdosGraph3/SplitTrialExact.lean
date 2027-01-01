import ErdosGraph3.SplitTrialPersistent

/-!
# The exact quantifiers of the selected-input condition

Failure of the double-exponential bound is equivalent to
success at arbitrarily late dyadic orders for each fixed
prefix length. It is also equivalent to the earlier
criterion using just unboundedly many lengths. This does
not prove the existence of a successful split.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

open Early
variable {s i j k n q C N t : ℕ}

def Often (C : ℕ) :=
  ∀ s J : ℕ, ∃ j ≥ J, ∃ h : width C ≤ j, Target (configure (s := s) h)

theorem often_iff (C : ℕ) : Often C ↔ ¬Rado.Double := by
  rw [double_iff_persistent C]
  unfold Persistent
  push Not
  have a {s j n t : ℕ} (v : Config C s j n t) : ¬ExampleAt v ↔ Target v := by
    rw [example_iff,target_iff,not_lt]
  simp only [a,Often]

theorem targets_iff (C : ℕ) : Targets C ↔ ¬Rado.Double := by
  refine ⟨against_triples,fun z S => ?_⟩
  obtain ⟨j,u,h,w⟩ := (often_iff C).mpr z S S
  exact ⟨S,le_rfl,j,u,h,w⟩

open Filter Asymptotics

theorem targets_iff_failure {r : ℕ} (p : 3 ≤ r) (C : ℕ) :
    Targets C ↔ ¬ ((fun k => log^[r-1] (Bounds562.R r k)) =Θ[atTop]
      (fun k : ℕ => (k:ℝ))) := by
  rw [targets_iff,Rado.fixed_iff p,Rado.Double]

#print axioms often_iff
#print axioms targets_iff
#print axioms targets_iff_failure
end Bounds562.Trial
