import ErdosGraph3.SplitTrialTransition

/-!
# Ordinary density witnesses required by a positive answer

A double-exponential lower bound for triples, or the iterated
logarithm assertion at even one fixed uniformity, would imply
these diffuse, deletion-resistant examples throughout the
large parameter range. This is a necessary condition only.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

open Early

variable {s i j n q C N t : ℕ}

def ExampleAt (v : Config C s j n t) :=
  ∃ f : Finset (Fin (size v)) → Bool, Step.Avoid f 3 n false ∧ Step.Avoid f 3 n true ∧
    ∃ i < s, ChangeOfScale f v.plan j n i

theorem example_of_failure (v : Config C s j n t) (z : ¬Target v) : ExampleAt v := by
  unfold Target at z
  push Not at z
  obtain ⟨f,b,a,_⟩ := z
  have r : (n:ℝ) ≤ v.plan.radius s :=
    (Nat.cast_le.mpr v.big.2).trans (v.radius_bound s)
  have y : (n:ℝ) ≤ 4*exp (v.plan.radius s) := by
    linarith only [r,add_one_le_exp (v.plan.radius s),exp_pos (v.plan.radius s)]
  exact ⟨f,b,a,transition v (Nat.cast_le.mp (y.trans (Nat.le_ceil _))) (Nat.le_ceil _) a b⟩

theorem from_double (d : Rado.Double) (C : ℕ) :
    ∃ S : ℕ, ∀ s ≥ S, ∀ j ≥ s, ∀ h : width C ≤ j,
      ExampleAt (configure (s := s) h) := by
  obtain ⟨S,t⟩ := barriers d C
  exact ⟨S,fun s v j w h => example_of_failure _ (t s v j w h)⟩

open Filter Asymptotics

theorem from_fixed {r : ℕ} (u : 3 ≤ r)
    (d : (fun k => log^[r-1] (Bounds562.R r k)) =Θ[atTop] (fun k : ℕ => (k:ℝ))) (C : ℕ) :
    ∃ S : ℕ, ∀ s ≥ S, ∀ j ≥ s, ∀ h : width C ≤ j,
      ExampleAt (configure (s := s) h) :=
  from_double ((Rado.fixed_iff u).mp d) C

#print axioms example_of_failure
#print axioms from_double
#print axioms from_fixed
end Bounds562.Trial
