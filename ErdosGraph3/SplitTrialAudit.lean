import ErdosGraph3.SplitTrialPositive

/-!
# Logical strength of the one-input criterion

For each configuration the condition on the selected
inputs is equivalent to the Ramsey inequality at its
prescribed order. Indeed the condition is vacuous when
that order already forces a monochromatic set. Thus the
remaining existence step has genuine mathematical content.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

open Early
variable {s i j k n q C N t : ℕ}

lemma size_ge (v : Config C s j n t) : n ≤ size v := by
  have r : (n:ℝ) ≤ v.plan.radius s :=
    (Nat.cast_le.mpr v.big.2).trans (v.radius_bound s)
  have y : (n:ℝ) ≤ 4*exp (v.plan.radius s) := by
    linarith only [r,add_one_le_exp (v.plan.radius s),exp_pos (v.plan.radius s)]
  exact Nat.cast_le.mp (y.trans (Nat.le_ceil _))

lemma excludes (v : Config C s j n t) (h : Bounds562.R 3 n ≤ size v)
    {f : Finset (Fin (size v)) → Bool}
    (b : Step.Avoid f 3 n false) (a : Step.Avoid f 3 n true) : False := by
  obtain ⟨S,w,(_|_),u⟩ := upper.mp h f
  · exact b S w u
  exact a S w u

theorem target_iff (v : Config C s j n t) :
    Target v ↔ Bounds562.R 3 n ≤ size v :=
  ⟨fun z => enough v z (size_ge v),fun h _ b a => (excludes v h b a).elim⟩

theorem example_iff (v : Config C s j n t) :
    ExampleAt v ↔ size v < Bounds562.R 3 n := by
  constructor
  · rintro ⟨f,b,a,_⟩
    exact lt_of_not_ge fun h => excludes v h b a
  exact fun h => example_of_failure v (fun z => h.not_ge ((target_iff v).mp z))

#print axioms size_ge
#print axioms target_iff
#print axioms example_iff
end Bounds562.Trial
