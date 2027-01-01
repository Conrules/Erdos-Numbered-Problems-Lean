import ErdosGraph3.GraphStarDepth

/-!
# Extracting two tails from a masked relative estimate

Test against indicators of high and low values separately.
The additive error then gives a bound on the mass of each tail.
-/

noncomputable section
namespace Bounds562.Star.Graph
open Finset Real Split
open scoped Classical

variable {X : Type} [Fintype X] {μ : Law X} {Z : X → ℝ}
  {ε R : ℝ}

def Inspected (μ : Law X) (Z : X → ℝ) (ε R : ℝ) :=
  ∀ P : ℝ → Prop, |mean μ (fun x => ind (P (Z x)) * Z x) -
    mean μ (fun x => ind (P (Z x)))| ≤
      ε/2 * mean μ (fun x => ind (P (Z x))) + ε/4 * exp (-R)

theorem Inspected.mass (p : 0 < ε) (u : Inspected μ Z ε R)
    (P : ℝ → Prop) (h : (∀ z, P z → ε ≤ z-1) ∨ (∀ z, P z → z-1 ≤ -ε)) :
    pr μ (fun x => P (Z x)) ≤ exp (-R)/2 := by
  let m := fun x => ind (P (Z x))
  have r := u P
  rw [←mean_sub] at r
  have a : ε * mean μ m ≤ |mean μ (fun x => m x * Z x - m x)| := by
    rw [←left]
    rcases h with s|s
    · apply le_trans _ (le_abs_self _)
      apply mean_mono
      intro x
      by_cases t : P (Z x)
      · rw [show m x = 1 from if_pos t,mul_one,one_mul]
        exact s _ t
      simp [m,ind,t]
    rw [←abs_neg]
    apply le_trans _ (le_abs_self _)
    rw [←zero_sub,←mean_const μ 0,←mean_sub]
    apply mean_mono
    intro x
    by_cases t : P (Z x)
    · rw [show m x = 1 from if_pos t,mul_one,one_mul]
      linarith only [s _ t]
    simp [m,ind,t]
  rw [event]
  change mean μ m ≤ _
  exact le_of_mul_le_mul_left (by
    change |mean μ (fun x => m x * Z x - m x)| ≤ ε/2*mean μ m + ε/4*exp (-R) at r
    linarith only [a,r]) p

theorem Inspected.tails (p : 0 < ε) (u : Inspected μ Z ε R) :
    pr μ (fun x => ε < |Z x - 1|) ≤ exp (-R) := by
  have y := u.mass p (fun z => ε < z-1) (.inl (fun _ q => le_of_lt q))
  have z := u.mass p (fun z => ε < -(z-1)) (.inr (fun z q => by
    change ε < -(z-1) at q
    linarith only [q]))
  refine le_trans ?_ ((add_le_add y z).trans ?_)
  · exact Star.union μ (fun _ t => lt_abs.mp t)
  exact le_of_eq (by ring)

#print axioms Inspected.tails
end Bounds562.Star.Graph
