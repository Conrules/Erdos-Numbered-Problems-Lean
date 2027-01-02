import ErdosGraph3.InducedTwelveOffsets

/-!
# The minimum nonempty even subfamilies

Check the base length and the allowed offsets on the 32 words.
Only even sets with base length six need the offset test.
-/

noncomputable section
namespace Bounds614.Twelve
open Finset SimpleGraph Real
open scoped Classical

open Subdivision
open Cycles
open Junction (SafeAt share)
open Assembly (Witness)

variable {P Q J : Finset (Fin 12)} {A : Finset (Fin 8)} {k n t m : ℕ}


set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem table : ∀ a b c d r : Bool,
    let J := paths a b c d r
    J.Nonempty → 6 ≤ (∑ i ∈ J, base i) ∧
      ((∑ i ∈ J, base i) = 6 → ∀ u, admissible J u) := by
  decide

theorem even_test (h : Euler (J.image edge)) (e : J.Nonempty) :
    6 ≤ (∑ i ∈ J, base i) ∧ ((∑ i ∈ J, base i) = 6 → ∀ u, admissible J u) := by
  obtain ⟨a,b,c,d,r,rfl⟩ := code h
  exact table a b c d r e

#print axioms table
#print axioms even_test
end Bounds614.Twelve
