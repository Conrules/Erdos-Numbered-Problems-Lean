import ErdosGraph3.RainbowAPLower
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# An explicit near-quadratic lower bound for Erdős 810

The four-term support condition allows the use of any
three-term progression-free set. We specialize to the
quantitative Behrend bound in Mathlib.
-/

noncomputable section
namespace Bounds810.AP
open Finset SimpleGraph
open scoped Classical

variable {n m b h u v d e k : ℕ} {x y z w : Fin n} {S T : Finset ℕ}

open Real

theorem roth_le_r4 (n : ℕ) : rothNumberNat n ≤ r4 n := by
  obtain ⟨S,sub,sz,h⟩ := rothNumberNat_spec n
  rw [← sz]
  apply r4_max sub
  intro a b c d ha hb hc _ e _
  have := h ha hb hc e
  omega

theorem behrend (hn : 2 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (c : Fin n → Fin n → Fin n),
      Rainbow G c ∧ (n:ℝ)^2 * exp (-4 * √(log n)) ≤ 16*G.edgeSet.ncard+4 := by
  obtain ⟨G,c,a,t⟩ := lower n
  refine ⟨G,c,a,?_⟩
  have b : (n:ℝ) * exp (-4 * √(log n)) ≤ r4 n :=
    Behrend.roth_lower_bound.trans (by exact_mod_cast roth_le_r4 n)
  have k : n*r4 n ≤ 16*G.edgeSet.ncard+4 :=
    (Nat.mul_le_mul_right _ (show n ≤ 2*(n-1) by omega)).trans
      ((Nat.le_add_right _ _).trans t)
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans (by exact_mod_cast k)

#print axioms roth_le_r4
#print axioms behrend
end Bounds810.AP
