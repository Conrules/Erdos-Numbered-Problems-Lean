import ErdosGraph3.SplitDeleteLift

/-!
# Error propagation for a sequence of deletions

Use a common upper estimate for the additive loss at each step.
The resulting linear dependence on the number of scopes is sufficient
to keep sharp exponents polynomial.
-/

noncomputable section
namespace Bounds562.Star.Delete
open Finset SimpleGraph Real
open scoped Classical

variable {I : Type} [DecidableEq I] {U R : Finset I} {f : Finset I → ℝ}
  {p a b : ℝ} {k : ℕ}

def budget (p : ℝ) (k : ℕ) (a b : ℝ) := p^k * (a + k*b)

theorem advance (hp : 1 ≤ p) (hb : 0 ≤ b) (k : ℕ) (a : ℝ) :
    p * budget p k a b + b ≤ budget p (k+1) a b := by
  have h := le_mul_of_one_le_left hb (one_le_pow₀ hp (n := k+1))
  unfold budget
  rw [Nat.cast_add,Nat.cast_one,pow_succ] at *
  linarith only [h]

theorem iterate (hp : 1 ≤ p) (hb : 0 ≤ b) (ha : 0 ≤ f R) (sub : R ⊆ U)
    (step : ∀ V, R ⊆ V → V ⊆ U → ∀ i ∈ V, i ∉ R → f V ≤ p*f (V.erase i) + b) :
    f U ≤ budget p U.card (f R) b := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases e : U ⊆ R
    · have j := Subset.antisymm e sub
      rw [j,budget]
      exact (le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp))
    obtain ⟨i,u,r⟩ := not_subset.mp e
    have y : R ⊆ U.erase i := by
      intro l g
      exact mem_erase.mpr ⟨fun q => r (q ▸ g),sub g⟩
    have z := ih (U.erase i) (erase_ssubset u) y (fun V a c =>
      step V a (c.trans (erase_subset _ _)))
    apply (step U sub Subset.rfl i u r).trans
    rw [← card_erase_add_one u]
    exact (add_le_add (mul_le_mul_of_nonneg_left z (by linarith)) le_rfl).trans
      (advance hp hb _ _)

#print axioms advance
#print axioms iterate
end Bounds562.Star.Delete
