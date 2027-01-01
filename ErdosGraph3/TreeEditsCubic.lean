import ErdosGraph3.TreeEditsRatio

/-!
# A cubic cost for blocking triples

Sampling 2t vertices gives a lower bound on the number of triples
that must be marked to hit every set larger than t. The denominator
is quadratic in t, since the sample allows t deletions.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

theorem cubic (w : Marks S F t) (u : F ⊆ S.powersetCard 3)
    (a : 1 ≤ t) (b : 2*t ≤ #S) :
    (#S:ℝ)^3 ≤ 8*#F*t^2 := by
  have g := polynomial w u (by decide) (by omega : t < 2*t) b
  rw [show 2*t-t = t by omega] at g
  have h : (t:ℝ)*(#S:ℝ)^3 ≤ #F*(2*(t:ℝ))^3 := by exact_mod_cast g
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < t)
  linarith only [h]

#print axioms cubic
end Bounds564.Edits
