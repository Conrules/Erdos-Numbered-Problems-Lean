import ErdosGraph3.BicliqueCodeScale

/-!
# A bound on the number of signed rows

For n = r^4, at most 6 r^7 rows can exceed the
specified separation in the given length range.
-/

noncomputable section
namespace Bounds560.Code
open Finset Real
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y : Finset W} {v : V → W → ℝ}
  {x y : V} {i j : W} {a b c d t u r p q z : ℝ}

theorem packing (a : 8 ≤ r) (s : Signs v)
    (l : 4*r^4-8*r^3 ≤ (#Y:ℝ)) (u : (#Y:ℝ) ≤ 5*r^4)
    (h : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dot Y v x y ≤ limit r) :
    (#X:ℝ) ≤ 6*r^7 := by
  have p : 0 < r := by linarith
  rcases eq_or_ne (#X) 0 with e|e
  · rw [e,Nat.cast_zero]
    positivity
  have j : 0 < (#X:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero e)
  obtain ⟨d,f,b⟩ := coefficient a l
  have m := (lower s X Y d f).trans (upper s h (shift r))
  have g := diagonal a (Nat.cast_nonneg _) u
  have n := ((mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans m).trans
    (mul_le_mul_of_nonneg_left g j.le)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 32*r^5*(#X:ℝ))
  linarith only [n,show 0 ≤ (#X:ℝ)*r^12 by positivity]
#print axioms packing
end Bounds560.Code
