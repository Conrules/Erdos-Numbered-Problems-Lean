import ErdosGraph3.EvenParabolaPack
import ErdosGraph3.EvenScaleGoal

/-!
# The six-cycle case of Erdős problem 572

The affine family gives every lower coefficient strictly
below 2 / 3^(4/3) at all sufficiently large orders. The extra
direction gives another explicit finite-order estimate.
-/

noncomputable section
namespace Bounds572.Parabola
open Finset SimpleGraph Function
open scoped Classical

variable {F : Type} [Field F] {x y : F × F × F} {d a b : F} {m n t q : ℕ}

theorem finite (h : IsPrimePow q) (b : 3*q^3 ≤ n) : 2*q^4 ≤ ex n 3 := by
  obtain ⟨F,_,_,s⟩ := field_of_size h
  exact regular F s (by decide : 2 < 3) b

theorem extended (h : IsPrimePow q) (b : 3*q^3+q^2 ≤ n) : 2*(q+1)*q^3 ≤ ex n 3 := by
  obtain ⟨F,_,_,s⟩ := field_of_size h
  exact larger F s (by decide : 2 < 3) b

theorem six : Growth 3 3 2 :=
  growth (by decide) (by decide) (fun _ h _ b => finite h b)

theorem erdos_572_three :
    ∃ c > (0:ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      c*(n:ℝ)^(1+1/(3:ℝ)) ≤ (extremalNumber n (cycleGraph (2*3)):ℝ) := by
  simpa only [Goal,Nat.cast_ofNat] using six.goal (by decide) (by decide)

#print axioms finite
#print axioms extended
#print axioms six
#print axioms erdos_572_three
end Bounds572.Parabola
