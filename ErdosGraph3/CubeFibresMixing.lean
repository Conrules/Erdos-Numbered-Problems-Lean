import ErdosGraph3.CubeFibresShift

/-!
# A sharp finite mixing inequality for the replacement method

A q²-regular relation on q⁴ points in q² coordinate
classes is assumed to have at most one common neighbour
for any distinct pair, and none within a class. For any
set S, the ordered internal incidence count I satisfies
(q+1)|S|² ≤ q⁴|S| + q³I. The argument has no spectral
hypotheses. This gives an upper bound within the family
of lifts, with loops accounted for explicitly.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {U W : Type*} [Fintype U] {R : U → U → Prop} {S : Finset U}
  {π : U → W} {q d : ℕ} {x y : U}

lemma combine_bounds {s I M t : ℕ} (p : 0 < q) (u : M+t ≤ s^2+s*q^2)
    (l : (s*(q^2+q))^2 ≤ q^4*(M+2*q*I+s*q^2))
    (v : s^2 ≤ q^2*t) : (q+1)*s^2 ≤ q^4*s + q^3*I := by
  apply le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
  linarith only [l,Nat.mul_le_mul_left (q^4) u,Nat.mul_le_mul_left (q^2) v]

theorem mixing [Fintype W] (p : 0 < q)
    (size : Fintype.card U = q^4) (classes : Fintype.card W = q^2) (h : Thin R)
    (reg : ∀ x, count R x = q^2) (sep : Separates R π) (S : Finset U) :
    (q+1)*#S^2 ≤ q^4*#S + q^3*insideSum R S := by
  have e := lower_mass reg S q
  have b := class_bound π S
  rw [size] at e
  rw [classes] at b
  exact combine_bounds p (upper_mass h reg sep S) e b

theorem gain_ceiling [Fintype W] [LinearOrder S] (p : 0 < q)
    (size : Fintype.card U = q^4) (classes : Fintype.card W = q^2) (h : Thin R)
    (reg : ∀ x, count R x = q^2) (sep : Separates R π)
    (sym : ∀ ⦃x y⦄, R x y → R y x) (no : ∀ s ∈ S, ¬R s s) :
    q^3*(2*(liftGraph S sym).edgeSet.ncard + 2*loops R) + (q+1)*#S^2 ≤
      q^3*(4*q^6 + 4*#S*q^2) + q^4*#S := by
  have b := mixing p size classes h reg sep S
  have a := lift_count sym no
  rw [← inside_sum] at a
  simp only [reg,sum_const,card_univ,smul_eq_mul,Fintype.card_coe,size] at a
  unfold loops
  linarith only [b,congrArg (fun x => q^3*x) a]

#print axioms combine_bounds
#print axioms mixing
#print axioms gain_ceiling
end Bounds576
