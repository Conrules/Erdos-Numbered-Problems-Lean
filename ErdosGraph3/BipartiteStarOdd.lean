import ErdosGraph3.BipartiteStarGrouping

/-!
# One-factorization in odd modulus

At an odd product kt the cyclic proper colouring extends
to kt+1 vertices. Pairing residues uses the unit 2.
-/

noncomputable section
namespace Bounds558.Star
open Finset SimpleGraph Real
open scoped Classical

open Moment (R forced ceiling)
variable {V I : Type} {n k s m t u d : ℕ}
  {C : Fin k → V → V → Prop}


/-- Sum on finite points, with the diagonal reassigned to a new vertex. -/
def extend (x y : Option (ZMod n)) : ZMod n :=
  match x, y with
  | some i, some j => i+j
  | none, some i | some i, none => i+i
  | none, none => 0

theorem extendProper (o : Odd n) : Proper (@extend n) := by
  have h : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr o)
  constructor
  · rintro (_|x) (_|y) <;> simp [extend,add_comm]
  rintro (_|x) (_|y) (_|z) a b e <;> simp [extend] at a b e ⊢
  · rw [←two_mul,←two_mul] at e
    exact h.mul_left_cancel e
  · exact (b e).elim
  · exact (a e.symm).elim
  exact e

theorem oddProduct (a : 1 ≤ k) (b : Odd (k*t)) : k*t+1 < R k 1 (t+1) := by
  let : NeZero (k*t) := ⟨by obtain ⟨_,e⟩ := b; omega⟩
  simpa only [Fintype.card_option,ZMod.card] using
    (extendProper b).lower (ZMod.card (k*t)) a

#print axioms extendProper
#print axioms oddProduct
end Bounds558.Star
