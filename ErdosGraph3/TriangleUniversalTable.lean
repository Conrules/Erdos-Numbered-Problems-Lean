import ErdosGraph3.TriangleUniversalResult

/-!
# The Davis four-cycle replacement

For sharpness use Cinna Davis's construction, 12 December
2026, at https://itsdavis.com/solved-conjectures/results/erdos-544-ramsey-gaps/proof/.
The old labels A,B,C,D correspond to 0,1,2,3. The eight
new vertices form a cycle with the four opposite pairs added.
We check the construction against the local Rule.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

abbrev Four := Fin 4
abbrev Eight := Fin 8

def cycle4 : SimpleGraph Four where
  Adj x y := x.val / 2 ≠ y.val / 2
  symm := ⟨fun _ _ t => t.symm⟩
  loopless := ⟨fun _ t => t rfl⟩

def step8 (x y : Eight) :=
  x.val+1 = y.val ∨ y.val+1 = x.val ∨ x.val+4 = y.val ∨ y.val+4 = x.val ∨
    x.val+7 = y.val ∨ y.val+7 = x.val

def wagner : SimpleGraph Eight where
  Adj := step8
  symm := ⟨by intro x y;unfold step8;tauto⟩
  loopless := ⟨by intro x;unfold step8;omega⟩

instance cycleDec : DecidableRel cycle4.Adj := fun x y =>
  inferInstanceAs (Decidable (x.val / 2 ≠ y.val / 2))

instance wagnerDec : DecidableRel wagner.Adj := by
  intro x y
  change Decidable (step8 x y)
  unfold step8
  infer_instance

def attach (A : Finset Four) : Finset Eight :=
  (if 0 ∈ A then if 1 ∈ A then {6} else {0,6} else ∅) ∪
  (if 1 ∈ A then {1,3} else ∅) ∪
  (if 2 ∈ A then if 3 ∈ A then {2} else {2,4} else ∅) ∪
  (if 3 ∈ A then {5,7} else ∅)

lemma triangle_check {V : Type} {G : SimpleGraph V} {S : Finset V}
    (p : ∀ x y z, G.Adj x y → G.Adj x z → ¬G.Adj y z) :
    Limited G S 2 := by
  intro A _ h
  by_contra! k
  obtain ⟨x,y,z,a,b,c,i,j,l⟩ := two_lt_card_iff.mp k
  exact p x y z (h a b i) (h a c j) (h b c l)

lemma small4 : Limited cycle4 univ 2 := by
  apply triangle_check
  decide +kernel

lemma small8 : Limited wagner univ 2 := by
  apply triangle_check
  decide +kernel

#print axioms small4
#print axioms small8
end Bounds544.Interface
