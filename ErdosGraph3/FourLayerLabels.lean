import ErdosGraph3.FourLayerLayout

/-!
# Choosing the four layer parameters

Use the first pair of the cut with positive sign and the
second with negative sign. For a mixed pair of layers the
discriminant product is automatically minus a nonzero square.
For two layers in the same half we use the chosen cut.
-/

noncomputable section
namespace Bounds766.Layers
open Finset
open scoped Classical

variable {F : Type*} [Field F] {i j : Fin 4}

namespace Cut

variable (C : Cut F)

def val : Fin 4 → F
  | 0 => C.a
  | 1 => C.b
  | 2 => -C.c
  | 3 => -C.d

lemma small (u : i.val < 2) : IsSquare (C.val i) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact C.sa
  exact C.sb

lemma large (u : 2 ≤ i.val) : IsSquare (-C.val i) := by
  rcases (show i = 2 ∨ i = 3 by omega) with rfl|rfl
  · simpa [val] using C.sc
  simpa [val] using C.sd

lemma nonzero (i : Fin 4) : C.val i ≠ 0 := by
  fin_cases i
  · exact C.za
  · exact C.zb
  · exact neg_ne_zero.mpr C.zc
  exact neg_ne_zero.mpr C.zd

lemma apart (u : i.val < 2) (v : 2 ≤ j.val) : C.val i+C.val j ≠ 0 := by
  intro e
  apply C.test
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases (show j = 2 ∨ j = 3 by omega) with rfl|rfl <;>
    simp only [val,← sub_eq_add_neg] at e <;> simp [cross,e]

lemma unequal (neg : ¬ IsSquare (-1:F)) (lt : i < j) : C.val i ≠ C.val j := by
  rcases (show (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i.val < 2 ∧ 2 ≤ j.val) by
    omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨u,v⟩
  · exact C.ab
  · exact fun h => C.cd (neg_injective h)
  simpa only [neg_neg] using disjoint_sign neg (C.small u) (C.large v) (C.nonzero _)

lemma sep_lt (neg : ¬ IsSquare (-1:F)) (two : (2:F) ≠ 0) (lt : i < j) :
    separated C.val i j := by
  rcases (show (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i.val < 2 ∧ 2 ≤ j.val) by
    omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨u,v⟩
  · refine ⟨2,3,by decide,?_⟩
    simp only [val]
    convert C.test using 2
    unfold cross
    ring
  · refine ⟨0,1,by decide,?_⟩
    simp only [val]
    convert C.test using 2
    unfold cross
    ring
  refine ⟨i,j,?_,opposite neg two (C.small u) (C.large v)
    (C.nonzero _) (C.nonzero _) (C.apart u v)⟩
  intro k x y
  unfold allow at x y
  omega

def layout (neg : ¬ IsSquare (-1:F)) (two : (2:F) ≠ 0) : Layout F where
  t := C.val
  one := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact (C.unequal neg h e).elim
    · exact h
    exact (C.unequal neg h e.symm).elim
  two := two
  nz := C.nonzero
  sep := by
    intro i j h
    rcases lt_or_gt_of_ne h with a|a
    · exact C.sep_lt neg two a
    exact (C.sep_lt neg two a).symm

end Cut

#print axioms Cut.apart
#print axioms Cut.sep_lt
#print axioms Cut.layout
end Bounds766.Layers
