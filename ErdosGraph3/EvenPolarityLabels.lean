import ErdosGraph3.EvenPolarityInterpolation
import ErdosGraph3.EvenParabolaResults

/-!
# Affine labels for the quadrangle polarity

Fixing the two colour parameters shifts the second coordinate
by a linear function of the first. Each ordered pair prescribes
one value of this function. The row and column embeddings are
injective for every fixed colour.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

namespace Suzuki
open Bounds572.Parabola

variable {F : Type} [Field F] {σ : F →+* F} {x y : F × F × F} {c : F × F}

def value (σ : F →+* F) (x y : F × F × F) := σ x.1 * y.1 - x.2.1 - y.2.2

def shade (σ : F →+* F) (x y : F × F × F) :=
  LinearTag.join x.1 (value σ x y) y.1 (value σ y x)

def row (σ : F →+* F) (c : F × F) (x : F × F × F) :=
  (σ x.1,x.2.1 + LinearTag.eval c x.1,σ x.2.2)

def col (σ : F →+* F) (c : F × F) (x : F × F × F) :=
  (some x.1,-x.2.2,-σ (x.2.1 + LinearTag.eval c x.1))

lemma row_inj (σ : F →+* F) (c : F × F) : Injective (row σ c) := by
  intro x y b
  simp only [row,Prod.mk.injEq] at b
  obtain ⟨a,t,w⟩ := b
  have e := σ.injective a
  rw [e] at t
  exact Prod.ext e (Prod.ext (add_right_cancel t) (σ.injective w))

lemma col_inj (σ : F →+* F) (c : F × F) : Injective (col σ c) := by
  intro x y b
  simp only [col,Prod.mk.injEq,Option.some.injEq,neg_inj] at b
  obtain ⟨a,t,w⟩ := b
  rw [a] at w
  exact Prod.ext a (Prod.ext (add_right_cancel (σ.injective w)) t)

lemma symmetric (h : x.1 ≠ y.1) : shade σ x y = shade σ y x :=
  LinearTag.reverse h _ _

lemma relation (b : shade σ x y = c) :
    x.2.1 + LinearTag.eval c x.1 + y.2.2 = σ x.1 * y.1 := by
  rw [← b,shade,LinearTag.hit,value]
  ring

end Suzuki
#print axioms Suzuki.row_inj
#print axioms Suzuki.col_inj
#print axioms Suzuki.symmetric
#print axioms Suzuki.relation
end Bounds555
