import ErdosGraph3.EvenPolarityField
import ErdosGraph3.EvenTwistResults

/-!
# Two simultaneous interpolation conditions

For the twisted cubic geometry use two affine functions of
the first coordinate. They shift two independent coordinates
of the vertex. A pair with distinct first coordinates gives
one unordered interpolation problem for each function.
-/

noncomputable section
namespace Bounds555.Ree
open Function Bounds572 Bounds572.Twist
open scoped Classical

variable {F : Type} [Field F] {σ : F →+* F} {x y : Point F}
  {q n k d : ℕ}

abbrev Colour (F : Type) := (F × F) × (F × F)

variable {c : Colour F}

def need (σ : F →+* F) (x y : Point F) := σ (X x)*X y - Y x + U y
def need₂ (σ : F →+* F) (x y : Point F) := σ (X x)*X y^2 - Z x + H y

def shade (σ : F →+* F) (x y : Point F) : Colour F :=
  (LinearTag.join (X x) (need σ x y) (X y) (need σ y x),
    LinearTag.join (X x) (need₂ σ x y) (X y) (need₂ σ y x))

def first (c : Colour F) (x : Point F) := Y x + LinearTag.eval c.1 (X x)
def second (c : Colour F) (x : Point F) := Z x + LinearTag.eval c.2 (X x)

lemma symmetric (h : X x ≠ X y) : shade σ x y = shade σ y x :=
  Prod.ext (LinearTag.reverse h _ _) (LinearTag.reverse h _ _)

lemma hit (w : shade σ x y = c) :
    first c x = U y + σ (X x)*X y ∧ second c x = H y + σ (X x)*X y^2 := by
  rw [← w]
  simp only [first,second,shade,LinearTag.hit,need,need₂]
  constructor <;> ring

def row (σ : F →+* F) (c : Colour F) (x : Point F) : Point F :=
  (σ (X x), first c x, second c x, -σ (U x),
    σ (H x) - first c x*second c x + σ (X x)*σ (U x))

def col (σ : F →+* F) (c : Colour F) (x : Point F) : Option F × Index F :=
  (some (X x), U x, H x, -σ (first c x), σ (second c x) - U x*H x)

#print axioms symmetric
#print axioms hit
end Bounds555.Ree
