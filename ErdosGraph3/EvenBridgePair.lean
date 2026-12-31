import ErdosGraph3.EvenPolarityOften

/-!
# A split into two unequal classes

To avoid a monochromatic six-cycle, reuse the larger
class's internal colouring on the smaller class and keep
all crossing colours separate.
-/

noncomputable section
namespace Bounds555.Bridge
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {a b k m n p q r s B N : ℕ} {x y z : ℝ}

variable {V W C : Type}

def side : V ⊕ W → Bool
  | .inl _ => false
  | .inr _ => true

def edges (f : V → W → C) (c : C) : V ⊕ W → V ⊕ W → C
  | .inl x,.inr y => f x y
  | .inr y,.inl x => f x y
  | _,_ => c

theorem cross {f : V → W → C} (c : C)
    (h : ∀ y, (cycleGraph 6).Free (graph (fun x l => f x l = y))) :
    Across 3 side (edges f c) := by
  constructor
  · rintro (x|x) (y|y) e <;> first | exact (e rfl).elim | rfl
  intro p i a y z
  apply h y
  refine from_wheel i ?_
  intro j
  have e := a j
  have w := z j
  cases h : p j <;> cases l : p (j+1) <;>
    rw [h,l] at e w <;> first | exact (e rfl).elim | exact w

theorem combine [Fintype C] (g : Paint 3 (Fin (a+1)) (Fin (b+1)) C)
    (h : a ≤ b) (w : Admits 3 (b+1) k) :
    Admits 3 (a+b+2) (Fintype.card C+k) := by
  obtain ⟨f,u⟩ := g
  let i := Fin.castLEEmb (Nat.succ_le_succ h)
  let l : Fin (a+1) ⊕ Fin (b+1) → Fin (b+1) := Sum.elim i id
  have e : ∀ x y, side x = side y → l x = l y → x = y := by
    rintro (x|x) (y|y) <;> simp [side,l]
  have t := (cross (f 0 0) u).bound (k := k) e (by simpa using w)
  simpa only [Fintype.card_sum,Fintype.card_fin,
    show a+1+(b+1) = a+b+2 by omega] using t
#print axioms cross
#print axioms combine
end Bounds555.Bridge
