import ErdosGraph3.EvenCliqueGap

/-!
# Fill each replicated fibre with a clique

There are no edges between points. From a copy of a line,
the next vertex either belongs to the same fibre or is a
point incident with the line.
-/

noncomputable section
namespace Bounds572.Clique
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n t q : ℕ}

abbrev Vertex (P L : Type) (t : ℕ) := P ⊕ (L × Fin t)

def filled (R : P → L → Prop) : Vertex P L t → Vertex P L t → Prop
  | .inl x, .inr l => R x l.1
  | .inr l, .inl x => R x l.1
  | .inr l, .inr u => l.1 = u.1 ∧ l.2 ≠ u.2
  | _, _ => False

def host (R : P → L → Prop) (t : ℕ) : SimpleGraph (Vertex P L t) where
  Adj := filled R
  symm := by
    constructor
    rintro (x|x) (y|y) e
    · exact e
    · exact e
    · exact e
    exact ⟨e.1.symm,e.2.symm⟩
  loopless := by
    constructor
    rintro (x|x) h
    · exact h
    exact h.2 rfl

def occupied : Vertex P L t → Prop
  | .inl _ => True
  | .inr _ => False

def lives (R : P → L → Prop) (l : L) : Vertex P L t → Prop
  | .inl x => R x l
  | .inr u => u.1 = l

variable {x y : Vertex P L t} {l : L}

lemma shifts (h : (host R t).Adj x y) (b : occupied x) : ¬ occupied y := by
  cases x <;> cases y <;> simp [host,filled,occupied] at *

lemma keeps (h : (host R t).Adj x y) (b : ¬ occupied x) (u : lives R l x) : lives R l y := by
  cases x with
  | inl _ => exact (b trivial).elim
  | inr v =>
    change v.1 = l at u
    subst l
    cases y with
    | inl _ => exact h
    | inr _ => exact h.1.symm

lemma forward_line {p : P} (h : (host R t).Adj (.inl p) y) :
    ∃ v : L × Fin t, y = .inr v ∧ R p v.1 := by
  cases y with
  | inl _ => exact False.elim h
  | inr v => exact ⟨v,rfl,h⟩

#print axioms shifts
#print axioms keeps
#print axioms forward_line
end Bounds572.Clique
