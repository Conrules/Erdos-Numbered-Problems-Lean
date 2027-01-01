import ErdosGraph3.RamseyFloorPreserve

/-!
# A single two-colour rule for all edge sizes at least nine

If the first split has two or three leaves on its smaller side,
use the caterpillar status of the opposite side with opposite
conventions for the two sizes. In the interior use the parity
of the left size. With initial singleton splits, red instead
requires at least two of them, an even core size, and gap at
least two. True represents red and false represents blue.
-/

noncomputable section
namespace Bounds562.Step.Low
open Finset Bounds86 Bounds564.Cube Shape
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

def initial (p q : Shape) : Bool :=
  if mass p = 2 then decide (0 < gap q)
  else if mass q = 2 then decide (0 < gap p)
  else if mass p = 3 then decide (gap q = 0)
  else if mass q = 3 then decide (gap p = 0)
  else decide (mass p % 2 = 0)

def start : Shape → Bool
  | tip => false
  | join p q => initial p q

def rule (t : Shape) : Bool :=
  if mass (core t) = mass t then start t
  else decide (mass (core t)+2 ≤ mass t ∧ mass (core t)%2 = 0 ∧ 2 ≤ gap t)

lemma direct (i : 2 ≤ mass p) (j : 2 ≤ mass q) :
    rule (join p q) = initial p q := by
  have v : Broad (join p q) := ⟨_,_,i,j,rfl⟩
  rw [rule,v.fixed,if_pos rfl,start]

lemma later (v : Broad t) (h : Extend t d u) (a : 0 < d) :
    rule u = decide (2 ≤ d ∧ mass t%2 = 0 ∧ 2 ≤ gap t) := by
  rw [rule,h.base v,h.size,h.defect,if_neg (by omega)]
  simp

def Hit (z : Bool) (m : ℕ) (t : Shape) :=
  ∃ u, Minor u t ∧ mass u = m ∧ 0 < gap u ∧ rule u = z

lemma Hit.up (h : Hit z m u) (i : Minor u t) : Hit z m t := by
  obtain ⟨v,l,g⟩ := h
  exact ⟨v,l.trans i,g⟩

lemma Hit.base (i : Minor x p) (j : Minor y q) (a : 2 ≤ mass x) (b : 2 ≤ mass y)
    (g : mass x + mass y = m) (w : initial x y = z) :
    Hit z m (join p q) := by
  have v : Broad (join x y) := ⟨_,_,a,b,rfl⟩
  exact ⟨_,.both i j,g,v.positive,(direct a b).trans w⟩

lemma Hit.tail (h : Extend t d u) (i : Minor v t) (g : Broad v)
    (j : mass v < m) (l : m ≤ mass v + d)
    (w : decide (2 ≤ m-mass v ∧ mass v%2 = 0 ∧ 2 ≤ gap v) = z) : Hit z m u := by
  obtain ⟨q,e,f⟩ := h.select i (show m-mass v ≤ d by omega)
  exact ⟨_,e,by rw [f.size]; omega,by rw [f.defect]; exact g.positive,
    (later g f (by omega)).trans w⟩

#print axioms direct
#print axioms later
#print axioms Hit.tail
end Bounds562.Step.Low
