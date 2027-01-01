import ErdosGraph3.RamseyObstructionEquivalence

/-!
# Lower obstructions for the ordered shape model

Unit increments in both colours cannot work in this model.
Up to input uniformity four, even increments (1,d) cannot work
at any size k at least d+2 with k ≥ 3. At input uniformities
five or six, the (+1,+2) step needs a common size of at least
eight. The unrestricted colouring problem has more freedom.
-/

noncomputable section
namespace Bounds562.Step.Barrier
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

variable {d e h L : ℕ} {F : Shape → Option Bool}
  {c : Finset (Fin n) → Bool}

variable {D E : Finset (Fin n)} {S T : Finset (Word n)}

theorem not_both_one (p : 1 ≤ r) (q : r ≤ k) (a : 3 ≤ k) :
    ¬ ViaShapes r k 1 1 := by
  intro v
  obtain ⟨f,i,j⟩ := v.pair p q
  exact unit a i j

theorem not_low (p : 1 ≤ r) (x : r ≤ 4) (q : r ≤ k)
    (a : 3 ≤ k) (y : d+2 ≤ k) : ¬ ViaShapes r k 1 d := by
  intro v
  obtain ⟨f,i,j⟩ := v.pair p q
  exact low x a y i j

theorem eight_minimum (p : 5 ≤ r) (x : r ≤ 6) (q : r ≤ k)
    (v : ViaShapes r k 1 2) : 8 ≤ k := by
  by_contra! h
  obtain ⟨f,i⟩ := v.pair (by omega) q
  obtain ⟨a,b⟩ := i.grow (by omega) (by omega) (by omega : k ≤ 7)
  rcases show r = 5 ∨ r = 6 by omega with rfl|rfl
  · exact barrier5 a b
  exact barrier6 a b

lemma not_equal (p : 4 ≤ r) (v : ViaShapes r r 1 2) : False := by
  obtain ⟨⟨c,i,j⟩,h⟩ := obstruction p
  obtain ⟨f,a,b⟩ := v _ c i j
  exact h ⟨_,a,b⟩

#print axioms not_both_one
#print axioms not_low
#print axioms eight_minimum
#print axioms not_equal
end Bounds562.Step.Barrier
