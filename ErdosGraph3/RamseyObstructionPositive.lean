import ErdosGraph3.RamseyObstructionNegative

/-!
# Shape certificates at the candidate floor

Combine the earlier positive results with the trimming lemma.
At five and six one of the two certificates even starts at a
smaller blue target.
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

open Orbit

def floorSize (r : ℕ) := max 8 (r+1)

lemma orbit_pair (a : Stable z f) (x : test z f r (r+2) 1 true)
    (y : test z f r (r+3) 2 false) : ∃ f, Pair f r (r+1) 1 2 :=
  ⟨f,certify a (by omega) x,certify a (by omega) y⟩

lemma higher (h : 7 ≤ r) : ∃ f, Pair f r (r+1) 1 2 := by
  by_cases g : Optimal.Eligible (r+1)
  · exact ⟨_,Optimal.tested.certify g (by decide) (by decide) (by decide),
      Optimal.tested.certify g (by decide) (by decide) (by decide)⟩
  unfold Optimal.Eligible at g
  rcases show r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 12 by omega with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,certificate (by decide) red7,certificate (by decide) blue7⟩
  · exact orbit_pair stable8 red8 blue8
  · exact orbit_pair (table_stable _ _ _ _) red9 blue9
  · exact orbit_pair (table_stable _ _ _ _) red10 blue10
  exact orbit_pair (table_stable _ _ _ _) red12 blue12

theorem base (h : 5 ≤ r) : ∃ f, Pair f r (floorSize r) 1 2 := by
  by_cases a : 7 ≤ r
  · rw [floorSize,max_eq_right (by omega)]
    exact higher a
  rcases show r = 5 ∨ r = 6 by omega with rfl|rfl
  · exact ⟨_,certificate (by decide) test5a,
      enlarge (certificate (by decide) test5b) (by decide) (by decide)⟩
  exact ⟨_,certificate (by decide) test6a,
    enlarge (certificate (by decide) test6b) (by decide) (by decide)⟩

#print axioms higher
#print axioms base
end Bounds562.Step.Barrier
