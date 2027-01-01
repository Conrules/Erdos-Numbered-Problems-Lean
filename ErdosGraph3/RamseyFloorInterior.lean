import ErdosGraph3.RamseyFloorEdge

/-!
# Two consecutive splits in the interior

At least five leaves are available on each side. There are two
consecutive choices for the left size with both chosen sizes at
least four. This handles either colour with one spare leaf.
-/

noncomputable section
namespace Bounds562.Step.Low
open Finset Bounds86 Bounds564.Cube Shape
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

lemma interior (a : 9 ≤ m) (b : 5 ≤ mass p) (c : 5 ≤ mass q)
    (l : m+1 ≤ mass p + mass q) (z : Bool) : Hit z m (join p q) := by
  let i := max 4 (m-mass q)
  have w : ∃ j, i ≤ j ∧ j ≤ i+1 ∧ decide (j%2 = 0) = z := by
    cases z
    · by_cases x : i%2 = 0
      · exact ⟨i+1,by omega,le_rfl,decide_eq_false (by omega)⟩
      exact ⟨i,le_rfl,by omega,decide_eq_false x⟩
    by_cases x : i%2 = 0
    · exact ⟨i,le_rfl,by omega,decide_eq_true x⟩
    exact ⟨i+1,by omega,le_rfl,decide_eq_true (by omega)⟩
  obtain ⟨j,h,y,o⟩ := w
  unfold i at h y
  obtain ⟨u,f,r⟩ := trim (by omega : 0 < j) (by omega : j ≤ mass p)
  obtain ⟨v,g,s⟩ := trim (by omega : 0 < m-j) (by omega : m-j ≤ mass q)
  apply Hit.base f g (by omega) (by omega) (by omega)
  rw [initial,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),r]
  exact o

lemma room (a : 9 ≤ m) (b : 3 ≤ mass p) (c : 3 ≤ mass q)
    (l : m+2 ≤ mass p + mass q) (z : Bool) : Hit z m (join p q) := by
  by_cases i : mass p ≤ 4
  · exact (boundary (by omega : 7 ≤ m) b (by omega : m-2 ≤ mass q) z).1
  by_cases j : mass q ≤ 4
  · exact (boundary (by omega : 7 ≤ m) c (by omega : m-2 ≤ mass p) z).2
  exact interior a (by omega) (by omega) (by omega) _

lemma red_core (h : Broad t) (a : 9 ≤ m) (l : m+2 ≤ mass t) (g : 2 ≤ gap t) :
    Hit true m t := by
  obtain ⟨p,q,i,j,rfl⟩ := h
  rw [mass] at l
  rw [gap_join] at g
  by_cases x : mass p = 2
  · have v := (pair (by omega : 6 ≤ m) i (by omega : m-2 ≤ mass q)).1
    rwa [decide_eq_true (show 0 < gap q by omega)] at v
  by_cases y : mass q = 2
  · have v := (pair (by omega : 6 ≤ m) j (by omega : m-2 ≤ mass p)).2
    rwa [decide_eq_true (show 0 < gap p by omega)] at v
  exact room a (by omega) (by omega) l _

#print axioms interior
#print axioms room
#print axioms red_core
end Bounds562.Step.Low
