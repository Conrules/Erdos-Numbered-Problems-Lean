import ErdosGraph3.RamseyFloorTrunk

/-!
# Splits near the end of the edge-size range

With three leaves available on one side and m-2 available on
the other, the two witnesses are obtained by choosing two and
three leaves on the short side. Both orientations work.
-/

noncomputable section
namespace Bounds562.Step.Low
open Finset Bounds86 Bounds564.Cube Shape
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

lemma keep_status (a : 4 ≤ m) (b : m ≤ mass q) :
    ∃ v, Minor v q ∧ mass v = m ∧ (gap v = 0 ↔ gap q = 0) := by
  by_cases i : gap q = 0
  · obtain ⟨v,g,w⟩ := trim (by omega : 0 < m) b
    have := g.grow
    exact ⟨_,g,w,by omega⟩
  obtain ⟨v,g,w,l⟩ := trim_gap (show 2*1+2 ≤ m by omega) b (by omega)
  exact ⟨_,g,w,by omega⟩

lemma pair (a : 6 ≤ m) (b : 2 ≤ mass p) (l : m-2 ≤ mass q) :
    Hit (decide (0 < gap q)) m (join p q) ∧ Hit (decide (0 < gap q)) m (join q p) := by
  obtain ⟨x,i,u⟩ := trim (by decide : 0 < 2) b
  obtain ⟨y,j,v,w⟩ := keep_status (by omega : 4 ≤ m-2) l
  have z : 0 < gap y ↔ 0 < gap q := by omega
  have g : mass y ≠ 2 := by omega
  constructor
  · exact Hit.base i j u.ge (by omega) (by omega) (by simp [initial,u,z])
  exact Hit.base j i (by omega) u.ge (by omega) (by simp [initial,g,u,z])

lemma triple (a : 7 ≤ m) (b : 3 ≤ mass p) (l : m-3 ≤ mass q) :
    Hit (decide (gap q = 0)) m (join p q) ∧ Hit (decide (gap q = 0)) m (join q p) := by
  obtain ⟨x,i,u⟩ := trim (by decide : 0 < 3) b
  obtain ⟨y,j,v,w⟩ := keep_status (by omega : 4 ≤ m-3) l
  have g : mass y ≠ 2 := by omega
  have h : mass y ≠ 3 := by omega
  constructor
  · exact Hit.base i j (by omega) (by omega) (by omega) (by simp [initial,u,g,w])
  exact Hit.base j i (by omega) (by omega) (by omega) (by simp [initial,g,h,u,w])

lemma boundary (a : 7 ≤ m) (b : 3 ≤ mass p) (l : m-2 ≤ mass q) (z : Bool) :
    Hit z m (join p q) ∧ Hit z m (join q p) := by
  have v := pair (by omega : 6 ≤ m) (by omega : 2 ≤ mass p) l
  have w := triple a b (by omega : m-3 ≤ mass q)
  rcases Nat.eq_zero_or_pos (gap q) with i|i
  · simp only [i,lt_self_iff_false,decide_false,decide_true] at v w
    cases z
    · exact v
    exact w
  rw [decide_eq_true i] at v
  rw [decide_eq_false i.ne'] at w
  cases z
  · exact w
  exact v

#print axioms pair
#print axioms triple
#print axioms boundary
end Bounds562.Step.Low
