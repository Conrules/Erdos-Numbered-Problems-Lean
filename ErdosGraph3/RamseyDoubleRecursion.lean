import ErdosGraph3.RamseyDoubleMix

/-!
# A parity-sensitive lower recursion for the Ramsey table

Only one vertex can be gained by passing from a homogeneous
set within a part to one meeting both parts. Subtract that
vertex from the appropriate target in each input colouring.
For odd uniformity this uses opposite target colours.
-/

noncomputable section
namespace Bounds562.Step.Two
open Finset Bounds86 Bounds564.Cube Shape
open scoped Classical

variable {α β : Type} {k m n r i j s t : ℕ} {z : Bool}
  {c : Finset α → Bool} {d : Finset β → Bool} {S : Finset (α ⊕ β)}

def pay (k : ℕ) (b z : Bool) := if b = z then k-1 else k

theorem avoid (p : 3 ≤ r) (x : r < k)
    (a : Avoid c r (pay k true z) z) (b : Avoid d r (pay k (bit (r-1)) z) z) :
    Avoid (mix c d) r k z := by
  intro S j h
  have e := card_toLeft_add_card_toRight (u := S)
  rcases narrow p (by omega) h with u|u
  · have v : pay k (bit (r-1)) z ≤ #S.toRight := by
      unfold pay
      by_cases f : #S.toLeft = 0
      · split <;> omega
      have w := cross h (i := r-1) (by omega) (by omega) (by omega) (by omega)
      rw [if_pos w]
      omega
    exact b.up v _ rfl (inside_right (by omega) h)
  have v : pay k true z ≤ #S.toLeft := by
    unfold pay
    by_cases f : #S.toRight = 0
    · split <;> omega
    have w : true = z := cross h (i := 1) (by omega) (by omega) (by omega) (by omega)
    rw [if_pos w]
    omega
  exact a.up v _ rfl (inside_left h)

theorem combine (p : 3 ≤ r) (x : r < k) (y : r < m)
    (a : Off α r (k-1) m)
    (b : Off β r (pay k (bit (r-1)) true) (pay m (bit (r-1)) false)) :
    Off (α ⊕ β) r k m := by
  obtain ⟨c,l,g⟩ := a
  obtain ⟨d,u,v⟩ := b
  exact ⟨_,avoid p x l u,avoid p y g v⟩

theorem recursion (p : 3 ≤ r) (x : r < k) (y : r < m) :
    Ramsey r (k-1) m +
      Ramsey r (pay k (bit (r-1)) true) (pay m (bit (r-1)) false) ≤
        Ramsey r k m + 1 := by
  have g := predecessor (by omega : 0 < k-1) (by omega : 0 < m) r
  have w := predecessor (by unfold pay; split <;> omega :
    0 < pay k (bit (r-1)) true) (by unfold pay; split <;> omega :
      0 < pay m (bit (r-1)) false) r
  have v := combine p x y g w
  have h := threshold.mp (v.finite (W₀ := Fin (Ramsey r (k-1) m - 1 +
    (Ramsey r (pay k (bit (r-1)) true) (pay m (bit (r-1)) false) - 1))) (by simp))
  omega

#print axioms avoid
#print axioms combine
#print axioms recursion
end Bounds562.Step.Two
