import ErdosGraph3.RamseyObstructionPositive

/-!
# The exact (+1,+2) range for ordered shape rules

For 3 ≤ r ≤ k and k ≥ 4 a rule exists precisely for r ≥ 5 and
k ≥ max(8,r+1). Moreover a single rule suffices for all such k
at each r. The necessity is for rules copying the input on
caterpillars and using just the ordered tree on other edges.
In particular this is a restricted negative result for
Question 1 in Section 9 of Lysenstøen, arXiv:2612.00040.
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

theorem uniform (a : 5 ≤ r) : ∃ f, ∀ k ≥ max 8 (r+1), Fixed f r k 1 2 := by
  obtain ⟨f,h⟩ := base a
  refine ⟨f,fun k y => ?_⟩
  have i : 4 ≤ floorSize r := by unfold floorSize; omega
  exact (h.grow (by omega) i y).fixed (by omega) (by omega)

theorem tiny : ViaShapes 3 3 1 2 := by
  intro n c a b
  have w := one_side (show Off (Fin n) 3 3 3 from ⟨c,a,b⟩)
  rw [Fintype.card_fin] at w
  let f : Shape → Bool := fun _ => false
  have e : Cert (by_shape f) 3 4 1 true := by
    intro t i g h
    have v : false = true := forced h (.refl t) i g
    contradiction
  refine ⟨f,e.step (free _) (by decide) (by decide) a,?_⟩
  intro S i _
  have j : #S ≤ 2^n := by simpa [Word] using card_le_univ S
  have : 2^n ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem classify (p : 3 ≤ r) (q : r ≤ k) (x : 4 ≤ k) :
    ViaShapes r k 1 2 ↔ 5 ≤ r ∧ max 8 (r+1) ≤ k := by
  constructor
  · intro a
    have y : 5 ≤ r := by
      by_contra! h
      exact not_low (by omega) (by omega) q (by omega) (by omega) a
    have b : r < k := by
      by_contra! v
      obtain rfl : k = r := by omega
      exact not_equal (by omega) a
    by_cases v : r ≤ 6
    · have := eight_minimum y v q a
      omega
    omega
  rintro ⟨y,b⟩
  obtain ⟨f,z⟩ := uniform y
  exact (z k b).via

#print axioms tiny
#print axioms uniform
#print axioms classify
end Bounds562.Step.Barrier
