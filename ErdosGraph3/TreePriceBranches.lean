import ErdosGraph3.TreePriceSmall

/-!
# A scalar comparison for the four child terms

Each branch uses one term of each sign. The complementary
fractions for one coordinate sum to one. The other coordinate
can be split in an entirely different proportion.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

variable {x y t u v p q z w a b d s l ε : ℝ}

structure Control (z w x p : ℝ) : Prop where
  pos : 0 < x
  small : x ≤ 1/2 → p ≤ gain z w x
  large : 1/2 ≤ x → p ≤ x * exp ((z-2*w)*log x)

lemma Control.complement (g : Control z w y q) (h : Tilt z w)
    (a : 0 < x) (b : x ≤ 1/2) (e : x+y = 1) : q ≤ 1 - charge z w x := by
  have v := g.large (by linarith)
  rw [show y = 1-x by linarith] at v
  exact v.trans (h.deficit a b)

variable {r : ℝ}

lemma oriented (h : Tilt z w) (l : x+y = 1) (t : u+v = 1)
    (a : Control z w x p) (b : Control z w y q)
    (c : Control (-z) w u r) (d : Control (-z) w v s) (e : x ≤ 1/2) :
    p+r ≤ 1 ∨ q+s ≤ 1 := by
  rcases le_total u (1/2) with i|i
  · exact .inl ((add_le_add (a.small e) (c.small i)).trans (small h a.pos e c.pos i))
  have j : v ≤ 1/2 := by linarith
  rcases cross h a.pos e d.pos j with w|w
  · left
    have g := c.complement h.flip d.pos j (show v+u = 1 by linarith)
    linarith only [a.small e,w,g]
  right
  linarith only [d.small j,w,b.complement h a.pos e l]

theorem branches (h : Tilt z w) (l : x+y = 1) (t : u+v = 1)
    (a : Control z w x p) (b : Control z w y q)
    (c : Control (-z) w u r) (d : Control (-z) w v s) :
    p+r ≤ 1 ∨ q+s ≤ 1 := by
  rcases le_total x (1/2) with e|e
  · exact oriented h l t a b c d e
  exact Or.symm (oriented h (by linarith) (by linarith) b a d c (by linarith))

#print axioms oriented
#print axioms branches
end Bounds564.Profile
