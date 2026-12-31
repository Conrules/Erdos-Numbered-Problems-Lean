import ErdosGraph3.EvenTwistFactor

/-!
# No reduced circuit of length at most ten

The area condition would force one specific direction to be
the point at infinity. Apply the same argument one step later,
contradicting the inequality of consecutive directions.
-/

noncomputable section
namespace Bounds572.Twist
open Function
open scoped Classical

variable {F : Type} [Field F] {a b c d e i j k : Option F} {r s t u v : F}

variable {x y z w p : Point F}

lemma fourth (A : Move x y a r) (B : Move y z b s) (C : Move z w c t)
    (D : Move w x d u) (ab : a ≠ b) (bc : b ≠ c) : c = none := by
  apply infinity
  simpa [term,mul_eq_zero,B.ne,C.ne,ab.symm,bc] using four_terms A B C D

lemma fifth (A : Move x y a r) (B : Move y z b s) (C : Move z w c t)
    (D : Move w p d u) (E : Move p x e v) (ab : a ≠ b) (bc : b ≠ c)
    (cd : c ≠ d) (de : d ≠ e) (ea : e ≠ a) : a = none := by
  have bd := distinct A B C D E ab de ea
  obtain ⟨l,m⟩ := common A B C D E
  apply infinity
  simpa [mul_eq_zero,B.ne,C.ne,D.ne,ab.symm,bc,bd,cd,de] using
    vanish l m (five_terms A B C D E)

theorem four : Reduced (label (F := F)) 4 := by
  intro p a i h
  obtain ⟨r,A⟩ := move (h 0)
  obtain ⟨s,B⟩ := move (h 1)
  obtain ⟨t,C⟩ := move (h 2)
  obtain ⟨u,D⟩ := move (h 3)
  have k := fourth A B C D (i 0) (i 1)
  have l := fourth B C D A (i 1) (i 2)
  exact i 2 (k.trans l.symm)

theorem five : Reduced (label (F := F)) 5 := by
  intro p a i h
  obtain ⟨r,A⟩ := move (h 0)
  obtain ⟨s,B⟩ := move (h 1)
  obtain ⟨t,C⟩ := move (h 2)
  obtain ⟨u,D⟩ := move (h 3)
  obtain ⟨v,E⟩ := move (h 4)
  have k := fifth A B C D E (i 0) (i 1) (i 2) (i 3) (i 4)
  have l := fifth B C D E A (i 1) (i 2) (i 3) (i 4) (i 0)
  exact i 0 (k.trans l.symm)

theorem reduced (m : ℕ) [NeZero m] (u : 2 ≤ m) (v : m ≤ 5) :
    Reduced (label (F := F)) m := by
  rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with rfl|rfl|rfl|rfl
  · exact separate.two
  · exact separate.three
  · exact four
  exact five

#print axioms fourth
#print axioms fifth
#print axioms four
#print axioms five
#print axioms reduced
end Bounds572.Twist
