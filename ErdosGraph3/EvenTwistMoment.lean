import ErdosGraph3.EvenTwistMotion

/-!
# Cubic moments on a closed walk

Three roots can remove three directions. We first rule out
equality of the second and fourth directions. Then we show
that the middle increments have a common scaled value.
-/

noncomputable section
namespace Bounds572.Twist
open Function
open scoped Classical

variable {F : Type} [Field F] {a b c d e i j k : Option F} {r s t u v : F}

variable {x y z w p : Point F}

theorem separate : Separate F (label (F := F)) := by
  intro a b
  refine ⟨bracket a a b,?_⟩
  intro x y d h
  obtain ⟨t,i⟩ := move h
  rw [eq_comm,← sub_eq_zero,i.diff]
  simp [mul_eq_zero,i.ne]

lemma moment (A : Move x y a r) (B : Move y z b s) (C : Move z w c t)
    (D : Move w p d u) (E : Move p x e v) (i j k : Option F) :
    r * det a i * det a j * det a k + s * det b i * det b j * det b k +
      t * det c i * det c j * det c k + u * det d i * det d j * det d k +
      v * det e i * det e j * det e k = 0 := by
  rw [← A.diff,← B.diff,← C.diff,← D.diff,← E.diff]
  ring

lemma distinct (A : Move x y a r) (B : Move y z b s) (C : Move z w c t)
    (D : Move w p d u) (E : Move p x e v) (ab : a ≠ b) (de : d ≠ e) (ea : e ≠ a) :
    b ≠ d := by
  rintro rfl
  have ac : a = c := by
    have o := moment A B C D E b c e
    simpa [mul_eq_zero,A.ne,ab,ea.symm] using o
  subst c
  have o := moment A B C D E a b b
  simp [mul_eq_zero,E.ne,de.symm,ea] at o

def coeff (a b c d e : Option F) := det b a * det b e * det b c * det b d

lemma common (A : Move x y a r) (B : Move y z b s) (C : Move z w c t)
    (D : Move w p d u) (E : Move p x e v) :
    s*coeff a b c d e = t*coeff a c b d e ∧ s*coeff a b c d e = u*coeff a d b c e := by
  have bc := moment A B C D E a e d
  have bd := moment A B C D E a e c
  simp only [same,mul_zero,zero_mul,zero_add,add_zero] at bc bd
  constructor
  · unfold coeff
    rw [swap c b]
    linear_combination det b c * bc
  unfold coeff
  rw [swap d b]
  linear_combination det b d * bd

#print axioms separate
#print axioms moment
#print axioms distinct
#print axioms common
end Bounds572.Twist
