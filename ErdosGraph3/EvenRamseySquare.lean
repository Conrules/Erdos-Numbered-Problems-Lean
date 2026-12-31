import ErdosGraph3.EvenRamseyNumber
import ErdosGraph3.EvenScaleGoal

/-!
# A square-free colouring on q²+1 vertices

Use the classical affine product colouring and attach a
new vertex by the first coordinate. The argument works also
in characteristic two. See Lazebnik and Woldar (2000) and
Ling (2003) for the prime-power lower bounds.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

namespace Square

variable {F : Type} [Field F] {a b x y : F × F} {t : F}

def pair (a x : F × F) := a.1*x.1 - a.2 - x.2

def hue : Option (F × F) → Option (F × F) → F
  | some a, some x => pair a x
  | some x, none | none, some x => x.1
  | none, none => 0

lemma symmetric (a x : Option (F × F)) : hue a x = hue x a := by
  cases a <;> cases x <;> simp [hue,pair]
  ring

lemma same (h : pair a x = t) (g : pair a y = t) (e : x.1 = y.1) : x = y := by
  refine Prod.ext e ?_
  unfold pair at h g
  rw [e] at h
  exact sub_right_inj.mp (h.trans g.symm)

lemma rows (h : pair a x = t) (g : pair b x = t) (e : a.1 = b.1) : a = b := by
  refine Prod.ext e ?_
  unfold pair at h g
  rw [e] at h
  exact sub_right_inj.mp (sub_left_inj.mp (h.trans g.symm))

lemma rectangle (h : pair a x = t) (g : pair b x = t)
    (p : pair a y = t) (q : pair b y = t) (w : a ≠ b) : x = y := by
  have u : (a.1-b.1)*(x.1-y.1) = 0 := by
    unfold pair at h g p q
    linear_combination h - g - p + q
  exact same h p (sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_left
    (sub_ne_zero.mpr (fun e => w (rows h g e)))))

lemma obstruction {A B X Y : Option (F × F)}
    (h : hue A X = t) (g : hue B X = t) (p : hue A Y = t) (q : hue B Y = t)
    (w : A ≠ B) (v : X ≠ Y) (e : A ≠ X) (f : A ≠ Y) (j : B ≠ X) (k : B ≠ Y) : False := by
  cases A <;> cases B <;> cases X <;> cases Y <;>
    simp only [hue,ne_eq,Option.some.injEq,not_true_eq_false] at * <;> try contradiction
  · exact v (same g q (h.trans p.symm))
  · exact v (same h p (g.trans q.symm))
  · exact w (rows p q (h.trans g.symm))
  · exact w (rows h g (p.trans q.symm))
  exact v (rectangle h g p q w)

theorem avoids : Good 2 (hue (F := F)) := by
  refine ⟨symmetric,?_⟩
  intro p u c h
  have g := (symmetric (p 2) (p 1)).trans (h 1)
  have y := (symmetric (p 0) (p 3)).trans (h 3)
  exact obstruction (h 0) g y (h 2) (u.ne (by decide)) (u.ne (by decide))
    (u.ne (by decide)) (u.ne (by decide)) (u.ne (by decide)) (u.ne (by decide))

end Square
#print axioms Square.rectangle
#print axioms Square.obstruction
#print axioms Square.avoids
end Bounds555
