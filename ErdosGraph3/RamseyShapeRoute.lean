import ErdosGraph3.RamseyShapeLift

/-!
# Stepping up with a partial rule on ordered shapes

A rule may prescribe an edge colour or leave it to the input
colouring of the splitting coordinates. In a monochromatic
configuration, every prescribed minor of the relevant size
has the same colour, and a sufficiently large caterpillar of
unprescribed minors is impossible.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r : ℕ} {i j : Fin n} {x y z : Word n}
  {S T L R A B U W : Finset (Word n)} {D E : Finset (Fin n)}
  {p q t u v w : Shape}

variable {C V : Type} {c : Finset (Fin n) → C} {z₀ : C} {F : Shape → Option C}

def Avoid (d : Finset V → C) (r k : ℕ) (a : C) : Prop :=
  ∀ S, #S = k → ¬MonoOn r d S a

lemma Avoid.up {d : Finset V → C} (h : Avoid d r k z₀) (q : k ≤ m) :
    Avoid d r m z₀ := by
  intro T i a
  obtain ⟨U,u,l⟩ := exists_subset_card_eq (q.trans_eq i.symm)
  exact h U l fun E j => a E (j.trans u)

def route (F : Shape → Option C) (c : Finset (Fin n) → C) (S : Finset (Word n)) :=
  (F (model S)).getD (c (levels S))

def Compatible (F : Shape → Option C) (r : ℕ) (a : C) (t : Shape) : Prop :=
  ∀ u, Minor u t → mass u = r+1 → ∀ b, F u = some b → b = a

theorem compatible (f : Form S t) (g : MonoOn (r+1) (route F c) S z₀) :
    Compatible F r z₀ t := by
  intro u i j b w
  obtain ⟨T,l,h⟩ := i.realize f
  have a := g T l (h.size.trans j)
  rw [route,h.model_eq,w] at a
  exact a

theorem pull (f : Form S t) (g : MonoOn (r+1) (route F c) S z₀)
    (a : Comb t) (q : ∀ u, Minor u t → mass u = r+1 → F u = none) :
    MonoOn r c (levels S) z₀ := by
  intro D i j
  obtain ⟨T,l,v,h,w,o⟩ := f.lift_levels a i
  have u := w.count (h.comb_of a)
  rw [o,j] at u
  have p := g T l u.symm
  rw [route,w.model_eq,q v h (w.size.symm.trans u.symm),o] at p
  exact p

theorem short (a : Avoid c r k z₀) (f : Form S t)
    (g : MonoOn (r+1) (route F c) S z₀) (i : Minor u t) (v : Comb u)
    (q : ∀ w, Minor w u → mass w = r+1 → F w = none) : mass u ≤ k := by
  obtain ⟨T,l,h⟩ := i.realize f
  have m := pull h (z₀ := z₀) (F := F) (c := c) (fun E j => g E (j.trans l)) v q
  have e := h.count v
  rw [h.size] at e
  by_contra! w
  exact a.up (show k ≤ #(levels T) by omega) _ rfl m

#print axioms compatible
#print axioms pull
#print axioms short
end Bounds562.Step
