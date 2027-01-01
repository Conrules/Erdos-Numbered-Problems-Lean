import ErdosGraph3.RamseyDoubleHalf

/-!
# Reading levels on one orientation of caterpillars

Only the trees obtained by repeatedly adjoining a single leaf
on the right are required to use a function of their levels.
The function can be completely arbitrary and need not be the
input colouring of a stepping-up construction.
-/

noncomputable section
namespace Bounds562.Step.Pattern
open Finset Bounds86 Bounds564.Cube Shape Barrier
open scoped Classical

variable {n k m r d : ℕ} {i j : Fin n} {x y w : Word n}
  {A B S T U V : Finset (Word n)} {D E J : Finset (Fin n)}
  {p q t u v : Shape} {b : Bool}
  {g : Finset (Word n) → Bool} {c : Finset (Fin n) → Bool}

def Reads (g : Finset (Word n) → Bool) (c : Finset (Fin n) → Bool) (r : ℕ) :=
  ∀ S, Form S (back r) → g S = c (levels S)

lemma sub_back (a : Form S (back k)) (h : T ⊆ S) (y : T.Nonempty) :
    ∃ m, Form T (back m) := by
  obtain ⟨p,v⟩ := formed y
  have t := subset_minor a h y
  rw [v.model_eq] at t
  obtain ⟨m,_,rfl⟩ := back_minor t
  exact ⟨m,v⟩

lemma number (a : Form S (back k)) : #(levels S) = k := by
  have w := a.count (back_comb _)
  rw [a.size,(back_size _).1] at w
  omega

lemma Reads.present (e : Reads g c r) (a : Form S (back k))
    (m : #S = r+1) (h : levels S ⊆ D) (x : MonoOn r c D b) : g S = b := by
  rw [a.size,(back_size _).1] at m
  obtain rfl : k = r := by omega
  exact (e S a).trans (x _ h (number a))

lemma Reads.inherit (e : Reads g c r) (v : Avoid g (r+1) (k+1) b) :
    Avoid c r k b := by
  intro D m x
  obtain ⟨S,a,l⟩ := realize (back k) (D := D) (by rw [(back_size _).2,m])
  apply v S (a.size.trans (back_size _).1)
  intro T y z
  obtain ⟨p,t⟩ := sub_back a y (card_pos.mp (by omega))
  exact e.present t z ((levels_sub y).trans l) x

#print axioms number
#print axioms Reads.present
#print axioms Reads.inherit
end Bounds562.Step.Pattern
