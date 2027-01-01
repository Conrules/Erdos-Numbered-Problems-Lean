import ErdosGraph3.RamseyLevelConsistent
import Mathlib.Order.Interval.Finset.Fin

/-!
# Packing copies of each colour at a fixed minimum

There is a copy in every subcube obtained by varying a digit j
and all higher ones, whenever there are enough higher digits.
The low coordinates index pairwise disjoint copies.
-/

noncomputable section
namespace Bounds562.Step.Pattern
open Finset Bounds86 Bounds564.Cube Shape Barrier
open scoped Classical

variable {n k m r d : ℕ} {i j : Fin n} {x y w : Word n}
  {A B S T U V : Finset (Word n)} {D E J : Finset (Fin n)}
  {p q t u v : Shape} {b : Bool}
  {g : Finset (Word n) → Bool} {c : Finset (Fin n) → Bool}

variable {xs ys : List (Fin n)}

def fill (j : Fin n) (y : Word j.val) : Word n :=
  fun i => if h : i.val < j.val then y ⟨i.val,h⟩ else false

lemma separates (j : Fin n) {s t : Word j.val}
    (l : Frozen A (fill j s) (insert j (Ioi j)))
    (u : Frozen B (fill j t) (insert j (Ioi j))) (e : s ≠ t) :
    Disjoint A B := by
  apply disjoint_left.mpr
  intro x a b
  apply e
  funext i
  let o : Fin n := ⟨i.val,i.isLt.trans j.isLt⟩
  have v : o < j := i.isLt
  have w : o ∉ insert j (Ioi j) := by simpa using v
  have g := (l _ a _ w).symm.trans (u _ b _ w)
  rw [fill,fill,dif_pos i.isLt,dif_pos i.isLt] at g
  exact g

theorem pack (p : 3 ≤ r) (q : r < k) (h : Consistent g r)
    (a : ∀ b, Avoid g (r+1) (k+1) b) (j : Fin n)
    (m : Ramsey r (k-1) k + j.val < n) (b : Bool) :
    ∃ F : Word j.val → Finset (Word n),
      (∀ w, #(F w) = r+1 ∧ LastLeast j (F w) ∧ g (F w) = b) ∧
      ∀ s t, s ≠ t → Disjoint (F s) (F t) := by
  have t := fun y => unavoidable p q h a
    (show AboveIndex j (Ioi j) from fun _ v => mem_Ioi.mp v)
    (by rw [Fin.card_Ioi]; omega) (fill j y) b
  choose F f w l x using t
  exact ⟨F,fun y => ⟨f y,w y,l y⟩,fun s t => separates j (x s) (x t)⟩

theorem extremal (p : 3 ≤ r) (q : r < k) (h : Consistent g r)
    (a : ∀ b, Avoid g (r+1) (k+1) b) (n' : n+1 = R r k)
    (j : Fin n) (m : 2*j.val+2 < n) (b : Bool) :
    ∃ F : Word j.val → Finset (Word n),
      (∀ w, #(F w) = r+1 ∧ LastLeast j (F w) ∧ g (F w) = b) ∧
      ∀ s t, s ≠ t → Disjoint (F s) (F t) :=
  pack p q h a j (by have := Two.double p q; omega) b

#print axioms pack
#print axioms extremal
end Bounds562.Step.Pattern
