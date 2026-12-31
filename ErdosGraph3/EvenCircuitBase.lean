import ErdosGraph3.WengerSize
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Short circuits in incidence structures

The points in a polygon are listed in cyclic order. Each line
joins two consecutive points. In a reduced circuit, consecutive
points and consecutive lines differ. In a flat polygon all lines
coincide.
-/

noncomputable section
namespace Bounds572
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n s t q : ℕ}

def Side (R : P → L → Prop) (x y : P) (l : L) := R x l ∧ R y l

def Polygon (R : P → L → Prop) {k : ℕ} [NeZero k] (p : Fin k → P) (l : Fin k → L) :=
  ∀ i : Fin k, Side R (p i) (p (i+1)) (l i)

def Cyclic {A : Type} {k : ℕ} [NeZero k] (x : Fin k → A) :=
  ∀ i : Fin k, x i ≠ x (i+1)

def Short (R : P → L → Prop) (k : ℕ) [NeZero k] :=
  ∀ ⦃p : Fin k → P⦄ ⦃l : Fin k → L⦄, Polygon R p l → Cyclic p → Cyclic l → False

def Flat (R : P → L → Prop) (k : ℕ) [NeZero k] :=
  ∀ ⦃p : Fin k → P⦄ ⦃l : Fin k → L⦄, Polygon R p l → Injective p → ∀ i j, l i = l j

lemma twice (h : Short R 2) : Flat R 2 := by
  intro p l b u
  have e : l 0 = l 1 := by
    by_contra w
    apply h b (fun i => u.ne (by fin_cases i <;> decide))
    intro i
    fin_cases i
    · exact w
    · exact Ne.symm w
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact e | exact e.symm | rfl

lemma inc_lt [NeZero k] {i : Fin k} (h : i.val+1 < k) :
    (i+1).val = i.val + 1 := by
  have : 1 < k := by omega
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt this,Nat.mod_eq_of_lt h]

lemma inc_last (k : ℕ) : Fin.last k + 1 = 0 := by
  cases k
  · decide
  apply Fin.ext
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < _ + 2),Fin.val_last]
  simp

lemma next_ne [NeZero k] (h : 2 ≤ k) (i : Fin k) : i ≠ i+1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
  by_cases a : i.val+1 < m+2
  · exact fun e => by have := inc_lt a; rw [← e] at this; omega
  have e : i = Fin.last (m+1) := Fin.ext (by rw [Fin.val_last]; omega)
  rw [e,inc_last]
  exact fun w => by have := congrArg Fin.val w; rw [Fin.val_last,Fin.val_zero] at this; omega

#print axioms twice
#print axioms inc_lt
#print axioms inc_last
#print axioms next_ne
end Bounds572
