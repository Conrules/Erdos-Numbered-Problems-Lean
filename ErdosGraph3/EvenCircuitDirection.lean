import ErdosGraph3.EvenCircuitPacking

/-!
# Incidence graphs from parallel classes

For each direction label the parallel lines by a group A.
Subtracting a line label from the label through a point
gives the colour. Every monochromatic polygon projects
to steps along the given directions.
-/

noncomputable section
namespace Bounds572
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n s t q : ℕ}

variable {D : Type} {f : P → D → A}

structure Step (f : P → D → A) (x y : P) (a : D) : Prop where
  ne : x ≠ y
  stay : f x a = f y a

def Reduced (f : P → D → A) (k : ℕ) [NeZero k] :=
  ∀ ⦃p : Fin k → P⦄ ⦃a : Fin k → D⦄, Cyclic a →
    (∀ i, Step f (p i) (p (i+1)) (a i)) → False

variable [AddGroup A]

def tint (f : P → D → A) (x : P) (l : D × A) := f x l.1 - l.2

lemma Reduced.short [NeZero k] (h : Reduced f k) (c : A) :
    Short (fun x l => tint f x l = c) k := by
  intro p l q u w
  refine h (p := p) (a := fun i => (l i).1) ?_ ?_
  · intro i e
    apply w i
    refine Prod.ext e ?_
    have z := (q i).2.trans (q (i+1)).1.symm
    change f _ (l i).1 - (l i).2 = f _ (l (i+1)).1 - (l (i+1)).2 at z
    change (l i).1 = (l (i+1)).1 at e
    rw [e] at z
    exact sub_right_inj.mp z
  intro i
  exact ⟨u i,sub_left_inj.mp ((q i).1.trans (q i).2.symm)⟩

lemma flat_range (j : ℕ)
    (h : ∀ m : ℕ, [NeZero m] → 2 ≤ m → m ≤ j+2 → Short R m) :
    Flat R (j+2) := by
  induction j with
  | zero => exact twice (h 2 le_rfl le_rfl)
  | succ j ih =>
    exact extend (ih (fun m _ l b => h m l (by omega))) (h _ (by omega) le_rfl)

theorem packing [NeZero k] (w : 2 ≤ k)
    (h : ∀ m : ℕ, [NeZero m] → 2 ≤ m → m ≤ k → Reduced f m) :
    Packing k P (D × A) A := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' w
  exact ⟨tint f,fun c => flat_range j (fun m _ u b => (h m u b).short c)⟩

#print axioms Reduced.short
#print axioms flat_range
#print axioms packing
end Bounds572
