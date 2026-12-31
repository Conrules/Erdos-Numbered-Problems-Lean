import ErdosGraph3.EvenCircuitBase

/-!
# Removing a repeated line

When there are no short reduced circuits, every polygon
on distinct points must lie on a single line. Rotate to put
two equal lines at the ends, then delete the intervening point.
-/

noncomputable section
namespace Bounds572
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n s t q : ℕ}

lemma fold [NeZero k] {p : Fin (k+1) → P} {l : Fin (k+1) → L}
    (h : Polygon R p l) (e : l (Fin.last k) = l 0) :
    Polygon R (fun i : Fin k => p i.succ) (fun i => l i.succ) := by
  intro i
  refine ⟨(h i.succ).1,?_⟩
  change R (p (i+1).succ) (l i.succ)
  by_cases a : i.val+1 < k
  · have w : (i+1).succ = i.succ+1 := by
      apply Fin.ext
      rw [Fin.val_succ,inc_lt a,inc_lt (show i.succ.val+1 < k+1 by rw [Fin.val_succ]; omega),
        Fin.val_succ]
    rw [w]
    exact (h i.succ).2
  have b : i.succ = Fin.last k := Fin.ext (by rw [Fin.val_succ,Fin.val_last]; omega)
  have z : (i+1).succ = 0+1 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
    have w : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
    rw [w,inc_last,zero_add]
    rfl
  rw [z,b,e]
  exact (h 0).2

lemma trim [NeZero k] {p : Fin (k+1) → P} {l : Fin (k+1) → L}
    (u : Flat R k) (h : Polygon R p l) (j : Injective p)
    (e : l (Fin.last k) = l 0) (a b : Fin (k+1)) : l a = l b := by
  have w : ∀ i : Fin k, l i.succ = l 0 := by
    intro i
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
    exact (u (fold h e) (fun _ _ z => Fin.succ_injective _ (j z)) i (Fin.last m)).trans e
  have d : ∀ i, l i = l 0 := Fin.cases rfl w
  exact (d a).trans (d b).symm

theorem extend [NeZero k] (u : Flat R k) (y : Short R (k+1)) : Flat R (k+1) := by
  intro p l h j
  have v : 2 ≤ k+1 := Nat.succ_le_succ (Nat.pos_of_ne_zero (NeZero.ne k))
  have c : ¬ Cyclic l := y h fun i => j.ne (next_ne v i)
  unfold Cyclic at c
  push Not at c
  obtain ⟨i,e⟩ := c
  let f := fun a => i+1+a
  have z : Polygon R (p ∘ f) (l ∘ f) := by
    intro a
    simpa only [comp_apply,f,← add_assoc] using h (i+1+a)
  have b : (l ∘ f) (Fin.last k) = (l ∘ f) 0 := by
    simpa only [comp_apply,f,add_zero,add_assoc,add_comm 1 (Fin.last k),inc_last] using e
  intro a b'
  obtain ⟨r,rfl⟩ : ∃ r, f r = a := ⟨a-(i+1),add_sub_cancel _ _⟩
  obtain ⟨s,rfl⟩ : ∃ s, f s = b' := ⟨b'-(i+1),add_sub_cancel _ _⟩
  exact trim u z (j.comp (fun _ _ w => add_left_cancel w)) b r s

#print axioms fold
#print axioms trim
#print axioms extend
end Bounds572
