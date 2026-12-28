import ErdosGraph3.CubeDensePalette

/-!
# Lifting the four labels to a cube of arbitrary dimension

Use m active directions, assigned cyclically to the four lines.
All remaining directions receive an extra difference. A word
is colored by the label of the sum of its increments. Delete
exactly those edges with equal colors at the two endpoints.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Dense

variable {n m a : ℕ} {f : Rules (Fin n)} {H : Graph n}

variable {i j : Fin n} {x : Finset (Fin n)}

def lane (i : Fin n) : Fin 4 := ⟨i.val % 4,by omega⟩

def inc (m : ℕ) (i : Fin n) : State :=
  if i.val < m then step (lane i) else if i.val = 1 then east else north

def walk (m : ℕ) (x : Finset (Fin n)) := ∑ i ∈ x, inc m i

def shade (m : ℕ) (x : Finset (Fin n)) := label (walk m x)

def liftRule (n m : ℕ) : Rules (Fin n) :=
  fun i x => if i.val < m ∧ shade m x = lane i then 0 else 1

theorem walk_flip (m : ℕ) (i : Fin n) (x : Finset (Fin n)) :
    walk m (toggle i x) = walk m x + inc m i := by
  by_cases h : i ∈ x
  · rw [toggle,if_pos h]
    have w : walk m (x.erase i) + inc m i = walk m x := sum_erase_add _ (inc m) h
    rw [← w,add_assoc,double,add_zero]
  rw [toggle,if_neg h,walk,sum_insert h,add_comm]
  rfl

theorem lost (m : ℕ) (i : Fin n) (x : Finset (Fin n)) :
    liftRule n m i x ≠ 1 ↔ i.val < m ∧ shade m x = lane i := by
  unfold liftRule
  split <;> simp_all

theorem no_change (m : ℕ) (i : Fin n) (x : Finset (Fin n)) :
    shade m (toggle i x) = shade m x ↔ liftRule n m i x ≠ 1 := by
  rw [lost,shade,walk_flip,inc]
  by_cases h : i.val < m
  · rw [if_pos h,and_iff_right h]
    exact fixed_label _ _
  rw [if_neg h,iff_false_intro h,false_and]
  obtain ⟨v,w⟩ := change_label (walk m x)
  by_cases a : i.val = 1 <;> simp [a,v,w,shade]

theorem consistent (n m : ℕ) : MissingRule (liftRule n m) := by
  intro i j x e
  obtain ⟨u,t⟩ := (lost _ _ _).mp e
  rw [lost,← no_change,and_iff_right u,t]

theorem lift_blind (n m : ℕ) : Blind univ (liftRule n m) := by
  intro i _ x
  by_cases h : i ∈ x
  · rw [insert_eq_of_mem h]
  have r : liftRule n m i (toggle i x) ≠ 1 ↔ liftRule n m i x ≠ 1 := by
    rw [← no_change,toggle_twice,eq_comm,no_change]
  rw [toggle,if_neg h] at r
  by_cases a : liftRule n m i x = 1
  · rw [a]
    exact not_not.mp fun v => (r.mp v) a
  have e := (lost _ _ _).mp (r.mpr a)
  rw [liftRule,liftRule,if_pos e,if_pos ((lost _ _ _).mp a)]

def graph (n m : ℕ) := realize (lift_blind n m)

theorem graph_sub (n m : ℕ) : graph n m ≤ cube n := realize_sub _

theorem graph_rule (n m : ℕ) : edgeRule (graph n m) = liftRule n m := realize_rule _

end Dense

#print axioms Dense.no_change
#print axioms Dense.consistent
#print axioms Dense.lift_blind
#print axioms Dense.graph_sub
#print axioms Dense.graph_rule
end Bounds86
