import ErdosGraph3.CubeChromaBase

/-!
# Four blocks with one color reversal

Use the four-direction odd-square coloring on block parities.
This is the type of recursion used for the Brass–Harborth–
Nienborg counts (1995), also treated for quadratic rules in
https://hexagonmath.org/pdf/2612.01960v1. Here the inner
rule is arbitrary. We will track complete squares in both
colors through the recursion.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Chroma

open Bounds86.Shape Bounds86.Dense

variable {m n : ℕ} {f : Rules (Fin m)} {e : Fin n ≃ Fin 4 × Fin m}
  {i j : Fin m} {a c : Fin 4} {x : Finset (Fin n)} {b u v : ℝ}

def groupWord (e : Fin n ≃ Fin 4 × Fin m) (a : Fin 4) (x : Finset (Fin n)) :=
  univ.filter fun i => e.symm (a,i) ∈ x

def state (e : Fin n ≃ Fin 4 × Fin m) (x : Finset (Fin n)) :=
  ∑ i ∈ x, Dense.step (e i).1

def pick (f : Rules (Fin m)) (a c : Fin 4) := if a = c then other f else f

def four (e : Fin n ≃ Fin 4 × Fin m) (f : Rules (Fin m)) : Rules (Fin n) :=
  fun i x => pick f (e i).1 (label (state e x)) (e i).2 (groupWord e (e i).1 x)

@[simp] theorem group_mem : i ∈ groupWord e a x ↔ e.symm (a,i) ∈ x := by simp [groupWord]

theorem group_inside (e : Fin n ≃ Fin 4 × Fin m) (a : Fin 4) (i : Fin m) (x : Finset (Fin n)) :
    groupWord e a (toggle (e.symm (a,i)) x) = toggle i (groupWord e a x) := by
  ext j
  by_cases h : j = i
  · subst j; simp
  have t : e.symm (a,j) ≠ e.symm (a,i) := by simp [h]
  rw [group_mem,toggle_other t,toggle_other h,group_mem]

theorem group_outside (e : Fin n ≃ Fin 4 × Fin m) (h : a ≠ c) (i : Fin m) (x : Finset (Fin n)) :
    groupWord e a (toggle (e.symm (c,i)) x) = groupWord e a x := by
  ext j
  rw [group_mem,toggle_other (show e.symm (a,j) ≠ e.symm (c,i) by simp [h]),group_mem]

theorem state_move (e : Fin n ≃ Fin 4 × Fin m) (a : Fin 4) (i : Fin m) (x : Finset (Fin n)) :
    state e (toggle (e.symm (a,i)) x) = state e x + Dense.step a := by
  have w (j : Fin n) : state e (toggle j x) = state e x + Dense.step (e j).1 := by
    by_cases h : j ∈ x
    · rw [toggle,if_pos h]
      have z : state e (x.erase j) + Dense.step (e j).1 = state e x :=
        sum_erase_add _ (fun k => Dense.step (e k).1) h
      rw [← z,add_assoc,Dense.double,add_zero]
    rw [toggle,if_neg h,state,sum_insert h,add_comm]
    rfl
  rw [w,e.apply_symm_apply]

theorem pick_step : ∀ (s : State) (a : Fin 4),
    (a = label (s + Dense.step a)) ↔ a = label s := by decide

theorem cross_step : ∀ (s : State) (a c : Fin 4), a ≠ c →
    ¬ (a = label s ↔ a = label (s + Dense.step c)) ∨
    ¬ (c = label s ↔ c = label (s + Dense.step a)) := by decide +kernel

theorem pick_move (f : Rules (Fin m)) (s : State) (a : Fin 4) :
    pick f a (label (s+Dense.step a)) = pick f a (label s) := by
  simp only [pick,pick_step]

theorem pick_blind (h : Blind univ f) (a c : Fin 4) : Blind univ (pick f a c) := by
  unfold pick
  split
  · exact other_blind h
  exact h

theorem four_eval (e : Fin n ≃ Fin 4 × Fin m) (f : Rules (Fin m))
    (a : Fin 4) (i : Fin m) (x : Finset (Fin n)) :
    four e f (e.symm (a,i)) x = pick f a (label (state e x)) i (groupWord e a x) := by
  simp only [four,Equiv.apply_symm_apply]

theorem four_blind (h : Blind univ f) (e : Fin n ≃ Fin 4 × Fin m) : Blind univ (four e f) := by
  intro z _ x
  obtain ⟨⟨a,i⟩,rfl⟩ := e.symm.surjective z
  by_cases w : e.symm (a,i) ∈ x
  · rw [insert_eq_of_mem w]
  rw [← show toggle (e.symm (a,i)) x = insert (e.symm (a,i)) x from if_neg w,
    four_eval,four_eval,state_move,group_inside,pick_move,(pick_blind h _ _).toggle (mem_univ i)]

end Chroma

#print axioms Chroma.group_inside
#print axioms Chroma.state_move
#print axioms Chroma.cross_step
#print axioms Chroma.four_blind
end Bounds86
