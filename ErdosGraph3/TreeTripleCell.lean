import ErdosGraph3.TreeTripleBit

/-!
# Full subcubes with a prescribed prefix

A cell with h free low bits divides at bit h-1. Every pair
crossing this split receives its common node label.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

namespace Cube
variable {n h k : ℕ}

variable {x y w q : Word n} {i j : Fin n} {b : Bool} {c : Finset (Word n) → Bool}

def cell (w : Word n) (h : ℕ) :=
  univ.filter (fun x : Word n => ∀ j : Fin n, h ≤ j.val → x j = w j)

def child (w : Word n) (i : Fin n) (b : Bool) :=
  cell (Function.update w i b) i.val

lemma mem_cell : x ∈ cell w h ↔ ∀ j : Fin n, h ≤ j.val → x j = w j := by
  simp [cell]

lemma mem_child : x ∈ child w i b ↔ Above i x w ∧ x i = b := by
  rw [child,mem_cell]
  constructor
  · intro l
    refine ⟨fun j u => ?_,by simpa using l i le_rfl⟩
    simpa [Function.update_of_ne u.ne'] using l j (Fin.le_def.mp u.le)
  rintro ⟨a,p⟩ j l
  rcases eq_or_lt_of_le (Fin.le_def.mpr l) with u|u
  · subst j
    simpa using p
  simpa [Function.update_of_ne u.ne'] using a j u

lemma partition (w : Word n) (i : Fin n) :
    cell w (i.val+1) = child w i false ∪ child w i true := by
  ext x
  rw [mem_cell,mem_union,mem_child,mem_child,←and_or_left]
  have v : x i = false ∨ x i = true := by cases x i <;> simp
  simp only [v,and_true]
  rfl

lemma label (u : x ∈ child w i b) (v : y ∈ child w i (!b)) :
    node x y = (i.val, mask w i.val) := by
  obtain ⟨a,h⟩ := mem_child.mp u
  obtain ⟨d,k⟩ := mem_child.mp v
  have l : Above i x y := fun j m => (a j m).trans (d j m).symm
  have t : x i ≠ y i := by rw [h,k]; cases b <;> decide
  rw [node,level_at l t]
  congr 1
  funext j
  unfold mask
  split
  · exact a j (by assumption)
  rfl

lemma cell_zero (w : Word n) : cell w 0 = {w} := by
  ext x
  rw [mem_cell,mem_singleton]
  exact ⟨fun h => funext fun i => h i (Nat.zero_le _),by rintro rfl i _;rfl⟩

lemma full (w : Word n) : cell w n = univ := by
  ext x
  simp [mem_cell,fun i : Fin n => i.isLt.not_ge]
end Cube

#print axioms Cube.mem_child
#print axioms Cube.partition
#print axioms Cube.label
end Bounds564
