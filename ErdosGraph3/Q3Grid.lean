import ErdosGraph3.PackLaw

/-!
# Three-step paths for the cube, Erdős 567(i)

The approach follows the path counting method of Z. Füredi, On a theorem
of Erdős and Simonovits on graphs not containing the cube,
https://arxiv.org/abs/1307.1062. We use a coarse unbalanced estimate.
The two vertex sets may be thought of as two different copies of V.
-/

noncomputable section
namespace Bounds567.Cube
open Finset Real
open scoped Classical

variable {V : Type*} {A B : Finset V} {E F : V → V → Prop} {p q : V × V}

def row (E : V → V → Prop) (B : Finset V) (u : V) := B.filter (E u)
def col (E : V → V → Prop) (A : Finset V) (v : V) := A.filter (fun u => E u v)

def grid (E : V → V → Prop) (A B : Finset V) :=
  (A ×ˢ B).filter (fun p => E p.1 p.2)

/-- Two opposite positions in a rectangle with the other two edges present. -/
def across (E : V → V → Prop) (p q : V × V) : Prop :=
  p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ E p.1 q.2 ∧ E q.1 p.2

/-- The possible middle edges of a three-edge path with endpoints p. -/
def through (E : V → V → Prop) (A B : Finset V) (p : V × V) :=
  (grid E A B).filter (across E p)

def paths (E : V → V → Prop) (A B : Finset V) : ℕ :=
  ∑ p ∈ A ×ˢ B, #(through E A B p)

def NoSix (E : V → V → Prop) (A B : Finset V) : Prop :=
  ∀ p ∈ A ×ˢ B, ∀ q ∈ through E A B p, ∀ r ∈ through E A B p, q.1 = r.1 ∨ q.2 = r.2

lemma mem_grid : p ∈ grid E A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ E p.1 p.2 := by
  simp [grid,and_assoc]

lemma mem_through : q ∈ through E A B p ↔ q ∈ grid E A B ∧ across E p q := mem_filter

lemma across.symm (h : across E p q) : across E q p :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.2,h.2.2.1⟩

lemma grid_sub : grid E A B ⊆ A ×ˢ B := filter_subset _ _

lemma through_eq (E : V → V → Prop) (A B : Finset V) (p : V × V) :
    through E A B p = grid E ((col E A p.2).erase p.1) ((row E B p.1).erase p.2) := by
  ext q
  simp only [mem_through,mem_grid,mem_erase,across,col,row,mem_filter]
  grind

lemma grid_rows (E : V → V → Prop) (A B : Finset V) :
    #(grid E A B) = ∑ u ∈ A, #(row E B u) := by
  change #((A ×ˢ B).filter (fun p => E p.1 p.2)) = _
  rw [show #((A ×ˢ B).filter (fun p => E p.1 p.2)) =
    ∑ p ∈ A ×ˢ B, if E p.1 p.2 then 1 else (0:ℕ) by simp, Finset.sum_product]
  simp [row]

lemma grid_cols (E : V → V → Prop) (A B : Finset V) :
    #(grid E A B) = ∑ v ∈ B, #(col E A v) := by
  change #((A ×ˢ B).filter (fun p => E p.1 p.2)) = _
  rw [show #((A ×ˢ B).filter (fun p => E p.1 p.2)) =
    ∑ p ∈ A ×ˢ B, if E p.1 p.2 then 1 else (0:ℕ) by simp, Finset.sum_product, sum_comm]
  simp [col]

lemma grid_transpose (E : V → V → Prop) (A B : Finset V) :
    #(grid E A B) = #(grid (fun u v => E v u) B A) := by
  rw [grid_cols, grid_rows]
  rfl

#print axioms through_eq
#print axioms grid_rows
end Bounds567.Cube
