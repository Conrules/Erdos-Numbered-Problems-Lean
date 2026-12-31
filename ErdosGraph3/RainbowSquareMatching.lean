import ErdosGraph3.RainbowSquareCells

/-!
# The rows and columns of a colour

Properness makes both projections of a single colour
injective. A colour occupying s cells has exactly s rows
and s columns.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {X Y K : Type*} {R : X → Y → Prop} {c : X → Y → K}
  {A : Finset X} {B : Finset Y} {x u : X} {y v : Y} {i j : K} {n : ℕ}

def matching (R : X → Y → Prop) (c : X → Y → K)
    (A : Finset X) (B : Finset Y) (i : K) :=
  (cells R A B).filter (fun p => c p.1 p.2 = i)

def rows (R : X → Y → Prop) (c : X → Y → K)
    (A : Finset X) (B : Finset Y) (i : K) :=
  (matching R c A B i).image Prod.fst

def cols (R : X → Y → Prop) (c : X → Y → K)
    (A : Finset X) (B : Finset Y) (i : K) :=
  (matching R c A B i).image Prod.snd

def size (R : X → Y → Prop) (c : X → Y → K)
    (A : Finset X) (B : Finset Y) (i : K) : ℝ := #(matching R c A B i)

lemma size_nn (R : X → Y → Prop) (c : X → Y → K)
    (A : Finset X) (B : Finset Y) (i : K) : 0 ≤ size R c A B i := Nat.cast_nonneg _

@[simp] lemma mem_matching :
    (x,y) ∈ matching R c A B i ↔ x ∈ A ∧ y ∈ B ∧ R x y ∧ c x y = i := by
  simp [matching,and_assoc]

lemma rows_sub : rows R c A B i ⊆ A := by
  intro x hx
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hx
  exact (mem_matching.mp h).1

lemma cols_sub : cols R c A B i ⊆ B := by
  intro y hy
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hy
  exact (mem_matching.mp h).2.1

lemma Latin.row_inj (t : Latin R c) :
    Set.InjOn Prod.fst (↑(matching R c A B i) : Set (X × Y)) := by
  rintro ⟨x,y⟩ p ⟨u,v⟩ q e
  obtain ⟨_,_,a,b⟩ := mem_matching.mp p
  obtain ⟨_,_,h,k⟩ := mem_matching.mp q
  change x = u at e
  subst u
  exact Prod.ext rfl (t.row a h (b.trans k.symm))

lemma Latin.col_inj (t : Latin R c) :
    Set.InjOn Prod.snd (↑(matching R c A B i) : Set (X × Y)) := by
  rintro ⟨x,y⟩ p ⟨u,v⟩ q e
  obtain ⟨_,_,a,b⟩ := mem_matching.mp p
  obtain ⟨_,_,h,k⟩ := mem_matching.mp q
  change y = v at e
  subst v
  exact Prod.ext (t.col a h (b.trans k.symm)) rfl

lemma Latin.dims (t : Latin R c) (A : Finset X) (B : Finset Y) (i : K) :
    (#(rows R c A B i) : ℝ) = size R c A B i ∧
    (#(cols R c A B i) : ℝ) = size R c A B i := by
  rw [rows,cols,card_image_of_injOn t.row_inj,card_image_of_injOn t.col_inj]
  exact ⟨rfl,rfl⟩

#print axioms Latin.row_inj
#print axioms Latin.col_inj
#print axioms Latin.dims
end Bounds810
