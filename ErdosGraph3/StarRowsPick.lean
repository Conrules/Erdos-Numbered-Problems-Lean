import ErdosGraph3.StarRowsPairs

/-!
# Replacing a lost loop by a point of column zero

Keep all points on d nonzero columns. In each full column
an arbitrary point has one neighbour unless that neighbour
would be itself. In the exceptional case use (0,−y), one
point serving each pair of opposite columns.
-/

noncomputable section
namespace Bounds552.Rows
open Finset SimpleGraph Real
open scoped Classical

open Plane
variable {K : Type} [Field K] [Fintype K] {n m k q d N r : ℕ} {A S : Finset K} {P : Finset (Point K)}

def pick (x : Point K) (a : K) : Point K :=
  if x = (a,x.1*a-x.2) then (0,-x.2) else (a,x.1*a-x.2)

def core (A S : Finset K) : Finset (Point K) :=
  A ×ˢ univ ∪ S.image (fun y => (0,-y))

lemma pick_mem (c : Covers A S) (x : Point K) {a : K} (i : a ∈ A) :
    pick x a ∈ core A S := by
  rw [core,pick]
  split
  next e =>
    have f : x.1 = a := congrArg Prod.fst e
    have g : x.2 = x.1*a-x.2 := congrArg Prod.snd e
    have v : x.2 ∈ S := c.2 a i _ (by rw [f] at g; linear_combination g)
    exact mem_union_right _ (mem_image.mpr ⟨_,v,rfl⟩)
  exact mem_union_left _ (mem_product.mpr ⟨i,mem_univ _⟩)

omit [Fintype K] in
lemma pick_inj (c : Covers A S) (x : Point K) :
    Function.Injective (fun a : A => pick x a.val) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have f : a ≠ 0 := fun e => c.1 (e ▸ i)
  have g : b ≠ 0 := fun e => c.1 (e ▸ j)
  simp only [pick] at h
  apply Subtype.ext
  change a = b
  split at h <;> split at h
  · rename_i u v
    exact congrArg Prod.fst (u.symm.trans v)
  · exact (g (congrArg Prod.fst h.symm)).elim
  · exact (f (congrArg Prod.fst h)).elim
  exact congrArg Prod.fst h

omit [Fintype K] in
lemma pick_adj (c : Covers A S) (x : Point K) {a : K} (i : a ∈ A) :
    (graph K).Adj (.inl x) (.inl (pick x a)) := by
  rw [pick]
  split
  next e =>
    have t : x.1 = a := congrArg Prod.fst e
    refine ⟨fun w => c.1 ((show a = 0 from t.symm.trans (congrArg Prod.fst (Sum.inl.inj w))) ▸ i),?_⟩
    change x.2 + -x.2 = x.1*0
    simp
  next e =>
    exact ⟨fun w => e (Sum.inl.inj w),show x.2+(x.1*a-x.2) = _ from add_sub_cancel _ _⟩
#print axioms pick_mem
#print axioms pick_inj
#print axioms pick_adj
end Bounds552.Rows
