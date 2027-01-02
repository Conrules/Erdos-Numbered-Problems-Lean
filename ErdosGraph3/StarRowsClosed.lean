import ErdosGraph3.StarRowsDegree

/-!
# Keeping all the column poles and paired rows

For each chosen column include its pole as well. For
each exceptional row include its negative. Once rows are
paired without fixed points, all vertices in column zero
gain an extra neighbour in that column.
-/

noncomputable section
namespace Bounds552.Rows
open Finset SimpleGraph Real
open scoped Classical

open Plane
variable {K : Type} [Field K] [Fintype K] {n m k q d N r : ℕ} {A S : Finset K} {P : Finset (Point K)}

def Closed (S : Finset K) : Prop := ∀ y ∈ S, -y ∈ S ∧ y ≠ -y

def extra (A : Finset K) (x : Point K) : Vertex K :=
  if x.1 ∈ A then .inr x.1 else .inl (0,-x.2)

lemma extra_closed (v : Closed S) {x : Point K} (i : x ∈ core A S) :
    extra A x ∈ (core A S).disjSum A ∧ (graph K).Adj (.inl x) (extra A x) := by
  rw [extra]
  split
  next e => exact ⟨inr_mem_disjSum.mpr e,⟨by simp,rfl⟩⟩
  next e =>
    have a := (mem_union.mp i).resolve_left (fun p => e (mem_product.mp p).1)
    obtain ⟨y,j,rfl⟩ := mem_image.mp a
    obtain ⟨b,c⟩ := v _ j
    refine ⟨inl_mem_disjSum.mpr (mem_union_right _ (mem_image.mpr ⟨-y,b,rfl⟩)),⟨?_,?_⟩⟩
    · intro h
      have u : -y = - -y := congrArg Prod.snd (Sum.inl.inj h)
      exact c (neg_injective u)
    change -y + - -y = (0:K)*0
    simp

omit [Fintype K] in
lemma extra_distinct (c : Covers A S) {x : Point K} {a : K} (i : a ∈ A) :
    extra A x ≠ .inl (pick x a) := by
  rw [extra]
  split
  · simp
  next e =>
    rw [pick]
    split
    next r => exact (e ((show x.1 = a from congrArg Prod.fst r).symm ▸ i)).elim
    next r =>
      intro w
      exact c.1 ((show 0 = a from congrArg Prod.fst (Sum.inl.inj w)).symm ▸ i)
#print axioms extra_closed
#print axioms extra_distinct
end Bounds552.Rows
