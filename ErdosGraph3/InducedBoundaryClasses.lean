import ErdosGraph3.InducedBoundaryParity

/-!
# Removing a single class

Deleting one representative preserves many even sets outside the class.
At excess three this gives the sharp upper bound on a single class weight.
-/

noncomputable section
namespace Bounds614.Boundary
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {α β γ : Tag V} {I J' K' : Finset (Tag V)}

lemma deleting (p : Pairs F) (d : Dense F (r+1)) (i : α ∈ signatures F) :
    ∃ E ⊆ F, Dense E r ∧ Covers E (F \ part F α) := by
  obtain ⟨e,j,rfl⟩ := mem_image.mp i
  refine ⟨F.erase e,erase_subset _ _,d.drop p j,?_⟩
  intro K a f u
  exact mem_sdiff.mpr ⟨(mem_erase.mp (a.sub u)).2,
    fun v => Finset.disjoint_left.mp (miss_part a) v u⟩

lemma drop_weight (z : V) (F : Finset (Finset V)) (α : Tag V) :
    weight z (F \ part F α) + classWeight z F α = weight z F :=
  sum_sdiff (show part F α ⊆ F from part_sub)

lemma individual (p : Pairs F) (t : Tight F 3) (l : Long z F k)
    (i : α ∈ signatures F) : classWeight z F α + 4*k ≤ weight z F := by
  obtain ⟨E,u,d,a⟩ := deleting (r:=2) p ⟨t.active,t.size.ge⟩ i
  have := cover_bound (p.sub u) d (l.sub u) a
  have := drop_weight z F α
  omega

lemma no_even (l : Long z F k) (b : ∀ α ∈ signatures F, classWeight z F α ≤ m)
    (u : m < 2*k) : ∀ α ∈ signatures F, ¬ Euler (part F α) := by
  intro α i t
  have a : 2*k ≤ classWeight z F α := l part_sub (populated i) t
  have := b α i
  omega

lemma injective (l : Long z F k) (b : ∀ α ∈ signatures F, classWeight z F α ≤ m)
    (u : m < k) : Set.InjOn (ends F) (signatures F) := by
  intro α i β j e
  by_contra v
  have := parallel l i j v e
  have := b α i
  have := b β j
  omega

#print axioms deleting
#print axioms drop_weight
#print axioms individual
#print axioms no_even
#print axioms injective
end Bounds614.Boundary
