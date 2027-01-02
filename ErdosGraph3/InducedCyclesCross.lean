import ErdosGraph3.InducedCyclesThree

/-!
# Forced intersections in a light cover

If all rows are covered with weight below 4k, a four-row count
forces simultaneous membership. Change the rows to obtain the other
nonzero membership patterns.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

def Covers (F H : Finset (Finset V)) := ∀ ⦃J⦄, Row F J → J ⊆ H

def Cross (F : Finset (Finset V)) := ∀ ⦃J K L⦄, Row F J → Row F K → Row F L →
  Row F (J ∆ K ∆ L) → ∃ e ∈ J, e ∈ K ∧ e ∈ L

theorem intersect_of_small (l : Long z F k) (h : Covers F H)
    (v : weight z H < 4*k) : Cross F := by
  intro J K L a b c d
  by_contra! q
  have := four z (h a) (h b) (h c) q
  have := a.bound l
  have := b.bound l
  have := c.bound l
  have := d.bound l
  omega

lemma Triple.pair (a : Triple F J K L) (h : Cross F) :
    ∃ e ∈ J, e ∈ K ∧ e ∉ L := by
  have eq : J ∆ K ∆ (L ∆ J) = K ∆ L := by
    ext e
    simp only [mem_symmDiff]
    tauto
  obtain ⟨e,i,j,v⟩ := h a.a a.b a.ca (by rw [eq]; exact a.bc)
  refine ⟨e,i,j,?_⟩
  rw [mem_symmDiff] at v
  tauto

lemma Triple.one (a : Triple F J K L) (h : Cross F) :
    ∃ e ∈ J, e ∉ K ∧ e ∉ L := by
  have eq : J ∆ (J ∆ K) ∆ (L ∆ J) = J ∆ K ∆ L := by
    ext e
    simp only [mem_symmDiff]
    tauto
  obtain ⟨e,i,j,v⟩ := h a.a a.ab a.ca (by rw [eq]; exact a.abc)
  refine ⟨e,i,?_⟩
  rw [mem_symmDiff] at v j
  tauto

#print axioms intersect_of_small
#print axioms Triple.pair
#print axioms Triple.one
end Bounds614.Cycles
