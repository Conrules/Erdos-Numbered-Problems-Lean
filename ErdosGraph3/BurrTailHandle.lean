import ErdosGraph3.BurrTailThin

/-!
# One extra vertex may have two neighbours in the core

The remaining exterior vertices can be grown as a forest,
also using the exceptional vertex as a root. Deleting a
suitable vertex of the original core gives a forest pattern
on the rest.
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


structure Handle (G : SimpleGraph V) (A B : Finset V) : Prop where
  apart : Disjoint A B
  small : #B+1 < #A
  head : ∃ x ∈ B, ∃ y ∈ A, End G (A.erase y) x ∧ Grows G (insert x A) (B.erase x)

lemma end_size : End G D x ↔ Bounds567.deg G D x ≤ 1 := by
  rw [Bounds567.deg,card_le_one]
  simp only [End,Bounds567.mem_near]
  grind

lemma head_size (i : y ∈ A) (h : End G (A.erase y) x) : Bounds567.deg G A x ≤ 2 := by
  have v := Sparse.increase G (notMem_erase y A) x
  rw [insert_erase i] at v
  have a := end_size.mp h
  split at v <;> omega

lemma Handle.remove (g : Handle G A B) :
    ∃ y ∈ A, Pattern G (A.erase y) B := by
  obtain ⟨x,_,y,i,a,q⟩ := g.head
  refine ⟨y,i,g.apart.mono_left (erase_subset _ _),?_,?_⟩
  · have := card_erase_add_one i
    have := g.small
    omega
  exact Sparse.first (end_size.mp a)
    (q.mono (insert_subset_insert x (erase_subset _ _)) Subset.rfl)

lemma Handle.peel (g : Handle G A B) (h : ¬Lands G (A ∪ B) C S)
    (u : v ∈ S) (l : Limited Cᶜ S (2*n)) (i : #A ≤ n) :
    ∃ L : Finset V, #L = #A-1 ∧ Miss n G L B C (near C S v) := by
  obtain ⟨y,j,q⟩ := g.remove
  have w := card_erase_add_one j
  have a : near C S v ⊆ S := filter_subset _ _
  refine ⟨A.erase y,by omega,q,by omega,?_,l.restrict a⟩
  rintro ⟨e,k⟩
  apply h
  rw [show A ∪ B = insert y (A.erase y ∪ B) by rw [←insert_union,insert_erase j]]
  apply Lands.insert k _ _ a u
  · exact fun x f _ => (mem_near.mp (k.maps x f)).2
  · simp [show y ∉ B from fun l => disjoint_left.mp g.apart j l]
  exact fun l => C.irrefl (mem_near.mp l).2

#print axioms end_size
#print axioms head_size
#print axioms Handle.remove
#print axioms Handle.peel
end Bounds545.Bridge
