import ErdosGraph3.InducedBoundaryExpand

/-!
# Parity after compression

A family with even incidences at the odd endpoints expands into
an even family of original edges. In particular, two classes with
the same endpoints have large combined weight.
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

def classWeight (z : V) (F : Finset (Finset V)) (α : Tag V) := weight z (part F α)

lemma cost_sum (z : V) (F : Finset (Finset V)) :
    ∑ α ∈ signatures F, classWeight z F α = weight z F := sum_weight F z

theorem even_weight (l : Long z F k) (u : I ⊆ signatures F) (v : I.Nonempty)
    (a : ∀ x, Even #(I.filter fun α => x ∈ ends F α)) :
    2*k ≤ ∑ α ∈ I, classWeight z F α := by
  rw [show (∑ α ∈ I, classWeight z F α) = weight z (expand F I) from (expand_weight z F I).symm]
  apply l (expand_sub _ _) (expand_ne u v)
  intro x
  rw [expand_inc,even_sum_iff_even_card_odd]
  simpa only [mem_ends] using a x

lemma parallel (l : Long z F k) (i : α ∈ signatures F) (j : β ∈ signatures F)
    (q : α ≠ β) (v : ends F α = ends F β) : 2*k ≤ classWeight z F α + classWeight z F β := by
  let I := ({α,β} : Finset (Tag V))
  have u : I ⊆ signatures F := insert_subset i (singleton_subset_iff.mpr j)
  have w : ∀ x, Even #(I.filter fun γ => x ∈ ends F γ) := by
    intro x
    unfold I
    rw [card_filter,sum_insert (by simp [q]),sum_singleton,v]
    exact ⟨_,rfl⟩
  simpa [I,q] using even_weight l u (insert_nonempty _ _) w

theorem compressed_weight (l : Long z F k) (u : I ⊆ signatures F) (v : I.Nonempty)
    (j : Set.InjOn (ends F) I) (a : Euler (I.image (ends F))) :
    2*k ≤ ∑ α ∈ I, classWeight z F α := by
  refine even_weight l u v fun x => ?_
  specialize a x
  rw [inc,card_filter,sum_image j] at a
  rw [card_filter]
  exact a

#print axioms even_weight
#print axioms parallel
#print axioms compressed_weight
end Bounds614.Boundary
