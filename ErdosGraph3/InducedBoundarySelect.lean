import ErdosGraph3.InducedBoundaryClasses

/-!
# Transferring small sets of compressed edges

A dense set of compressed edges contains a circuit. Retaining the
corresponding classes certifies the weight bound in the original graph.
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

def compressed (F : Finset (Finset V)) := (signatures F).image (ends F)

def select (F E : Finset (Finset V)) := (signatures F).filter fun α => ends F α ∈ E

lemma select_sub (F E : Finset (Finset V)) : select F E ⊆ signatures F :=
  filter_subset _ _

lemma recover (u : E ⊆ compressed F) : (select F E).image (ends F) = E := by
  ext e
  constructor
  · intro i
    obtain ⟨_,j,rfl⟩ := mem_image.mp i
    exact (mem_filter.mp j).2
  intro i
  obtain ⟨α,j,rfl⟩ := mem_image.mp (u i)
  exact mem_image.mpr ⟨α,mem_filter.mpr ⟨j,i⟩,rfl⟩

lemma select_card (u : E ⊆ compressed F) (v : Set.InjOn (ends F) (signatures F)) :
    #(select F E) = #E := by
  rw [←card_image_of_injOn (v.mono (show (select F E : Set (Tag V)) ⊆ signatures F
    from select_sub _ _)),recover u]

lemma compressed_nodes (t : Tight F r) : nodes (compressed F) ⊆ high F := by
  intro x i
  obtain ⟨_,j,b⟩ := mem_nodes.mp i
  obtain ⟨α,_,rfl⟩ := mem_image.mp j
  exact ends_sub t α b

theorem dense_weight (l : Long z F k) (q : Pairs (compressed F))
    (v : Set.InjOn (ends F) (signatures F)) (u : E ⊆ compressed F) (b : Dense E 0) :
    2*k ≤ ∑ α ∈ select F E, classWeight z F α := by
  obtain ⟨J,i,d⟩ := b.circuit (q.sub u)
  have y := i.trans u
  have a : select F J ⊆ select F E :=
    fun _ t => mem_filter.mpr ⟨(mem_filter.mp t).1,i (mem_filter.mp t).2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg a (fun _ _ _ => Nat.zero_le _))
  have e : (select F J).Nonempty := by
    rw [←card_pos,select_card y v]
    exact card_pos.mpr d.1
  exact compressed_weight l (select_sub _ _) e (v.mono (select_sub _ _)) (by
    rw [recover y]; exact d.euler)

#print axioms select_card
#print axioms compressed_nodes
#print axioms dense_weight
end Bounds614.Boundary
