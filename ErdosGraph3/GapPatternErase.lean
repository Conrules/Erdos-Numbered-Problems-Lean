import ErdosGraph3.GapPatternBase

/-!
# Erasing a forbidden pattern

After erasing all variables of B, the pattern on B and the remaining
partial colouring determine the failed extension.
-/

noncomputable section
namespace RamseyGaps.Pattern
open Finset Real
open RamseyGaps.Local (System active)
open scoped Classical

variable {V : Type} {F : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b d : ℕ} {a z M : ℝ}
  {C : Finset V → Finset (Finset V)}

lemma remove (e : x ∈ S) (i : T ∈ extensions C F (S.erase x) x) :
    T ⊆ S ∧ ∀ U ⊆ S.erase x, T ∩ U ∈ good C F U := by
  rcases mem_union.mp i with g|g
  · exact ⟨(mem_good.mp g).1.trans (erase_subset _ _),fun _ u => restrict g u⟩
  obtain ⟨A,h,rfl⟩ := mem_image.mp g
  refine ⟨insert_subset e ((mem_good.mp h).1.trans (erase_subset _ _)),fun U u => ?_⟩
  have z : x ∉ U := fun j => notMem_erase x S (u j)
  rw [insert_inter_of_notMem z]
  exact restrict h u

def fill (C : Finset V → Finset (Finset V)) (F : Finset (Finset V)) (S B : Finset V) :=
  ((C B) ×ˢ good C F (S \ B)).image fun p => p.1 ∪ p.2

lemma fill_size (C : Finset V → Finset (Finset V)) (F : Finset (Finset V)) (S B : Finset V) :
    #(fill C F S B) ≤ #(C B) * #(good C F (S \ B)) := by
  exact card_image_le.trans_eq (card_product _ _)

lemma erased (g : T ⊆ S) (j : T ∩ (S \ B) ∈ good C F (S \ B))
    (a : T ∩ B ∈ C B) : T ∈ fill C F S B := by
  refine mem_image.mpr ⟨(T ∩ B,T ∩ (S \ B)),mem_product.mpr ⟨a,j⟩,?_⟩
  change (T ∩ B) ∪ (T ∩ (S \ B)) = T
  ext x
  simp only [mem_union,mem_inter,mem_sdiff]
  exact ⟨fun h => h.elim And.left And.left,fun i =>
    (em (x ∈ B)).imp (fun p => ⟨i,p⟩) (fun p => ⟨i,g i,p⟩)⟩
#print axioms remove
#print axioms fill_size
#print axioms erased
end RamseyGaps.Pattern
