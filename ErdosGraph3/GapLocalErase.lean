import ErdosGraph3.GapLocalBase

/-!
# Erasing a monochromatic constraint

Once the variables of a violated constraint are erased,
the remaining colouring together with its colour on that
constraint recovers the extension.
-/

noncomputable section
namespace RamseyGaps.Local
open Finset Real
open scoped Classical

variable {V : Type} {F : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b d : ℕ} {a z : ℝ}

lemma remove (e : x ∈ S) (i : T ∈ extensions F (S.erase x) x) :
    T ⊆ S ∧ ∀ U ⊆ S.erase x, T ∩ U ∈ good F U := by
  rcases mem_union.mp i with g|g
  · exact ⟨(mem_good.mp g).1.trans (erase_subset _ _),fun _ u => restrict g u⟩
  obtain ⟨A,h,rfl⟩ := mem_image.mp g
  refine ⟨insert_subset e ((mem_good.mp h).1.trans (erase_subset _ _)),fun U u => ?_⟩
  have z : x ∉ U := fun j => notMem_erase x S (u j)
  rw [insert_inter_of_notMem z]
  exact restrict h u

def active (F : Finset (Finset V)) (S : Finset V) (x : V) :=
  F.filter fun B => x ∈ B ∧ B ⊆ S

def fill (F : Finset (Finset V)) (S B : Finset V) :=
  good F (S \ B) ∪ (good F (S \ B)).image (· ∪ B)

lemma fill_size (F : Finset (Finset V)) (S B : Finset V) :
    #(fill F S B) ≤ 2 * #(good F (S \ B)) := by
  rw [fill,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

lemma erased (g : T ⊆ S) (j : T ∩ (S \ B) ∈ good F (S \ B))
    (a : B ⊆ T ∨ Disjoint B T) : T ∈ fill F S B := by
  apply mem_union.mpr
  rcases a with a|a
  · right
    refine mem_image.mpr ⟨_,j,?_⟩
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    exact ⟨fun h => h.elim And.left (fun i => a i),
      fun i => or_iff_not_imp_right.mpr fun b => ⟨i,g i,b⟩⟩
  left
  have b : T ⊆ S \ B :=
    fun x i => mem_sdiff.mpr ⟨g i,fun h => disjoint_left.mp a h i⟩
  rwa [inter_eq_left.mpr b] at j
#print axioms remove
#print axioms erased
#print axioms fill_size
end RamseyGaps.Local
