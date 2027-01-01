import ErdosGraph3.RigidForkOpen
import ErdosGraph3.ChromaRamseyCover

/-!
# Counting large cliques through a prescribed vertex

Counting binary assignments gives at least 2^(r−1)
r-cliques in any graph with the vertex Ramsey property
for two copies of K_r. Each such clique in the open
neighbourhood extends by the prescribed vertex.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear
open scoped Classical

variable {W : Type} {C : SimpleGraph W} {n d k : ℕ}
  {S T U J K X Y Z D P Q : Finset W} {v w x y a b : W}

def sets (C : SimpleGraph W) (D : Finset W) (k : ℕ) :=
  (D.powersetCard k).filter fun (B : Finset W) => C.IsClique (B : Set W)

lemma mem_sets {B : Finset W} : B ∈ sets C D k ↔ B ⊆ D ∧ #B = k ∧ C.IsClique (B : Set W) := by
  simp only [sets,mem_filter,mem_powersetCard,and_assoc]

lemma VertexRamsey.count [Fintype W] (g : VertexRamsey C D (k+1)) :
    2^k ≤ #(sets C D (k+1)) := by
  let A := sets C D (k+1)
  have q : ∀ x : A, #x.val = k+1 := fun x => (mem_sets.mp x.property).2.1
  have v : ∀ T : Finset W, ∃ x : A, x.val ⊆ T ∨ Disjoint T x.val := by
    intro T
    obtain ⟨B,i,c,r,u⟩ := g (D ∩ T) inter_subset_left
    refine ⟨⟨B,mem_sets.mpr ⟨i,r,c⟩⟩,?_⟩
    rcases u with a|a
    · exact Or.inl (a.trans inter_subset_right)
    exact Or.inr (disjoint_left.mpr fun _ b l => disjoint_left.mp a (mem_inter.mpr ⟨i l,b⟩) l)
  have h := Bounds87.covering (fun x : A => x.val) q v
  rw [pow_succ,Fintype.card_coe] at h
  exact Nat.le_of_mul_le_mul_right h (by decide)

theorem extend_count (v : W) (C : SimpleGraph W) (D : Finset W) (k : ℕ) :
    #(sets C (near C D v) k) ≤
      #((sets C (insert v D) (k+1)).filter fun B => v ∈ B) := by
  have l (B : Finset W) (i : B ∈ sets C (near C D v) k) : v ∉ B :=
    fun j => C.irrefl (mem_near.mp ((mem_sets.mp i).1 j)).2
  have f : Set.InjOn (insert v) (↑(sets C (near C D v) k) : Set (Finset W)) := by
    intro B i T j e
    simpa only [erase_insert (l B i),erase_insert (l T j)] using
      congrArg (fun P : Finset W => P.erase v) e
  rw [← card_image_of_injOn f]
  apply card_le_card
  intro P p
  obtain ⟨B,i,rfl⟩ := mem_image.mp p
  obtain ⟨b,q,t⟩ := mem_sets.mp i
  refine mem_filter.mpr ⟨mem_sets.mpr ⟨insert_subset_insert v
    (fun _ j => (mem_near.mp (b j)).1),?_,Ear.extend t (fun _ j => (mem_near.mp (b j)).2)⟩,
    mem_insert_self _ _⟩
  rw [card_insert_of_notMem (l B i),q]

#print axioms VertexRamsey.count
#print axioms extend_count
end Bounds545.Rigid
