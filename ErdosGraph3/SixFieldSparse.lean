import ErdosGraph3.SixFieldDegree
import ErdosGraph3.ForcingQuarter

/-!
# Transport of the codegree bound

Adding isolated vertices preserves the codegree condition
without changing the edge count. This lets the field order
and number of columns vary independently of the host order.
-/

noncomputable section
namespace Bounds766.FieldGraph
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W}
  {A B : Finset V} {n k l m a b : ℕ}

def Sparse (G : SimpleGraph V) : Prop := ∀ ⦃x y⦄, x ≠ y → #(joint G x y) ≤ 2

theorem Sparse.of_copy (s : Sparse G) (c : H ⊑ G) : Sparse H := by
  obtain ⟨f⟩ := c
  intro x y ne
  have sub : (joint H x y).image f ⊆ joint G (f x) (f y) := by
    intro z hz
    obtain ⟨w,t,rfl⟩ := mem_image.mp hz
    obtain ⟨u,v⟩ := mem_joint.mp t
    exact mem_joint.mpr ⟨f.toHom.map_rel' u,f.toHom.map_rel' v⟩
  have b := (card_le_card sub).trans (s (f.injective.ne ne))
  rwa [card_image_of_injective _ (show Function.Injective f from f.injective)] at b

theorem Sparse.push (s : Sparse G) (i : V ↪ W) : Sparse (G.map i) := by
  intro x y ne
  rcases (joint (G.map i) x y).eq_empty_or_nonempty with e|⟨z,p⟩
  · simp [e]
  obtain ⟨q,r⟩ := mem_joint.mp p
  obtain ⟨a,_,_,rfl,_⟩ := (map_adj i G _ _).mp q
  obtain ⟨b,_,_,rfl,_⟩ := (map_adj i G _ _).mp r
  have sub : joint (G.map i) (i a) (i b) ⊆ (joint G a b).image i := by
    intro w hw
    obtain ⟨wa,wb⟩ := mem_joint.mp hw
    obtain ⟨u,t,ut,ua,rfl⟩ := (map_adj i G _ _).mp wa
    obtain ⟨v,l,vl,vb,lt⟩ := (map_adj i G _ _).mp wb
    rw [i.injective ua] at ut
    rw [i.injective vb,i.injective lt] at vl
    exact mem_image.mpr ⟨t,mem_joint.mpr ⟨ut,vl⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (s (fun e => ne (congrArg i e))))

lemma Sparse.extend (s : Sparse G) (v : Fintype.card V ≤ n) :
    ∃ J : SimpleGraph (Fin n), Sparse J ∧ J.edgeSet.ncard = G.edgeSet.ncard := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin n) by simpa using v)
  exact ⟨G.map i,s.push i,by rw [edgeSet_map,Set.ncard_image_of_injective _ i.sym2Map.injective]⟩

theorem field_order {F : Type*} [Field F] [Fintype F] (two : (2:F) ≠ 0)
    {r : ℕ} (c : 2*r < Fintype.card F) (v : Fintype.card F*r ≤ n) :
    ∃ J : SimpleGraph (Fin n), Sparse J ∧ Fintype.card F*r*(2*r-1) ≤ 2*J.edgeSet.ncard := by
  obtain ⟨u⟩ := labels_exist c
  have b : Sparse (graph u) := fun _ _ e => common u e
  obtain ⟨J,h,t⟩ := b.extend (n := n)
    (by rw [Fintype.card_prod,Fintype.card_fin,mul_comm]; exact v)
  exact ⟨J,h,by rw [t]; exact size u two⟩

#print axioms Sparse.of_copy
#print axioms Sparse.push
#print axioms field_order
end Bounds766.FieldGraph
