import ErdosGraph3.FourLayerDiscriminant
import ErdosGraph3.SevenCosetObstruction

/-!
# Which pairs can have three common neighbors?

Three is the absolute codegree bound, and every pair
attaining it is in a single layer.
-/

noncomputable section
namespace Bounds766.Layers
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {F : Type*} [Field F] {L : Layout F}
  {a b c u v w : Pt F}

variable [Fintype F]

lemma same (ne : a ≠ b) (e : a.1 = b.1) : #(joint (graph L) a b) ≤ 3 := by
  let S := joint (graph L) a b
  have v : (S.image Prod.fst) ⊆ layers a.1 := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_joint.mp hx).1.2.good⟩
  have inj : Set.InjOn Prod.fst (S : Set (Pt F)) := by
    intro x hx y hy h
    obtain ⟨p,q⟩ := mem_joint.mp hx
    obtain ⟨r,s⟩ := mem_joint.mp hy
    exact one_per_layer ne e p.2 q.2 r.2 s.2 h
  have r := card_le_card v
  rw [card_image_of_injOn inj,size_layers] at r
  exact r

theorem heavy (h : 3 ≤ #(joint (graph L) a b)) : a.1 = b.1 := by
  obtain ⟨u,v,w,x,y,z,d,e,f⟩ := two_lt_card_iff.mp h
  obtain ⟨p,q⟩ := mem_joint.mp x
  obtain ⟨r,s⟩ := mem_joint.mp y
  obtain ⟨t,l⟩ := mem_joint.mp z
  by_contra ne
  exact mixed ne p.2 q.2 r.2 s.2 t.2 l.2 d e f

theorem pair_bound (L : Layout F) : PairCap (graph L) 3 := by
  intro a b ne
  by_cases h : 3 ≤ #(joint (graph L) a b)
  · exact same ne (heavy h)
  omega

#print axioms same
#print axioms heavy
#print axioms pair_bound
end Bounds766.Layers
