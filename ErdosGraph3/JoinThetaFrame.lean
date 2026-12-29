import ErdosGraph3.JoinThetaEmbed

/-!
# Orienting the theta and finding room for leaves

The two disjoint parts lie in the two neighbourhoods with
the opposite anchor removed. A theta copy can start in
either part. The choice of that part fixes the orientation
of all its paths.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V : Type*} {G J : SimpleGraph V} {x y u v i j : V}
  {t n k l m s : ℕ} {A B U W : Finset V}

def aligns (A B : Finset V) (f : Vert t → V) :=
  f (.inl false) ∈ A ∧ f (.inl true) ∈ B ∧
    ∀ i, f (.inr (i,false)) ∈ B ∧ f (.inr (i,true)) ∈ A

lemma oriented (ht : 0 < t) (p : Parts J A B) {f : Vert t → V} (r : Routes J f)
    (a : f (.inl false) ∈ A) : aligns A B f := by
  have u (i : Fin t) : f (.inr (i,false)) ∈ B := p.mem_of_mem_adj a (r i).1
  have v (i : Fin t) : f (.inr (i,true)) ∈ A :=
    p.symm.mem_of_mem_adj (u i) (r i).2.1
  let i : Fin t := ⟨0,ht⟩
  exact ⟨a,p.mem_of_mem_adj (v i) (r i).2.2,fun j => ⟨u j,v j⟩⟩

def needed (t k : ℕ) := if k = 0 then 1 else 2+2*t+k

variable [Fintype V]

lemma choose_leaves (f : Vert t ↪ V) (h : needed t k ≤ D J (f (.inl false))) :
    ∃ g : Fin k ↪ V, (∀ i, J.Adj (f (.inl false)) (g i)) ∧ ∀ i z, g i ≠ f z := by
  by_cases e : k = 0
  · subst k
    exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  rw [needed,if_neg e] at h
  let S := ns J (f (.inl false))
  let T := univ.image f
  have d : #T ≤ 2+2*t := card_image_le.trans (by rw [card_univ,theta_order])
  have p : k ≤ Fintype.card (↥(S \ T)) := by
    rw [Fintype.card_coe]
    have r : 2+2*t+k ≤ #S := h
    exact le_trans (by omega) (le_card_sdiff T S)
  let g := (Fin.castLEEmb p).trans (Fintype.equivFin (↥(S \ T))).symm.toEmbedding
  refine ⟨⟨fun i => (g i).val,fun _ _ w => g.injective (Subtype.ext w)⟩,?_,?_⟩
  · exact fun i => mem_ns.mp (mem_sdiff.mp (g i).property).1
  intro i z w
  exact (mem_sdiff.mp (g i).property).2 (mem_image.mpr ⟨z,mem_univ _,w.symm⟩)

structure Frame (G J : SimpleGraph V) (x y : V) (A B : Finset V) : Prop where
  edge : G.Adj x y
  left : A ⊆ (ns G x).erase y
  right : B ⊆ (ns G y).erase x
  sides : Parts J A B
  sub : J ≤ G

lemma Frame.flip (h : Frame G J x y A B) : Frame G J y x B A :=
  ⟨h.edge.symm,h.right,h.left,h.sides.symm,h.sub⟩

lemma Frame.avoid (h : Frame G J x y A B) (u : i ∈ A ∨ i ∈ B) : i ≠ x ∧ i ≠ y := by
  rcases u with a|b
  · obtain ⟨p,q⟩ := mem_erase.mp (h.left a)
    exact ⟨(mem_ns.mp q).ne.symm,p⟩
  obtain ⟨p,q⟩ := mem_erase.mp (h.right b)
  exact ⟨p,(mem_ns.mp q).ne.symm⟩

#print axioms oriented
#print axioms choose_leaves
#print axioms Frame.avoid
end Bounds766.Join
