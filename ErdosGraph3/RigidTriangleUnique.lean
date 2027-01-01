import ErdosGraph3.RigidTriangleSupport

/-!
# The unique monochromatic clique of order n

Every red n-clique is inside one larger red clique of low
degree vertices. If there are more than n of them, each
outside vertex hits at most one. But a blue (n−1)-clique
outside must hit all of them.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y Z F D' Q' : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ q s : W}
  {i k m n f a b d r t N : ℕ} {e : V → W} {b₀ : Bool}


variable (h : State C S n)
include h

lemma State.lone (i : X ⊆ S) (c : C.IsClique (X : Set W)) (p : n < #X)
    (j : v ∈ S \ X) : #(near C X v) ≤ 1 := by
  refine card_le_one.mpr fun a r b s => ?_
  obtain ⟨u,l⟩ := mem_near.mp r
  obtain ⟨t,m⟩ := mem_near.mp s
  by_contra e
  have b' : a ∈ X.erase b := mem_erase.mpr ⟨e,u⟩
  have g : C.IsClique (↑(X.erase b) : Set W) :=
    fun _ r _ s => c (mem_erase.mp r).2 (mem_erase.mp s).2
  have z := card_erase_add_one t
  have w := h.dry (X.erase b) ((erase_subset _ _).trans i) g (by omega)
  have f : v ∈ S \ X.erase b :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp j).1,fun d => (mem_sdiff.mp j).2 (mem_erase.mp d).2⟩
  exact w _ b' _ b' (by simp) _ f _ (mem_sdiff.mpr ⟨i t,notMem_erase _ _⟩)
    l.symm (c u t e) m

lemma State.exact_card : #(low C S n) = n := by
  obtain ⟨X,i,c,k⟩ := h.forced
  have w := card_le_card (h.support i c k)
  apply le_antisymm _ (by omega)
  by_contra! p
  let U := low C S n
  have a : U ⊆ S := filter_subset _ _
  obtain ⟨Y,j,b,s⟩ := h.outside
  have l : U ⊆ Y.biUnion (near C U) := by
    intro x z
    have f : x ∉ Y := fun r => (mem_sdiff.mp (j r)).2 z
    obtain ⟨y,m,u⟩ := h.hit (a z) (j.trans sdiff_subset) b s f
    exact mem_biUnion.mpr ⟨y,m,mem_near.mpr ⟨z,u.symm⟩⟩
  have v : #U ≤ #Y*1 := (card_le_card l).trans
    (card_biUnion_le_card_mul _ _ _ (fun _ r => h.lone a h.red p (j r)))
  unfold U at v
  omega

theorem State.unique (i : X ⊆ S) (c : C.IsClique (X : Set W)) (k : #X = n) :
    X = low C S n :=
  eq_of_subset_of_card_le (h.support i c k) (by rw [k,h.exact_card])

theorem State.only :
    ∃! X : Finset W, X ⊆ S ∧ (C.IsClique (X : Set W) ∨ Cᶜ.IsClique (X : Set W)) ∧ #X = n := by
  refine ⟨low C S n,⟨filter_subset _ _,Or.inl h.red,h.exact_card⟩,?_⟩
  rintro X ⟨i,c|b,k⟩
  · exact h.unique i c k
  have := h.blue i b
  have := h.big
  omega

#print axioms State.lone
#print axioms State.exact_card
#print axioms State.unique
#print axioms State.only
end Bounds545.Rigid
