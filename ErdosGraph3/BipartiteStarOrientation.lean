import ErdosGraph3.BipartiteStarCover

/-!
# Exchanging the parts and solving the single colour case

The symmetry in the part sizes holds for all positive
parameters of Erdős 558. The first possible order is s+t.
-/

noncomputable section
namespace Bounds558.Star
open Finset SimpleGraph Real
open scoped Classical

open Moment (R forced ceiling)
variable {V I : Type} {n k s m t u d : ℕ}
  {C : Fin k → V → V → Prop}


theorem flip {G : SimpleGraph V} (h : completeBipartiteGraph (Fin s) (Fin t) ⊑ G) :
    completeBipartiteGraph (Fin t) (Fin s) ⊑ G := by
  obtain ⟨f⟩ := h
  exact Moment.contain
    ⟨fun i => f (.inr i),fun _ _ e => Sum.inr.inj (f.injective e)⟩
    ⟨fun j => f (.inl j),fun _ _ e => Sum.inl.inj (f.injective e)⟩
    (fun _ _ => f.toHom.map_rel' (by simp [completeBipartiteGraph]))

theorem reverse (h : Forces k s t n) : Forces k t s n := by
  intro D
  obtain ⟨i,f⟩ := h D
  exact ⟨i,flip f⟩

theorem swap (a : 1 ≤ k) (b : 1 ≤ s) (c : 1 ≤ t) :
    R k s t = R k t s :=
  le_antisymm (ceiling (reverse (forced a c b))) (ceiling (reverse (forced a b c)))

theorem size (a : 1 ≤ k) (b : 1 ≤ s) (c : 1 ≤ t) :
    s+t ≤ R k s t := by
  let i : Fin k := ⟨0,a⟩
  obtain ⟨_,⟨f⟩⟩ := forced a b c (EdgeLabeling.mk (fun _ _ _ => i) (fun _ _ _ => rfl))
  simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

theorem one (b : 1 ≤ s) (c : 1 ≤ t) : R 1 s t = s+t := by
  refine le_antisymm (ceiling ?_) (size le_rfl b c)
  intro D
  let f := Fintype.equivOfCardEq (show Fintype.card (Fin s ⊕ Fin t) =
    Fintype.card (Fin (s+t)) by simp)
  refine ⟨0,Moment.contain
    ⟨fun i => f (.inl i),fun _ _ e => Sum.inl.inj (f.injective e)⟩
    ⟨fun j => f (.inr j),fun _ _ e => Sum.inr.inj (f.injective e)⟩ ?_⟩
  intro i j
  exact (TopEdgeLabeling.labelGraph_adj _ _).mpr
    ⟨f.injective.ne (by simp),Subsingleton.elim _ _⟩

#print axioms swap
#print axioms size
#print axioms one
end Bounds558.Star
