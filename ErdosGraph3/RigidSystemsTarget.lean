import ErdosGraph3.RigidSystemsTriangle

/-!
# A multiplicity test for the proposed extremizer

If the maximum multiplicity is below t then the same
colouring avoids the graph formed by attaching one new
vertex to t clique vertices. In particular multiplicity
two suffices for the outstanding three-edge comparison.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear
open scoped Classical

variable {V W : Type} {C : SimpleGraph W} {G : SimpleGraph V}
  {n d k t : ℕ} {A B : Finset V} {S T X Y Z D P Q : Finset W}
  {v w : W} {x y r : V} {F : Fin n → Finset W}

open Bounds87

lemma target_clique (n t : ℕ) :
    (knPlusTEdges n t).IsNClique n ((univ : Finset (Fin n)).image Option.some) := by
  constructor
  · intro x i y j e
    obtain ⟨a,_,rfl⟩ := mem_image.mp i
    obtain ⟨b,_,rfl⟩ := mem_image.mp j
    exact fun u => e (congrArg Option.some u)
  rw [card_image_of_injective _ (Option.some_injective _),card_univ,Fintype.card_fin]

theorem Family.attachment (h : Family C T n d F) (p : 3 ≤ n) (q : d ≤ n-2)
    (s : d < t) (l : t ≤ n) :
    RamseyGaps.diag n < diagonalGraphRamsey (knPlusTEdges n t) := by
  by_contra! g
  obtain ⟨e,u⟩ := h.forced_red p (target_clique n t) g
  obtain ⟨r,b⟩ := h.location p q (target_clique n t) u
  obtain ⟨v,i,w⟩ := b none (by simp)
  have m (z : Fin t) : ∃ j, e (some (Fin.castLE l z)) = Sum.inr j :=
    r _ (mem_image_of_mem _ (mem_univ _))
  choose f a using m
  have o : Function.Injective f := by
    intro x y t
    have c := u.inj (mem_univ _) (mem_univ _) ((a x).trans
      ((congrArg Sum.inr t).trans (a y).symm))
    have z := congrArg Fin.val (Option.some.inj c)
    exact Fin.ext z
  have k : univ.image f ⊆ incidence F v := by
    intro j t
    obtain ⟨x,_,rfl⟩ := mem_image.mp t
    have c := u.edges none (mem_univ _) (some (Fin.castLE l x)) (mem_univ _) x.isLt
    rw [w,a x] at c
    exact mem_filter.mpr ⟨mem_univ _,c⟩
  have := (card_le_card k).trans (h.count _ i)
  rw [card_image_of_injective _ o,card_univ,Fintype.card_fin] at this
  omega

theorem low_multiplicity (p : 4 ≤ n) (h : ExistsFamily n 2) :
    RamseyGaps.diag n < diagonalGraphRamsey (knPlusTEdges n 3) := by
  obtain ⟨W,C,T,F,b⟩ := h
  exact b.attachment (by omega) (by omega) (by omega) (by omega)

#print axioms target_clique
#print axioms Family.attachment
#print axioms low_multiplicity
end Bounds545.Rigid
