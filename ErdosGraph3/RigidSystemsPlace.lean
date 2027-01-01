import ErdosGraph3.RigidSystemsGraph

/-!
# Testing arbitrary placements in the reconstructed graph

Ramsey forcing on a finite subset gives a placement
in one of the colours. If the target contains an n-clique,
its image must be the entire set of newly added vertices.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear
open scoped Classical

variable {V W : Type} {C : SimpleGraph W} {G : SimpleGraph V}
  {n d k t : ℕ} {A B : Finset V} {S T X Y Z D P Q : Finset W}
  {v w : W} {x y r : V} {F : Fin n → Finset W}

variable {J : Finset (W ⊕ Fin n)}

open Bounds87 Three
variable [Fintype V]

theorem land (C : SimpleGraph W) (S : Finset W)
    (z : diagonalGraphRamsey G ≤ #S) :
    Lands G univ C S ∨ Lands G univ Cᶜ S := by
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (diagonalGraphRamsey G)) ≤ Fintype.card S by simpa)
  let f : Fin (diagonalGraphRamsey G) ↪ W := q.trans (Function.Embedding.subtype _)
  rcases hits G G (C.comap f) with ⟨⟨g⟩⟩|⟨⟨g⟩⟩
  · exact Or.inl ⟨fun x => f (g.toHom x),fun x _ => (q (g.toHom x)).property,
      fun _ _ _ _ t => g.injective (f.injective t),fun _ _ _ _ u => g.toHom.map_rel' u⟩
  refine Or.inr ⟨fun x => f (g.toHom x),fun x _ => (q (g.toHom x)).property,
    fun _ _ _ _ t => g.injective (f.injective t),fun _ _ _ _ u => ?_⟩
  have t := g.toHom.map_rel' u
  exact ⟨f.injective.ne t.1,t.2⟩

lemma clique_image [DecidableEq W] {e : V → W} (w : Places G univ C S e) (c : G.IsNClique n A) :
    A.image e ⊆ S ∧ C.IsClique (↑(A.image e) : Set W) ∧ #(A.image e) = n := by
  refine ⟨?_,?_,?_⟩
  · intro y j
    obtain ⟨x,_,rfl⟩ := mem_image.mp j
    exact w.maps x (mem_univ x)
  · intro x j y k g
    obtain ⟨u,i,rfl⟩ := mem_image.mp j
    obtain ⟨v,t,rfl⟩ := mem_image.mp k
    exact w.edges u (mem_univ _) v (mem_univ _) (c.isClique i t (fun l => g (congrArg e l)))
  rw [card_image_of_injOn (fun _ _ _ _ => w.inj (mem_univ _) (mem_univ _)),c.card_eq]

theorem Family.location (h : Family C T n d F) (p : 3 ≤ n) (q : d ≤ n-2)
    (c : G.IsNClique n A) {e : V → W ⊕ Fin n}
    (w : Places G univ (assemble C F) (T.disjSum univ) e) :
    (∀ x ∈ A, ∃ i, e x = Sum.inr i) ∧
    (∀ x ∉ A, ∃ v ∈ T, e x = Sum.inl v) := by
  obtain ⟨i,k,m⟩ := clique_image w c
  obtain ⟨l,r⟩ := h.red p q i k m
  constructor
  · intro x j
    cases t : e x with
    | inr z => exact ⟨z,rfl⟩
    | inl v =>
      have u : v ∈ (A.image e).toLeft := mem_toLeft.mpr (mem_image.mpr ⟨x,j,t⟩)
      rw [l] at u
      exact (notMem_empty _ u).elim
  intro x j
  cases t : e x with
  | inl v => exact ⟨v,inl_mem_disjSum.mp (t ▸ w.maps x (mem_univ _)),rfl⟩
  | inr z =>
    obtain ⟨y,f,g⟩ := mem_image.mp (mem_toRight.mp (show z ∈ (A.image e).toRight by rw [r];exact mem_univ _))
    exact (j ((w.inj (mem_univ _) (mem_univ _) (g.trans t.symm)) ▸ f)).elim

#print axioms land
#print axioms clique_image
#print axioms Family.location
end Bounds545.Rigid
