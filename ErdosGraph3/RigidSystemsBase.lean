import ErdosGraph3.RigidForkCritical

/-!
# Clique transversals with bounded multiplicity

The index set has n elements and equal sets may repeat.
Each vertex lies in at most d of the indexed transversals.
The only colouring required in the definition lives on the
outside set T.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear
open scoped Classical

variable {V W : Type} {C : SimpleGraph W} {G : SimpleGraph V}
  {n d k t : ℕ} {A B : Finset V} {S T X Y Z D P Q : Finset W}
  {v w : W} {x y r : V} {F : Fin n → Finset W}

def incidence (F : Fin n → Finset W) (v : W) :=
  univ.filter fun i => v ∈ F i

structure Family (C : SimpleGraph W) (T : Finset W) (n d : ℕ)
    (F : Fin n → Finset W) : Prop where
  size : #T + n = RamseyGaps.diag n
  base : Avoid C T (n-1) (n-1)
  sets : ∀ i, Transversal C T n (F i)
  count : ∀ v ∈ T, #(incidence F v) ≤ d

def ExistsFamily (n d : ℕ) : Prop :=
  ∃ (W : Type) (C : SimpleGraph W) (T : Finset W) (F : Fin n → Finset W),
    Family C T n d F

theorem State.family (h : State C S n) :
    ∃ F, Family C (S \ low C S n) n (n-2) F := by
  let X := low C S n
  let e : Fin n ≃ X := (Fintype.equivFinOfCardEq
    (show Fintype.card X = n by rw [Fintype.card_coe];exact h.exact_card)).symm
  let f : Fin n ↪ W := e.toEmbedding.trans (Function.Embedding.subtype _)
  let F (i : Fin n) := Ear.pool C S X (f i)
  have m (i : Fin n) : f i ∈ X := (e i).property
  have j : X ⊆ S := filter_subset _ _
  refine ⟨F,?_,⟨h.rest,h.blue.restrict sdiff_subset⟩,
    fun i => h.transversal (m i),?_⟩
  · have b := card_sdiff_add_card_eq_card j
    have t : #X = n := h.exact_card
    rw [← h.exact_order]
    exact (show #(S \ X)+n = #S by omega)
  intro v r
  rw [← card_map (f := f)]
  refine (card_le_card ?_).trans (h.few r)
  intro y i
  obtain ⟨a,b,rfl⟩ := mem_map.mp i
  exact mem_near.mpr ⟨m a,(Ear.mem_pool.mp (mem_filter.mp b).2).2.symm⟩

theorem State.exists_family (h : State C S n) : ExistsFamily n (n-2) := by
  obtain ⟨F,u⟩ := h.family
  exact ⟨W,C,_,F,u⟩

#print axioms State.family
#print axioms State.exists_family
end Bounds545.Rigid
