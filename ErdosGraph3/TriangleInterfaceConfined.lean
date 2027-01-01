import ErdosGraph3.TriangleInterfaceCells

/-!
# Restricting which labels can be recovered

When all possible recovered labels lie in A, an independent
set can grow by at most one compared with the old graph on A.
With no recoverable label the new vertices form a clique.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {X A B D I J M : Finset V} {Y P Q T U : Finset W}
  {m n : ℕ} {a b c d e x y z i j k : V} {u v w r s : W} {F : Finset V → Finset W}

def Confined (G : SimpleGraph V) (X : Finset V) (F : Finset V → Finset W)
    (P : Finset W) (A : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ X → Secured G X F P x → x ∈ A

lemma Secured.mono (p : Secured G X F P x) (t : P ⊆ T) : Secured G X F T x := by
  intro A a j
  obtain ⟨v,b,c⟩ := p A a j
  exact ⟨v,b,t c⟩

variable (h : Rule G X H Y F)
include h

lemma Rule.identify (a : x ∈ X) (b : y ∈ X) (m : u ∈ cell F x) (l : u ∈ cell F y) :
    x = y :=
  mem_singleton.mp (h.cell_sep a (one _ b) m l)

lemma Rule.indexed (p : A ⊆ X) : Confined G X F (A.biUnion (cell F)) A := by
  intro x i t
  obtain ⟨v,b,j⟩ := t _ (one _ i) (mem_singleton_self _)
  obtain ⟨y,l,k⟩ := mem_biUnion.mp j
  rwa [h.identify i (p l) b k]

lemma Rule.all (p : A ⊆ X) : A.biUnion (cell F) ⊆ Y :=
  biUnion_subset.mpr fun _ t => h.cell_sub (p t)

theorem Rule.restrict (t : P ⊆ Y) (b : Confined G X F P A) (l : Limited Gᶜ A m) :
    Limited Hᶜ P (m+1) := by
  intro T i g
  obtain ⟨I,j,r,q,w⟩ := h.project (i.trans t) g
  exact q.trans (Nat.add_le_add_right (l (fun x a => b (j a) ((w x a).mono i)) r) _)

theorem Rule.empty (t : P ⊆ Y) (b : Confined G X F P ∅) : #P ≤ 2 := by
  have l : Limited Hᶜ P 1 := h.restrict t b
    (show Limited Gᶜ ∅ 0 from fun T i _ => by rw [subset_empty.mp i];simp)
  apply h.fresh t
  intro u i v j e
  by_contra p
  have r := l (insert_subset i (singleton_subset_iff.mpr j))
    (show Hᶜ.IsClique (↑({u,v} : Finset W) : Set W) by
      simp only [coe_insert,coe_singleton,SimpleGraph.isClique_pair]
      exact fun _ => ⟨e,p⟩)
  rw [card_pair e] at r
  omega

theorem Rule.free_size : #(free F X Y) ≤ 2 := by
  refine h.empty sdiff_subset ?_
  intro x i t
  obtain ⟨v,b,u⟩ := t _ (one _ i) (mem_singleton_self _)
  exact ((mem_sdiff.mp u).2 (mem_biUnion.mpr ⟨x,i,b⟩)).elim

#print axioms Rule.indexed
#print axioms Rule.all
#print axioms Rule.restrict
#print axioms Rule.empty
#print axioms Rule.free_size
end Bounds544.Interface
