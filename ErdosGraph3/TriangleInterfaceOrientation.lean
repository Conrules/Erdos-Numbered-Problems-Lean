import ErdosGraph3.TriangleInterfaceOutside

/-!
# Orienting the nonedges of the doubled labels

Give each old edge both directions. For a nonedge choose an
endpoint whose cell is not contained in the assigned pair
contact and orient the pair from that endpoint.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {X A B D I J M : Finset V} {Y P Q T U : Finset W}
  {a b c d e x y z i j k : V} {u v w r s : W} {F : Finset V → Finset W}

def chosen (F : Finset V → Finset W) (A : Finset V) (x : V) : Prop :=
  if h : ∃ z, Fails F A z then x = h.choose else False

def points (G : SimpleGraph V) (F : Finset V → Finset W) (a b : V) :=
  a ≠ b ∧ (G.Adj a b ∨ chosen F {a,b} a)

lemma chosen_unique (p : chosen F A x) (q : chosen F A y) : x = y := by
  unfold chosen at p q
  split at p <;> rename_i h
  · exact p.trans (by rw [dif_pos h] at q;exact q.symm)
  exact p.elim

lemma both (p : points G F x y) (q : points G F y x) : G.Adj x y := by
  rcases p.2 with i|i
  · exact i
  rcases q.2 with j|j
  · exact j.symm
  rw [pair_comm] at j
  exact (p.1 (chosen_unique i j)).elim

variable (h : Rule G X H Y F)
include h

lemma Rule.failed (p : x ∈ doubles F X) (q : y ∈ doubles F X) (e : x ≠ y) (a : ¬G.Adj x y) :
    ∃ z, Fails F {x,y} z := by
  have l : ({x,y} : Finset V) ⊆ doubles F X := insert_subset p (singleton_subset_iff.mpr q)
  have v := h.packed l
  rw [card_pair e] at v
  have z := h.pair_limit (original p) (original q) a
  obtain ⟨w,i,j⟩ := not_subset.mp (show ¬({x,y} : Finset V).biUnion (cell F) ⊆ F {x,y}
    from fun t => by have := card_le_card t;omega)
  obtain ⟨r,b,c⟩ := mem_biUnion.mp i
  exact ⟨r,b,w,c,j⟩

lemma Rule.reverse (p : x ∈ doubles F X) (q : y ∈ doubles F X) (e : x ≠ y)
    (v : ¬points G F x y) :
    points G F y x ∧ Gᶜ.Adj x y ∧ Fails F {x,y} y := by
  have b : ¬G.Adj x y := fun i => v ⟨e,Or.inl i⟩
  have u := h.failed p q e b
  have l : u.choose = y := by
    have i := u.choose_spec.1
    simp only [mem_insert,mem_singleton] at i
    exact i.resolve_left (fun r => v ⟨e,Or.inr (by rw [chosen,dif_pos u];exact r.symm)⟩)
  refine ⟨⟨e.symm,Or.inr ?_⟩,⟨e,b⟩,(congrArg (Fails F {x,y}) l).mp u.choose_spec⟩
  rw [pair_comm,chosen,dif_pos u]
  exact l.symm

#print axioms chosen_unique
#print axioms both
#print axioms Rule.failed
#print axioms Rule.reverse
end Bounds544.Interface
