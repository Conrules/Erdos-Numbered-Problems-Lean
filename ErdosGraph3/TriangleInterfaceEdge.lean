import ErdosGraph3.TriangleInterfaceCross

/-!
# A five-vertex restriction around an old edge

An old edge and one missed vertex restrict the two new
cells and this vertex to a graph with no triangle in
either colour.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {X A B D I J M : Finset V} {Y P Q T U : Finset W}
  {a b c d e x y z i j k : V} {u v w r s : W} {F : Finset V → Finset W}

lemma apart (p : Limited H Y 2) (a : w ∈ Y) (b : u ∈ Y) (c : v ∈ Y)
    (s : H.Adj w u) (t : H.Adj w v) : ¬H.Adj u v := fun e =>
  ((Shearer.independent p a) (mem_near.mpr ⟨b,s⟩) (mem_near.mpr ⟨c,t⟩) e.ne).2 e

lemma opp (p : Limited Hᶜ P 2) (a : w ∈ P) (b : u ∈ P) (c : v ∈ P)
    (s : Hᶜ.Adj w u) (t : Hᶜ.Adj w v) (e : u ≠ v) : H.Adj u v := by
  have z := (Shearer.independent p a) (mem_near.mpr ⟨b,s⟩) (mem_near.mpr ⟨c,t⟩) e
  rwa [compl_compl] at z

variable (h : Rule G X H Y F)
include h

theorem Rule.edge (p : a ∈ doubles F X) (q : b ∈ doubles F X) (e : G.Adj a b)
    (t : Hidden G X F B w) (i : w ∈ Y) (u : a ∉ B) (v : b ∉ B) :
    Limited Hᶜ (insert w (cell F a ∪ cell F b)) 2 := by
  have l : ({a,b} : Finset V) ⊆ X :=
    insert_subset (original p) (singleton_subset_iff.mpr (original q))
  have f : G.IsClique (↑({a,b} : Finset V) : Set V) := by
    simp only [coe_insert,coe_singleton,SimpleGraph.isClique_pair]
    exact fun _ => e
  have k : Disjoint B ({a,b} : Finset V) := by
    rw [disjoint_right]
    intro x j
    rcases mem_insert.mp j with rfl|m
    · exact u
    rw [mem_singleton] at m
    exact m.symm ▸ v
  have z := h.restrict (insert_subset i (h.all l)) (h.hidden_add t l k) (dual_one f)
  simpa using z

#print axioms apart
#print axioms opp
#print axioms Rule.edge
end Bounds544.Interface
