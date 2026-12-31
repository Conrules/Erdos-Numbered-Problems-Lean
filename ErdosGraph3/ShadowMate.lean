import ErdosGraph3.ShadowBase

/-!
# The shadow and its completion colours

In a linear triple system the completing vertex defines
a proper edge-colouring. Around each vertex, completion
is an involution without fixed points.
-/

noncomputable section
namespace Bounds1178
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)}
  {e f g j S : Finset V} {x y z u v w i a b c d : V} {n : ℕ}

structure Tr (H : Finset (Finset V)) (x y z : V) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  mem : {x,y,z} ∈ H

lemma Tr.swap (p : Tr H x y z) : Tr H y x z :=
  ⟨p.xy.symm,p.yz,p.xz,by rw [insert_comm]; exact p.mem⟩

lemma Tr.turn (p : Tr H x y z) : Tr H x z y :=
  ⟨p.xz,p.xy,p.yz.symm,by rw [pair_comm z y]; exact p.mem⟩

lemma Tr.unique (p : Tr H x y z) (q : Tr H x y w) (k : Linear H) : z = w := by
  have eq := k p.mem q.mem ((card_le_card
    (show ({x,y,z} : Finset V) ∪ {x,y,w} ⊆ {x,y,z,w} by
      intro a ha; simp only [mem_union,mem_insert,mem_singleton] at *; tauto)).trans
      card_le_four)
  have m : z ∈ ({x,y,w} : Finset V) := eq ▸ by simp
  simpa [p.xz.symm,p.yz.symm] using m

def graph (H : Finset (Finset V)) : SimpleGraph V where
  Adj x y := ∃ z, Tr H x y z
  symm := ⟨by rintro _ _ ⟨z,p⟩; exact ⟨z,p.swap⟩⟩
  loopless := ⟨fun _ h => by obtain ⟨_,p⟩ := h; exact p.xy rfl⟩

lemma Tr.edge (p : Tr H x y z) : (graph H).Adj x y := ⟨_,p⟩

def mate (H : Finset (Finset V)) (x y : V) :=
  if h : ∃ z, Tr H x y z then h.choose else x

lemma covered (p : (graph H).Adj x y) : Tr H x y (mate H x y) := by
  change ∃ z, Tr H x y z at p
  rw [mate,dif_pos p]
  exact p.choose_spec

lemma Tr.mate_eq (p : Tr H x y z) (k : Linear H) : mate H x y = z :=
  (covered p.edge).unique p k

lemma mate_symm (k : Linear H) (p : (graph H).Adj x y) :
    mate H x y = mate H y x := (covered p).unique (covered p.symm).swap k

lemma mate_mate (k : Linear H) (p : (graph H).Adj x y) :
    mate H x (mate H x y) = y := (covered p).turn.mate_eq k

lemma proper (k : Linear H) : Proper (graph H) (mate H) := by
  intro x y z p q t
  exact (mate_mate k p).symm.trans (by rw [t,mate_mate k q])

#print axioms Tr.unique
#print axioms mate_symm
#print axioms mate_mate
#print axioms proper
end Bounds1178
