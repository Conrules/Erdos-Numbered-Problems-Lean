import ErdosGraph3.InducedCoverSides

/-!
# When the two unmatched vertices are adjacent

Neighbours of the two unmatched vertices are paired across their
respective sets, so the residual graph consists of an edge and two
paths of length three between its endpoints.
-/

noncomputable section
namespace Bounds614.Packing
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (star_card handshake to_pair)
open Bounds667.Growth (Floor)

open Bounds614.Metric

variable {U W R' : Finset V} {u v : V}

open Six

open Squares (Face Link List4)

def Front (G : SimpleGraph V) (u v : V) (p : Fin 4 → V) : Prop :=
  G.Adj u (p 0) ∧ G.Adj v (p 1) ∧ G.Adj u (p 2) ∧ G.Adj v (p 3) ∧ G.Adj (p 2) (p 3) ∧
    ((G.Adj u v ∧ G.Adj (p 0) (p 1)) ∨ (G.Adj u (p 1) ∧ G.Adj v (p 0)))

lemma list_pairs {x y z w : V} (d : Disjoint A B) (j : A ∪ B ⊆ T)
    (a : x ∈ A) (b : z ∈ A) (c : y ∈ B) (e : w ∈ B) (s : x ≠ z) (t : y ≠ w) :
    List4 T ![x,y,z,w] := by
  have f : x ≠ y := fun h => Finset.disjoint_left.mp d a (h.symm ▸ c)
  have g : x ≠ w := fun h => Finset.disjoint_left.mp d a (h.symm ▸ e)
  have l : z ≠ y := fun h => Finset.disjoint_left.mp d b (h.symm ▸ c)
  have m : z ≠ w := fun h => Finset.disjoint_left.mp d b (h.symm ▸ e)
  constructor
  · intro i k
    fin_cases i <;> fin_cases k <;>
      simp [s,s.symm,t,t.symm,f,f.symm,g,g.symm,l,l.symm,m,m.symm]
  have h := j (mem_union_left _ a)
  have i := j (mem_union_left _ b)
  have k := j (mem_union_right _ c)
  have o := j (mem_union_right _ e)
  intro n
  fin_cases n <;> simp [h,i,k,o]

lemma front_adj (g : Ten G S) (b : B ⊆ S) (r : Rest G B T u v)
    (e : G.Adj u v) : ∃ p, List4 T p ∧ Front G u v p := by
  obtain ⟨d,w⟩ := split_contact g b r e
  have p : #(near G T u) = 2 := by rw [r.contacts.1,if_pos e]
  have q : #(near G T v) = 2 := by rw [r.contacts.2,if_pos e]
  have h (x) (i : x ∈ T) : deg G (near G T u) x + deg G (near G T v) x = 1 := by
    rw [←apart G d,w]
    have t := r.eqn x
    rw [r.on_set _ i] at t
    have l : ¬(G.Adj u x ∧ G.Adj v x) :=
      fun a => Finset.disjoint_left.mp d (mem_near.mpr ⟨i,a.1⟩) (mem_near.mpr ⟨i,a.2⟩)
    have f : G.Adj u x ∨ G.Adj v x := by
      have y : x ∈ near G T u ∪ near G T v := by rwa [w]
      exact (mem_union.mp y).imp (fun j => (mem_near.mp j).2) (fun j => (mem_near.mp j).2)
    split_ifs at t <;> first | omega | tauto
  have a (x) (i : x ∈ near G T u) : deg G (near G T v) x = 1 := by
    have z := h _ (mem_near.mp i).1
    rwa [empty_inside g (r.sub.trans b) (b r.left_mem) i,zero_add] at z
  have c (x) (i : x ∈ near G T v) : deg G (near G T u) x = 1 := by
    have z := h _ (mem_near.mp i).1
    rwa [empty_inside g (r.sub.trans b) (b r.right_mem) i,add_zero] at z
  obtain ⟨f,l⟩ := match_sets a c (p.trans q.symm)
  obtain ⟨x,i,y,j,n⟩ := one_lt_card.mp (show 1 < #(near G T u) by omega)
  have s := l.target _ i
  have t := l.target _ j
  exact ⟨_,list_pairs d w.le i j s t n (fun m => n (l.inj i j m)),
    (mem_near.mp i).2,(mem_near.mp s).2,(mem_near.mp j).2,(mem_near.mp t).2,
    l.join _ j,Or.inl ⟨e,l.join _ i⟩⟩

#print axioms list_pairs
#print axioms front_adj
end Bounds614.Packing
