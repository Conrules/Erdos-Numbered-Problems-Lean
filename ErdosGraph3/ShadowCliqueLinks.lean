import ErdosGraph3.ShadowCliqueForm

/-!
# Partitioning a neighbourhood into link blocks

The vertices of each incident hyperedge other than the
root form one block of size r−1. Every neighbour occurs
exactly once.
-/

noncomputable section
namespace Bounds1178.Cliques
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks Bounds1178.Rows
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : Finset (Finset V)} {e f : Finset V} {h n : ℕ} {i x y : V}
  {W : V → V → ℝ} {s b δ ε : ℝ}

def links (H : Finset (Finset V)) (i : V) := H.filter (fun e => i ∈ e)

def part (i : V) (e : Finset V) := e.erase i

def nbd (G : SimpleGraph V) (i : V) : Finset V := univ.filter (G.Adj i)

@[simp] lemma mem_nbd : x ∈ nbd G i ↔ G.Adj i x := by simp [nbd]

lemma nbd_mass (G : SimpleGraph V) (i : V) : Energy.mass (nbd G i) = deg G i := by
  simp [Energy.mass,deg,nbd,unitAt]

omit [Fintype V] in
lemma part_size (a : Shape H h) (p : e ∈ links H i) :
    Energy.mass (part i e) = side h := by
  obtain ⟨t,r⟩ := mem_filter.mp p
  have m := card_erase_add_one r
  rw [a.size t] at m
  unfold Energy.mass part side
  exact_mod_cast (show #(e.erase i) = h+1 by omega)

omit [Fintype V] in
lemma disjoint_parts (a : Shape H h) (k : Linear H h) (i : V) :
    (links H i : Set (Finset V)).PairwiseDisjoint (part i) := by
  intro e p f q d
  obtain ⟨t,u⟩ := mem_filter.mp p
  obtain ⟨r,s⟩ := mem_filter.mp q
  refine disjoint_left.mpr fun x l m => ?_
  exact d (k.unique a t r (mem_erase.mp l).2 u (mem_erase.mp m).2 s (mem_erase.mp l).1)

lemma pieces (H : Finset (Finset V)) (i : V) :
    nbd (graph H) i = (links H i).biUnion (part i) := by
  ext x
  rw [mem_nbd]
  constructor
  · rintro ⟨d,e,p,u,v⟩
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨p,u⟩,mem_erase.mpr ⟨d.symm,v⟩⟩
  · intro t
    obtain ⟨e,m,n⟩ := mem_biUnion.mp t
    obtain ⟨p,u⟩ := mem_filter.mp m
    obtain ⟨d,v⟩ := mem_erase.mp n
    exact ⟨d.symm,e,p,u,v⟩

lemma degree_links (a : Shape H h) (k : Linear H h) (i : V) :
    deg (graph H) i = side h * Energy.mass (links H i) := by
  rw [← nbd_mass,pieces,Energy.mass,card_biUnion (disjoint_parts a k i),Nat.cast_sum]
  rw [sum_congr rfl (fun _ p => part_size a p)]
  simp [Energy.mass,mul_comm]

#print axioms part_size
#print axioms disjoint_parts
#print axioms pieces
#print axioms degree_links
end Bounds1178.Cliques
