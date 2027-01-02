import ErdosGraph3.InducedCoverApply

/-!
# Common neighbours and squares

Two common neighbours give a square. Three would give identical
neighbourhoods, which were excluded by the preceding reduction.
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

def Square (G : SimpleGraph V) (S : Finset V) : Prop := ∃ A ⊆ S, Face G A

lemma triangle_absent (g : Ten G S) (v : T ⊆ S) (i : x ∈ T)
    (a : ∀ y ∈ T.erase x, G.Adj x y) : #(edges G (T.erase x)) = 0 := by
  by_contra! h
  obtain ⟨_,b⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨y,c,z,d,j,_⟩ := edge_rep b
  exact g.non_triangle (v i) (v (mem_erase.mp c).2) (v (mem_erase.mp d).2) (a _ c) (a _ d) j

lemma four_verts (g : Ten G S) (v : T ⊆ S) (b : #T = 4) (t : 4 ≤ #(edges G T)) :
    Face G T := by
  have r (x) (i : x ∈ T) : deg G T x ≤ 2 := by
    by_contra! l
    have a : near G T x = T.erase x :=
      eq_of_subset_of_card_le (fun _ j => mem_erase.mpr
        ⟨(mem_near.mp j).2.ne.symm,(mem_near.mp j).1⟩) (by
          rw [card_erase_of_mem i,b]; exact l)
    have e := triangle_absent g v i (fun y j => (mem_near.mp (show y ∈ near G T x by rwa [a])).2)
    have o := mono G v x
    rw [g.deg3 _ (v i)] at o
    have := Bounds667.remove G i
    omega
  refine ⟨b,(sum_eq_sum_iff_of_le r).mp (le_antisymm (sum_le_sum r) ?_)⟩
  rw [handshake,sum_const,smul_eq_mul,b]
  omega

lemma shared (g : Ten G S) (n : ¬Square G S)
    (i : x ∈ S) (j : y ∈ S) (p : x ≠ y)
    (u : T ⊆ near G S x) (v : T ⊆ near G S y) : #T ≤ 1 := by
  by_contra! w
  obtain ⟨U,e,b⟩ := exists_subset_card_eq (show 2 ≤ #T from w)
  have a : U ⊆ S := e.trans (u.trans (filter_subset _ _))
  have d : Disjoint U {x,y} := by
    apply Finset.disjoint_left.mpr
    intro z l h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact (mem_near.mp (u (e l))).2.ne rfl
    exact (mem_near.mp (v (e l))).2.ne rfl
  have f := contained (G:=G) (Subset.refl U) (fun _ l => (mem_near.mp (u (e l))).2)
  have h := contained (G:=G) (Subset.refl U) (fun _ l => (mem_near.mp (v (e l))).2)
  have m := union_subset a (insert_subset i (singleton_subset_iff.mpr j))
  refine n ⟨_,m,four_verts g m ?_ ?_⟩
  · rw [card_union_of_disjoint d,b,card_pair p]
  rw [across _ d,sum_pair p]
  omega

lemma twin_test (g : Ten G S) (i : x ∈ S) (j : y ∈ S)
    (c : #T = 3) (u : T ⊆ near G S x) (v : T ⊆ near G S y) : x = y :=
  g.twins i j ((eq_of_subset_of_card_le u (by rw [c]; exact (g.deg3 _ i).le)).symm.trans
    (eq_of_subset_of_card_le v (by rw [c]; exact (g.deg3 _ j).le)))

#print axioms four_verts
#print axioms shared
#print axioms twin_test
end Bounds614.Packing
