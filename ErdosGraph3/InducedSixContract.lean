import ErdosGraph3.InducedSixCarry

/-!
# The length constraint survives the split

Every nonempty even edge set using the new vertex contracts to
a dense family in the original graph with the same total length.
-/

noncomputable section
namespace Bounds614.Six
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

theorem move_lower (p : Pairs (H ∪ spokes x T))
    (l : Lower w (H ∪ spokes x T) k)
    (d : Disjoint H (spokes x T)) (b : y ∉ nodes H) (q : y ∉ insert x T) :
    Lower (carry w x y) (H ∪ spokes y (insert x T)) k := by
  have h := pair_union (p.sub (show H ⊆ H ∪ spokes x T from subset_union_left)) (spoke_pairs q)
  intro E a
  by_cases z : y ∈ nodes E
  · obtain ⟨J,U,rfl,r,t,v⟩ := star_split (h.sub a.sub) y
    obtain ⟨g,i⟩ := star_mono a.sub r b
    have e : U.erase x ⊆ T := by
      intro u j
      exact (mem_insert.mp (i (mem_erase.mp j).2)).resolve_left (mem_erase.mp j).1
    have f := spokes_mono x e
    have s : 2 ≤ #U := by
      obtain ⟨a',j⟩ := a.even y
      have u := Cycles.pos.mpr z
      omega
    have j : y ∉ insert x U := fun m => q (insert_subset (mem_insert_self x T) i m)
    rw [new_mass w r j (d.mono g f)]
    exact l.dense p (union_subset_union g f)
      (contract_dense (d.mono g f) r t s (a.even.dense (h.sub a.sub) a.active))
  have u : E ⊆ H := fun _ i => (mem_union.mp (a.sub i)).resolve_right
    (fun j => z (in_nodes i (contact j)))
  rw [old w _ z]
  exact l ⟨u.trans subset_union_left,a.even,a.active⟩

lemma new_counts (d : Disjoint H (spokes x T)) (q : x ∉ T)
    (c : #T = 2) (b : y ∉ nodes H) (u : y ∉ insert x T) :
    #(H ∪ spokes y (insert x T)) = #(H ∪ spokes x T)+1 ∧
    #(nodes (H ∪ spokes y (insert x T))) = #(nodes (H ∪ spokes x T))+1 := by
  obtain ⟨j,g⟩ := star_count b u (insert_nonempty _ _)
  rw [card_union_of_disjoint d,spoke_card]
  rw [j,g,nodes_join,spoke_nodes x (card_pos.mp (by omega)),card_insert_of_notMem q]
  omega

#print axioms move_lower
#print axioms new_counts
end Bounds614.Six
