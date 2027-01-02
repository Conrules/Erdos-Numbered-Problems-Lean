import ErdosGraph3.InducedCyclesAnchors

/-!
# Long circuits after contraction

A circuit can touch at most two vertices in the central set after lifting.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Bounds544.Shearer (deg)
open RamseyGaps.Trace (near mem_near)

lemma Circuit.volume (h : Circuit F) (p : Pairs F) (z : V) :
    weight z F = 2*#((nodes F).erase z) := by
  have w := count_weight z F
  have := h.size p
  by_cases i : z ∈ nodes F
  · have := h.2 _ i
    have := card_erase_add_one i
    omega
  rw [erase_eq_of_notMem i]
  rw [off i] at w
  omega

theorem long_contracted (g : Shape G A B k) (z : V) :
    Long z (edges (contract G A z) (insert z B)) k := by
  intro F i e h
  have p := (Pairs.graph _ _).sub i
  obtain ⟨J,u,d⟩ := h.circuit p e
  apply le_trans _ (weight_le _ u)
  rw [d.volume (p.sub u)]
  let Y := (nodes J).erase z
  have j : Y ⊆ B := by
    intro x t
    obtain ⟨r,b⟩ := mem_erase.mp t
    exact (mem_insert.mp (graph_nodes _ _ (nodes_sub (u.trans i) b))).resolve_left r
  have a : Y.Nonempty := by
    have := min_nodes (p.sub u) d.1
    have := card_le_card (show nodes J ⊆ insert z Y from fun x r =>
      mem_insert.mpr (or_iff_not_imp_left.mpr (fun l => mem_erase.mpr ⟨l,r⟩)))
    have := card_insert_le z Y
    exact card_pos.mp (by omega)
  obtain ⟨X,l,c,b,q⟩ := anchors (u.trans i) d
  refine Nat.mul_le_mul_left 2 (g.long l c j a ?_ b)
  intro x t
  rw [apart _ (g.disj.mono l j)]
  rcases exterior_degree (u.trans i) t (d.2 _ (mem_erase.mp t).2) with r|⟨r,s⟩
  · exact le_add_left r
  have := q x (mem_filter.mpr ⟨t,s⟩)
  exact Nat.add_le_add this r

#print axioms Circuit.volume
#print axioms long_contracted
end Bounds614.Cycles
