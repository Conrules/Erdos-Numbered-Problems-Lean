import ErdosGraph3.InducedPairsExpand

/-!
# Small supported sets with no adjacent unmarked weak vertices

The two routes to short cycles now use the doubled radius.
The initial vertex may itself be weak.
-/

noncomputable section
namespace Bounds614.Series
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds667.Growth (branch branch_head branch_sub branch_tail branch_step assemble fan_size)
variable {o : V} {W R : Finset V}
open Bounds614.Balls (region zone reaches zone_sub full_degree advance route
  fill unchanged join_back users use_iff light)

theorem side (f : Floor G S 2) (g : Separated G S W)
    (i : o ∈ S) (a : y ∈ S) (e : G.Adj o y) (n : #S < 2^r) :
    ∃ D ⊆ S, y ∈ D ∧ #D ≤ 3*(2*(r+#W)) ∧ Sees G D (insert o D) := by
  have s := short f g i a e n
  unfold Sparse at s
  push Not at s
  obtain ⟨A,b,c,d,p⟩ := s
  obtain ⟨X,j,u,l⟩ := cycle_set c p
  have w := floor_size l u
  obtain ⟨z,v,h⟩ := not_subset.mp (show ¬X ⊆ {o} from by
    intro r
    have q := card_le_card r
    rw [card_singleton] at q
    omega)
  have t := (mem_insert.mp (b (j v))).resolve_left (fun r => h (mem_singleton.mpr r))
  obtain ⟨T,q,m,k',y',_,t'⟩ := route e t
  have B := zone_sub i (mem_erase.mpr ⟨e.ne',a⟩) G (2*(r+#W))
  refine ⟨T ∪ X,union_subset (q.trans ((subset_insert o _).trans B))
    ((j.trans b).trans B),mem_union_left _ m,?_,?_⟩
  · have := card_union_add_card_inter T X
    have := card_le_card j
    have := card_pos.mpr (show (T ∩ X).Nonempty from ⟨z,mem_inter.mpr ⟨k',v⟩⟩)
    omega
  intro x r'
  by_cases j' : x ∈ X
  · exact (l x j').trans (mono G (subset_union_right.trans (subset_insert _ _)) x)
  have h' := (mem_union.mp r').resolve_right j'
  exact (t' x (mem_erase.mpr ⟨fun r => j' (r ▸ v),h'⟩)).trans
    (mono G (insert_subset_insert o subset_union_left) x)

/-- A logarithmic bound for a two-core through an arbitrary vertex,
with a linear surcharge for the marked vertices. -/
theorem support (f : Floor G S 2) (g : Separated G S W)
    (n : #S < 2^r) (i : o ∈ S) :
    ∃ T ⊆ S, o ∈ T ∧ #T ≤ 12*(r+#W)+1 ∧ Sees G T T := by
  obtain ⟨y,a,z,b,h⟩ := one_lt_card.mp (show 1 < #(near G S o) from f o i)
  obtain ⟨u,e⟩ := mem_near.mp a
  obtain ⟨v,t⟩ := mem_near.mp b
  obtain ⟨A,j,l,p,q⟩ := side f g i u e n
  obtain ⟨B,d,w,c,s⟩ := side f g i v t n
  refine ⟨insert o (A ∪ B),insert_subset i (union_subset j d),mem_insert_self _ _,?_,?_⟩
  · have := card_insert_le o (A ∪ B)
    have := card_union_le A B
    omega
  intro x r'
  rcases mem_insert.mp r' with rfl|r'
  · exact one_lt_card.mpr ⟨y,mem_near.mpr ⟨mem_insert_of_mem (mem_union_left _ l),e⟩,
      z,mem_near.mpr ⟨mem_insert_of_mem (mem_union_right _ w),t⟩,h⟩
  exact ((q.mono (Subset.refl _) (insert_subset_insert o subset_union_left)).union
    (s.mono (Subset.refl _) (insert_subset_insert o subset_union_right))) x r'


#print axioms side
#print axioms support
end Bounds614.Series
