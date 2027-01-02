import ErdosGraph3.InducedPairsStart
import ErdosGraph3.InducedPairsExtend
import ErdosGraph3.InducedPairsOmit

/-!
# Exact adjustment with two-step growth

All vertices of degree two left outside the starting set
are separated. The extension step thus remains logarithmic.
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

theorem adjust {Y : Finset V} (g₀ : Floor G D 2) (a : Disjoint X D) (b : 12*r+1 ≤ #X) (h : t ≤ #D+#X)
    (n : #D < 2^r) (p : Y ⊆ D) (u : 4 ≤ #Y) (e : #Y ≤ t)
    (f : Sees G Y Y) (q : Sees G X Y) (s : Separated G D Y) :
    ∃ T ⊆ D ∪ X, #T = t ∧ Floor G T 2 := by
  by_cases l : t ≤ #Y+#X
  · obtain ⟨A,m,v⟩ := exists_subset_card_eq (s:=X) (show t-#Y ≤ #X by omega)
    have d := (a.mono m p).symm
    refine ⟨Y ∪ A,union_subset_union p m,?_,?_⟩
    · rw [card_union_of_disjoint d,v]
      omega
    exact (f.union (q.mono m (Subset.refl _))).mono (Subset.refl _) subset_union_left
  obtain ⟨Z,i,j,k,w,g⟩ := extend g₀ p u s f n (by omega)
  exact adjust g₀ a b h n i (by omega) (by omega) g (q.mono (Subset.refl _) j)
    (fun x c v y d z => s x c (fun r' => v (j r')) y d (fun r' => z (j r')))
termination_by t-#Y
decreasing_by omega

theorem exact_order (a : X ⊆ C) (b : 12*r+1 ≤ #X) (h : t ≤ #C)
    (n : #C < 2^r) (p : #X+4 ≤ #C) (f : Sees G C (C \ X))
    (g : Separated G (C \ X) W) (u : (2*#X+#W+4)*(12*(r+#W)+1) ≤ t) :
    ∃ T ⊆ C, #T = t ∧ Floor G T 2 := by
  have v := card_sdiff_add_card_eq_card a
  have d := (card_le_card (sdiff_subset : C \ X ⊆ C)).trans_lt n
  obtain ⟨Y,i,l,e,w,q,s⟩ := start (W:=W) (r:=r)
    (f.mono sdiff_subset (Subset.refl _)) g d (by omega) (f.mono a (Subset.refl _))
  obtain ⟨T,j,m,y⟩ := adjust (f.mono sdiff_subset (Subset.refl _))
    (disjoint_left.mpr fun _ j k => (mem_sdiff.mp k).2 j) b (by omega)
    d i l (e.trans u) w q s
  exact ⟨T,j.trans (union_subset sdiff_subset a),m,y⟩

#print axioms adjust
#print axioms exact_order
end Bounds614.Series
