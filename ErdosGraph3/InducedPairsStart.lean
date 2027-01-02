import ErdosGraph3.InducedPairsSupport

/-!
# A protected starting set for the two-step argument

Reserve two neighbours per optional vertex as well as every
surviving marked vertex. Each receives a small supported set.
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

lemma surround (f : Floor G D 2) (g : Separated G D W) (n : #D < 2^r)
    (a : A ⊆ D) :
    ∃ T ⊆ D, A ⊆ T ∧ #T ≤ #A*(12*(r+#W)+1) ∧ Sees G T T := by
  have h := fun x (i : x ∈ A) => support f g n (a i)
  choose! U u v w q using h
  refine ⟨A.biUnion U,biUnion_subset.mpr u,fun x i =>
    subset_biUnion_of_mem U i (v x i),card_biUnion_le_card_mul _ _ _ w,?_⟩
  intro x i
  obtain ⟨y,j,k⟩ := mem_biUnion.mp i
  exact (q y j x k).trans (mono G (subset_biUnion_of_mem U j) x)

theorem start (f : Floor G D 2) (g : Separated G D W) (n : #D < 2^r)
    (a : 4 ≤ #D) (b : Sees G X D) :
    ∃ T ⊆ D, 4 ≤ #T ∧ #T ≤ (2*#X+#W+4)*(12*(r+#W)+1) ∧
      Sees G T T ∧ Sees G X T ∧ Separated G D T := by
  obtain ⟨R,p,m,q⟩ := reserve b
  obtain ⟨A,i,j⟩ := exists_subset_card_eq a
  obtain ⟨T,u,v,e,w⟩ := surround f g n
    (union_subset (union_subset p (inter_subset_right : W ∩ D ⊆ D)) i)
  refine ⟨T,u,j.ge.trans (card_le_card (subset_union_right.trans v)),?_,w,
    q.mono (Subset.refl _) (subset_union_left.trans (subset_union_left.trans v)),?_⟩
  · refine e.trans (Nat.mul_le_mul_right _ ?_)
    have := card_le_card (inter_subset_left : W ∩ D ⊆ W)
    have := card_union_le R (W ∩ D)
    have := card_union_le (R ∪ (W ∩ D)) A
    omega
  have b' : ∀ x ∈ D, x ∉ T → x ∉ W := fun _ c t r' =>
    t (v (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨r',c⟩))))
  exact fun x c t y d t' => g x c (b' x c t) y d (b' y d t')

#print axioms surround
#print axioms start
end Bounds614.Series
