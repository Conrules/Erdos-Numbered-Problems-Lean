import ErdosGraph3.InducedPairsBranch

/-!
# Eligible vertices for the adjustment in order

Neighbours of degree-two vertices must stay in the main part.
At least one third of the vertices remain eligible, including
all those of degree two. Many are also used at most nine times.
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

def weak (G : SimpleGraph V) (C : Finset V) :=
  C.filter fun x => deg G C x ≤ 2

/-- Do not touch any neighbour of a vertex of degree two. -/
def eligible (G : SimpleGraph V) (C : Finset V) :=
  C \ (weak G C).biUnion (near G C)

lemma eligible_sub (G : SimpleGraph V) (C : Finset V) : eligible G C ⊆ C :=
  sdiff_subset

lemma eligible_many (s : Separated G C ∅) : #C ≤ 3*#(eligible G C) := by
  have t : weak G C ⊆ eligible G C := by
    intro x i
    obtain ⟨a,b⟩ := mem_filter.mp i
    refine mem_sdiff.mpr ⟨a,?_⟩
    intro j
    obtain ⟨y,c,e⟩ := mem_biUnion.mp j
    obtain ⟨h,v⟩ := mem_filter.mp c
    have := s y h (notMem_empty _) x a (notMem_empty _) (mem_near.mp e).2
    omega
  have d : #((weak G C).biUnion (near G C)) ≤ #(weak G C)*2 :=
    card_biUnion_le_card_mul _ _ _ (fun _ i => (mem_filter.mp i).2)
  have w := card_le_card t
  have a := card_le_card (inter_subset_right :
    C ∩ (weak G C).biUnion (near G C) ⊆ (weak G C).biUnion (near G C))
  have u := card_sdiff_add_card_inter C ((weak G C).biUnion (near G C))
  unfold eligible at *
  omega

lemma untouched (a : X ⊆ eligible G C) (j : x ∈ C) (b : deg G C x ≤ 2) :
    deg G C x ≤ deg G (C \ X) x := by
  apply card_le_card
  intro y i
  obtain ⟨u,e⟩ := mem_near.mp i
  refine mem_near.mpr ⟨mem_sdiff.mpr ⟨u,?_⟩,e⟩
  intro t
  exact (mem_sdiff.mp (a t)).2 (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨j,b⟩,i⟩)

variable {P : V → Finset V}

lemma available (s : Separated G C ∅) (h : ∀ x ∈ C, #(P x) ≤ 3) :
    #C ≤ 30*#(eligible G C ∩ light C P 9) := by
  have w : ∑ y ∈ C, #(users C P y) ≤ #C*3 := by
    simp only [users,card_filter]
    rw [sum_comm,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun x i => ?_
    rw [← card_filter,filter_mem_eq_inter]
    exact (card_le_card inter_subset_right).trans (h x i)
  let A := eligible G C
  let B := A \ light C P 9
  have t : #B*10 ≤ #C*3 := by
    have r : B ⊆ C := sdiff_subset.trans (eligible_sub _ _)
    rw [← smul_eq_mul,← sum_const]
    refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset r).trans w)
    intro y i
    exact Nat.lt_of_not_ge (fun u => (mem_sdiff.mp i).2 (mem_filter.mpr ⟨r i,u⟩))
  have p := card_sdiff_add_card_inter A (light C P 9)
  have q : #C ≤ 3*#A := eligible_many s
  change #C ≤ 30*#(A ∩ light C P 9)
  dsimp only [B] at t
  omega

#print axioms eligible_many
#print axioms untouched
#print axioms available
end Bounds614.Series
