import ErdosGraph3.InducedBallBounds

/-!
# Branch growth when degree-two vertices are separated

In an unmarked branch, two consecutive steps suffice for
doubling. Record the phase at the head to retain this gain
in the induction across all branches.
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

/-- Vertices of degree two outside W form an independent set,
provided the minimum degree is two. -/
def Separated (G : SimpleGraph V) (S W : Finset V) :=
  ∀ v ∈ S, v ∉ W → ∀ z ∈ S, z ∉ W → G.Adj v z → 5 ≤ deg G S v + deg G S z

def credit (G : SimpleGraph V) (S W : Finset V) (v : V) : ℕ :=
  if v ∈ W ∨ 3 ≤ deg G S v then 1 else 0

lemma small (G : SimpleGraph V) (S W : Finset V) (v : V) :
    credit G S W v ≤ 1 := by unfold credit; split <;> omega

lemma next_credit (s : Separated G S W) (j : v ∈ S) (i : z ∈ S) (e : G.Adj v z)
    (h : v ∉ W) (l : deg G S v < 3) :
    credit G S W v = 0 ∧ credit G S W z = 1 := by
  have m : z ∈ W ∨ 3 ≤ deg G S z := by
    by_cases t : z ∈ W
    · exact Or.inl t
    have := s v j h z i t e
    exact Or.inr (by omega)
  simp [credit,h,l.not_ge,m]

/-- A strong step doubles the bound. A weak step advances to
a strong one or spends one marked vertex. -/
lemma combine (s : Sparse G B p) (l : 2*(k+1) ≤ p) (t : B ⊆ S)
    (i : u ∈ B) (j : v ∈ B) (e : G.Adj u v)
    (f : 2 ≤ deg G S v) (q : deg G S v ≤ deg G B v) (g : Separated G S W)
    (h : ∀ z ∈ (near G B v).erase u,
      2^((k+credit G S W z)/2-#(branch G B k v z ∩ W)) ≤ #(branch G B k v z)) :
    2^((k+1+credit G S W v)/2-#(branch G B (k+1) u v ∩ W)) ≤
      #(branch G B (k+1) u v) := by
  let H := branch G B (k+1) u v
  let D := (near G B v).erase u
  have a : ∀ z ∈ D, branch G B k v z ⊆ H :=
    fun _ r => branch_step s (by omega) e j r
  have b : #D + 1 = deg G B v := fan_size i e
  have c : v ∈ H := branch_head j e _
  have y := small G S W v
  change 2^((k+1+credit G S W v)/2-#(H ∩ W)) ≤ #H
  by_cases m : 3 ≤ deg G S v
  · have w := assemble s l j (erase_subset u _) c a
    have u' : #D * 2^(k/2-#(H ∩ W)) ≤ ∑ z ∈ D, #(branch G B k v z) := by
      rw [← smul_eq_mul,← sum_const]
      refine sum_le_sum fun z r => ?_
      have := card_le_card (inter_subset_inter (a z r) (Subset.refl W))
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans (h z r)
    have d : 2 ≤ #D := by omega
    calc
      _ ≤ 2^(k/2-#(H ∩ W)+1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 * 2^(k/2-#(H ∩ W)) := pow_succ' _ _
      _ ≤ _ := ((Nat.mul_le_mul_right _ d).trans u').trans ((Nat.le_add_left _ _).trans w)
  obtain ⟨z,r⟩ := card_pos.mp (show 0 < #D by omega)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans
    ((h z r).trans (card_le_card (a z r)))
  by_cases x : v ∈ W
  · have u' : insert v (branch G B k v z ∩ W) ⊆ H ∩ W :=
      insert_subset (mem_inter.mpr ⟨c,x⟩) (inter_subset_inter (a z r) (Subset.refl _))
    have w := card_le_card u'
    rw [card_insert_of_notMem (fun b' => branch_tail G B k v z (mem_inter.mp b').1)] at w
    omega
  obtain ⟨d,a'⟩ := mem_near.mp (mem_erase.mp r).2
  obtain ⟨w,w'⟩ := next_credit g (t j) (t d) a' x (by omega)
  have := card_le_card (inter_subset_inter (a z r) (Subset.refl W))
  omega

#print axioms next_credit
#print axioms combine
end Bounds614.Series
