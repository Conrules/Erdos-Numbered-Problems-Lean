import ErdosGraph3.DegenerateSmall

/-!
# A degeneracy condition in the parameters of Erdős 545

For a graph without isolates and fewer than (n+1 choose 2)
edges, take s = 2 (floor(log₂ n)+1). The permitted degeneracy
has order n/(log n)^2. There is no clique assumption.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}


open Bounds87
variable [Fintype V] [DecidableRel G.Adj]

lemma vertex_cap (l : t < n) (u : ∀ x, 0 < G.degree x)
    (b : G.edgeSet.ncard ≤ n.choose 2 + t) : Fintype.card V < n*(n+1) := by
  have c := size_no_isolates G fun x => (degree_pos_iff_exists_adj G x).mp (u x)
  have a : #G.edgeFinset = G.edgeSet.ncard :=
    G.edgeFinset_card.trans Nat.card_eq_fintype_card.symm
  rw [Nat.choose_two_right] at b
  have h := Nat.mul_div_le (n*(n-1)) 2
  have e : n*(n-1)+2*n = n*(n+1) := by
    rw [mul_comm 2,←mul_add,show n-1+2 = n+1 by omega]
  omega

theorem erdos_545_sparse (p : 128 ≤ n) (l : t < n)
    (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard = n.choose 2 + t)
    (g : Degenerate G univ d) (h : let s := 2*(Nat.log 2 n+1)
      2+2*(s+1)*s+s*(s+3)*d ≤ n) :
    diagonalGraphRamsey G ≤ diagonalGraphRamsey (knPlusTEdges n t) := by
  refine le_trans (small_order (s := 2*(Nat.log 2 n+1)) g p ?_ ?_) (target_lower n t)
  · have w := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    rw [mul_comm 2,pow_mul,sq]
    exact (vertex_cap l u b.le).trans_le (Nat.mul_le_mul w.le w)
  rw [cost_exact]
  exact h

#print axioms vertex_cap
#print axioms erdos_545_sparse
end Bounds545.Sparse
