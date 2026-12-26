import ErdosGraph3.BipartiteSums
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common neighbours and sums over subsets

All counts are natural numbers. In particular, the parity test
below counts incidences inside a single neighbourhood, without
dividing by the order of the graph.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {S T : Finset V} {x y z : V}

def hit (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : ℕ :=
  #(G.neighborFinset x ∩ S)

def co (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℕ :=
  hit G (G.neighborFinset y) x

theorem co_comm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    co G x y = co G y x := by
  simp only [co,hit,inter_comm]

@[simp] theorem co_self (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    co G x x = G.degree x := by simp [co,hit]

theorem hit_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    hit G S x ≤ #S := card_le_card inter_subset_right

theorem hit_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    hit G S x = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
  have e : S.filter (G.Adj x) = G.neighborFinset x ∩ S := by ext; simp [and_comm]
  rw [hit,← e,card_filter]

theorem hit_swap (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ x ∈ S, hit G T x = ∑ y ∈ T, hit G S y := by
  simp only [hit_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp [G.adj_comm x y]

theorem hit_total (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ x, hit G S x = ∑ x ∈ S, G.degree x := by
  rw [hit_swap]
  simp [hit]

theorem hit_compl (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    hit G S x + hit G Sᶜ x = G.degree x := by
  rw [hit_sum,hit_sum,sum_add_sum_compl,← hit_sum]
  simp [hit]

theorem hit_insert (h : y ∉ S) (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    hit G (insert y S) x = (if G.Adj x y then 1 else 0) + hit G S x := by
  rw [hit_sum,hit_sum,sum_insert h]

theorem co_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    ∑ y ∈ S, co G x y = ∑ z ∈ G.neighborFinset x, hit G S z := by
  rw [hit_swap]
  exact sum_congr rfl fun y _ => co_comm G x y

theorem co_total (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    ∑ y, co G x y = ∑ z ∈ G.neighborFinset x, G.degree z := by
  rw [co_sum]
  simp [hit]

theorem three_steps (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    ∑ z ∈ G.neighborFinset x, co G y z = ∑ z ∈ G.neighborFinset y, co G x z := by
  rw [co_sum]
  exact sum_congr rfl fun z _ => co_comm G z x

theorem second (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ x, (hit G S x)^2 = ∑ x ∈ S, ∑ y ∈ S, co G x y := by
  have e (x : V) : (hit G S x)^2 =
      ∑ y ∈ S, if G.Adj y x then hit G S x else 0 := by
    rw [sq,hit_sum G S x, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    simp [G.adj_comm x y]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have u : univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
  rw [← sum_filter,u,co_sum]

theorem inside_even (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ a : ℕ, ∑ y ∈ S, hit G S y = 2*a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x T hx ih =>
    obtain ⟨a,h⟩ := ih
    refine ⟨a + hit G T x,?_⟩
    have b : ∑ y ∈ T, (if G.Adj y x then 1 else 0) = hit G T x := by
      rw [hit_sum]
      refine sum_congr rfl fun y _ => ?_
      simp [G.adj_comm y x]
    rw [sum_insert hx]
    simp_rw [hit_insert hx]
    rw [sum_add_distrib,b,h,if_neg (G.loopless.irrefl x)]
    omega

theorem local_even (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    ∃ a : ℕ, ∑ y ∈ G.neighborFinset x, co G x y = 2*a := by
  rw [co_sum]
  exact inside_even G _

#print axioms second
#print axioms local_even
end Bounds558.Extremal
