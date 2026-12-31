import ErdosGraph3.FanPathHigh

/-!
# Accounting for edges with many common neighbours

If the ends of an edge have at least t common neighbours,
charge t units to the ordered pair. Each contributing common
neighbour is a centre at which the pair was counted.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

lemma swap_sum (G : SimpleGraph V) (f : V → V → ℕ) :
    ∑ x, ∑ y ∈ ns G x, f y x = ∑ x, ∑ y ∈ ns G x, f x y := by
  simp only [ns,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [adj_comm]

def spike (G : SimpleGraph V) (t : ℕ) (x y : V) : ℕ :=
  if t ≤ #(joint G x y) then t else 0

lemma spike_le (t : ℕ) (xy : G.Adj x y) :
    spike G t x y ≤ ∑ z ∈ ns G x, coin G t z x y := by
  by_cases p : t ≤ #(joint G x y)
  · have e : (ns G x).filter (fun z => y ∈ row G t z x) = joint G x y := by
      ext z
      simp only [mem_filter,mem_ns,mem_row,p,mem_joint,and_true]
      rw [G.adj_comm z y,and_iff_left xy.ne]
    unfold coin spike
    rwa [if_pos p,← sum_filter,e,sum_const,smul_eq_mul,mul_one]
  simp [spike,p]

lemma coin_count (G : SimpleGraph V) (t : ℕ) (x z : V) :
    ∑ y ∈ ns G x, coin G t z x y ≤ #(row G t z x) := by
  unfold coin
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact card_le_card fun _ h => (mem_filter.mp h).2

lemma spike_row (G : SimpleGraph V) (t : ℕ) (x : V) :
    ∑ y ∈ ns G x, spike G t x y ≤ ∑ z ∈ ns G x, #(row G t z x) := by
  have s := sum_le_sum (s := ns G x) fun _ hy => spike_le t (mem_ns.mp hy)
  rw [sum_comm (f := fun y z => coin G t z x y)] at s
  exact s.trans (sum_le_sum fun z _ => coin_count G t x z)

lemma spike_total (G : SimpleGraph V) (t : ℕ) :
    ∑ x, ∑ y ∈ ns G x, spike G t x y ≤ cost G t := by
  have s := sum_le_sum (s := univ) fun x _ => spike_row G t x
  rw [swap_sum G (fun z x => #(row G t z x))] at s
  exact s

#print axioms swap_sum
#print axioms spike_total
end Bounds766.Fan
