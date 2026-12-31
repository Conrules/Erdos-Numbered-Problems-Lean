import ErdosGraph3.FanPathRows

/-!
# A linear count at each centre

Count the ordered pairs of neighbours at level t. Each
underlying edge has an end of degree at most two, so the
total number of ordered pairs is at most four times the
number of neighbours.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

def coin (G : SimpleGraph V) (t : ℕ) (x y z : V) : ℕ :=
  if z ∈ row G t x y then 1 else 0

def pay (G : SimpleGraph V) (t : ℕ) (x y z : V) : ℕ :=
  if #(row G t x y) ≤ 2 then coin G t x y z else 0

lemma coin_row (G : SimpleGraph V) (t : ℕ) (x y : V) :
    ∑ z ∈ ns G x, coin G t x y z = #(row G t x y) := by
  unfold coin
  rw [← sum_filter]
  have e : (ns G x).filter (fun z => z ∈ row G t x y) = row G t x y := by
    ext z
    simp only [mem_filter,mem_ns,mem_row,and_self_left]
  rw [e,sum_const,smul_eq_mul,mul_one]

lemma pay_row (G : SimpleGraph V) (t : ℕ) (x y : V) :
    ∑ z ∈ ns G x, pay G t x y z ≤ 2 := by
  unfold pay
  rw [Finset.sum_ite_irrel,coin_row,sum_const_zero]
  split <;> omega

lemma coin_le (no : ¬fan ⊑ G) (h : 8 ≤ t) (xy : G.Adj x y) (z : V) :
    coin G t x y z ≤ pay G t x y z + pay G t x z y := by
  by_cases p : z ∈ row G t x y
  · rcases light_end no h xy p with l|l
    · rw [pay,if_pos l]
      exact Nat.le_add_right _ _
    apply le_trans _ (Nat.le_add_left _ _)
    simp only [pay,if_pos l,coin,if_pos (swap xy p),if_pos p,le_refl]
  simp only [coin,if_neg p,Nat.zero_le]

theorem high_count (no : ¬fan ⊑ G) (h : 8 ≤ t) (x : V) :
    ∑ y ∈ ns G x, #(row G t x y) ≤ 4*D G x := by
  have r := sum_le_sum (s := ns G x) fun y hy =>
    sum_le_sum (s := ns G x) fun z _ => coin_le no h (mem_ns.mp hy) z
  simp only [coin_row,sum_add_distrib] at r
  rw [sum_comm (f := fun y z => pay G t x z y)] at r
  have b := sum_le_sum (s := ns G x) fun y _ => pay_row G t x y
  rw [sum_const,smul_eq_mul] at b
  unfold D
  omega

def cost (G : SimpleGraph V) (t : ℕ) := ∑ x, ∑ y ∈ ns G x, #(row G t x y)

lemma high_total (no : ¬fan ⊑ G) (h : 8 ≤ t) : cost G t ≤ 8*G.edgeSet.ncard := by
  have r := sum_le_sum (s := univ) fun x _ => high_count no h x
  rw [← Finset.mul_sum,total_degree] at r
  exact r.trans_eq (by ring)

#print axioms high_count
#print axioms high_total
end Bounds766.Fan
