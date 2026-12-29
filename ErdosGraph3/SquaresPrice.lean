import ErdosGraph3.SquaresRepeat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A price for ordered pairs of endpoints

An ordered pair of different endpoints has a budget of two.
It pays two to its unique common neighbour if it has one,
one to each of two common neighbours if it has two, and
nothing for larger codegrees. A missing unit at a centre
requires two single marks or an exceptional path.
-/

noncomputable section
namespace Bounds766.Squares
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v w a b c d : V}

variable [Fintype V]

variable {S T U : Finset V}

def price (G : SimpleGraph V) (y z : V) : ℕ :=
  if y = z then 0 else if #(joint G y z) ≤ 1 then 2 else if #(joint G y z) = 2 then 1 else 0

def lone (G : SimpleGraph V) (x y : V) : ℕ := if solo G x y then 1 else 0

def fee (G : SimpleGraph V) (x y z : V) : ℕ := if exceptionAt G x y z then 2 else 0

lemma price_budget (G : SimpleGraph V) (y z : V) :
    #(joint G y z) * price G y z ≤ 2 := by
  unfold price
  split_ifs <;> omega

lemma account (G : SimpleGraph V) (x y z : V) :
    2 ≤ price G y z + lone G x y * lone G x z + fee G x y z + fee G x z y +
      (if y = z then 2 else 0) := by
  by_cases yz : y = z
  · rw [if_pos yz]
    omega
  rw [if_neg yz]
  rcases le_or_gt #(joint G y z) 1 with low|hi
  · rw [price,if_neg yz,if_pos low]
    omega
  by_cases p : solo G x y ∧ #(joint G y z) = 2
  · by_cases q : solo G x z ∧ #(joint G z y) = 2
    · rw [price,if_neg yz,if_neg (not_le.mpr hi),if_pos p.2,
        lone,if_pos p.1,lone,if_pos q.1]
      omega
    have b : exceptionAt G x z y := ⟨Ne.symm yz,by rw [joint_comm]; exact hi,q⟩
    rw [show fee G x z y = 2 by simp [fee,b]]
    omega
  have b : exceptionAt G x y z := ⟨yz,hi,p⟩
  rw [show fee G x y z = 2 by simp [fee,b]]
  omega

lemma fee_row (h : Intersects G) (xy : G.Adj x y) :
    ∑ z ∈ ns G x, fee G x y z ≤ 16 + 2*#((ns G x).filter (doubleAt G x y)) := by
  let N := ns G x
  let D := N.filter (doubleAt G x y)
  let R := N.filter (fun z => exceptionAt G x y z ∧ ¬doubleAt G x y z)
  have sub : (N.filter (exceptionAt G x y)) ⊆ R ∪ D := by
    intro z hz
    rw [mem_union]
    obtain ⟨u,v⟩ := mem_filter.mp hz
    exact (em (doubleAt G x y z)).elim (fun d => .inr (mem_filter.mpr ⟨u,d⟩))
      (fun d => .inl (mem_filter.mpr ⟨u,v,d⟩))
  have b : #R ≤ 8 := exception_row h xy
  have t := (card_le_card sub).trans (card_union_le R D)
  unfold fee
  rw [← sum_filter, sum_const,smul_eq_mul]
  change #(N.filter (exceptionAt G x y)) * 2 ≤ 16 + 2*#D
  omega

lemma fee_bound (h : Intersects G) (x : V) :
    ∑ y ∈ ns G x, ∑ z ∈ ns G x, fee G x y z ≤ 18 * #(ns G x) := by
  have d : ∑ y ∈ ns G x, #((ns G x).filter (doubleAt G x y)) ≤ #(ns G x) := by
    have g (y : V) : #((ns G x).filter (doubleAt G x y)) =
        ∑ z ∈ ns G x, if doubleAt G x y z then 1 else 0 := by
      rw [← sum_filter]; simp
    simp_rw [g]
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => (1:ℕ)) fun z _ => ?_).trans (by simp)
    rw [← sum_filter, sum_const,smul_eq_mul,mul_one]
    exact double_column h x z
  refine (sum_le_sum fun y hy => fee_row h (mem_ns.mp hy)).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← Finset.mul_sum]
  omega

#print axioms price_budget
#print axioms account
#print axioms fee_bound
end Bounds766.Squares
