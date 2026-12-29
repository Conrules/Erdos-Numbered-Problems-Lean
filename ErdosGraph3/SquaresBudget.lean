import ErdosGraph3.SquaresPrice
import Mathlib.Tactic.Ring

/-!
# The local quadratic inequality

D is the degree and M counts the incident edges marked
at this vertex alone. The quantity 2D²−M² is bounded by
the total endpoint prices in the neighbourhood, plus 38D.
The finite error term is uniform in the order of the graph.
-/

noncomputable section
namespace Bounds766.Squares
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v w a b c d : V}

variable [Fintype V]

variable {S T U : Finset V}

def D (G : SimpleGraph V) (x : V) : ℕ := #(ns G x)

def M (G : SimpleGraph V) (x : V) : ℕ := ∑ y ∈ ns G x, lone G x y

def charge (G : SimpleGraph V) (x : V) : ℕ :=
  ∑ y ∈ ns G x, ∑ z ∈ ns G x, price G y z

lemma mark_count (G : SimpleGraph V) (x : V) : M G x = #((ns G x).filter (solo G x)) := by
  unfold M lone
  rw [← sum_filter]
  simp

lemma mark_le (G : SimpleGraph V) (x : V) : M G x ≤ D G x := by
  rw [mark_count]
  exact card_filter_le _ _

lemma mark_sq (G : SimpleGraph V) (x : V) :
    ∑ y ∈ ns G x, ∑ z ∈ ns G x, lone G x y * lone G x z = (M G x)^2 := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, M, sq]

lemma diagonal (G : SimpleGraph V) (x : V) :
    (∑ y ∈ ns G x, ∑ z ∈ ns G x, if y = z then 2 else 0) = 2*D G x := by
  have t (y : V) (hy : y ∈ ns G x) :
      (∑ z ∈ ns G x, if y = z then 2 else 0) = 2 := by simp [hy]
  rw [sum_congr rfl t,sum_const, smul_eq_mul,mul_comm]
  rfl

theorem centre (h : Intersects G) (x : V) :
    2*(D G x)^2 ≤ (M G x)^2 + charge G x + 38*D G x := by
  have t := sum_le_sum (s := ns G x) fun y _ =>
    sum_le_sum (s := ns G x) fun z _ => account G x y z
  simp only [sum_add_distrib,mark_sq,diagonal] at t
  rw [sum_comm (f := fun y z => fee G x z y)] at t
  have q : ∑ _y ∈ ns G x, ∑ _z ∈ ns G x, 2 = 2*(D G x)^2 := by
    simp only [sum_const,smul_eq_mul,D]
    ring
  rw [q] at t
  have e : ∑ y ∈ ns G x, ∑ z ∈ ns G x, fee G x y z ≤ 18 * D G x := fee_bound h x
  unfold charge
  omega

#print axioms mark_le
#print axioms centre
end Bounds766.Squares
