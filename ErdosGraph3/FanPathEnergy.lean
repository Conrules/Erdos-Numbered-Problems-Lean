import ErdosGraph3.FanPathCharge

/-!
# Summing the incidence charges over a set of centres

Each ordered pair of endpoints contributes at most twelve
over the entire graph. Summing the exceptional pairs in
both orders gives a linear error term in each degree.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

variable {U T : Finset V}

def charge (G : SimpleGraph V) (x : V) : ℕ :=
  ∑ y ∈ ns G x, ∑ z ∈ ns G x, price G y z

def paid (G : SimpleGraph V) (x y z : V) : ℕ :=
  if x ∈ joint G y z then price G y z else 0

lemma at_pair (G : SimpleGraph V) (U : Finset V) (y z : V) :
    ∑ x ∈ U, paid G x y z ≤ 12 := by
  unfold paid
  rw [← sum_filter,sum_const,smul_eq_mul]
  refine le_trans ?_ (price_bound G y z)
  exact Nat.mul_le_mul_right _ (card_le_card (fun _ he => (mem_filter.mp he).2))

lemma collect (G : SimpleGraph V) (U T : Finset V) :
    ∑ x ∈ U, ∑ y ∈ T, ∑ z ∈ T, paid G x y z ≤ 12*(#T)^2 := by
  rw [sum_comm]
  have r : ∀ y, ∑ x ∈ U, ∑ z ∈ T, paid G x y z ≤ ∑ _z ∈ T, 12 := by
    intro y
    rw [sum_comm]
    exact sum_le_sum (fun z _ => at_pair G U y z)
  exact (sum_le_sum fun y _ => r y).trans_eq (by
    simp only [sum_const,smul_eq_mul]
    ring)

lemma paid_neighbours (G : SimpleGraph V) (x : V) (T : Finset V) :
    (∑ y ∈ T, ∑ z ∈ T, paid G x y z) =
    ∑ y ∈ T ∩ ns G x, ∑ z ∈ T ∩ ns G x, price G y z := by
  have e : T ∩ ns G x = T.filter (fun y => x ∈ ns G y) := by
    ext y
    simp [adj_comm]
  rw [e]
  simp only [sum_filter,paid,joint,mem_inter,ite_and,Finset.sum_ite_irrel,sum_const_zero]

theorem paid_bound (h : ∀ x ∈ U, ns G x ⊆ T) :
    ∑ x ∈ U, charge G x ≤ 12*(#T)^2 := by
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (collect G U T)
  intro x hx
  rw [paid_neighbours,inter_eq_right.mpr (h x hx)]
  rfl

def mass (G : SimpleGraph V) (t : ℕ) (x : V) : ℝ :=
  ∑ y ∈ ns G x, weight G t x y

lemma centre (tid : Tidy G t) (no : ¬fan ⊑ G) (x : V) :
    (mass G t x)^2 ≤ (charge G x:ℝ) + 792*t*D G x := by
  have p := sum_le_sum (s := ns G x) fun y hy =>
    sum_le_sum (s := ns G x) fun z hz => account tid no (mem_ns.mp hy) (mem_ns.mp hz)
  simp only [sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at p
  rw [sum_comm (f := fun y z => (loss G t x z y:ℝ))] at p
  have q : ∑ y ∈ ns G x, ∑ z ∈ ns G x, (loss G t x y z:ℝ) ≤ (D G x:ℝ)*(396*t) := by
    have h := sum_le_sum (s := ns G x) fun y _ => loss_row tid x y
    rw [sum_const,smul_eq_mul] at h
    unfold D
    exact_mod_cast h
  rw [mass,sq,charge]
  push_cast
  linarith only [p,q]

theorem energy (tid : Tidy G t) (no : ¬fan ⊑ G) (h : ∀ x ∈ U, ns G x ⊆ T) :
    (∑ x ∈ U, mass G t x)^2 ≤
      (#U:ℝ) * (12*(#T:ℝ)^2 + 792*t*(∑ x ∈ U, (D G x:ℝ))) := by
  have p := sum_le_sum (s := U) fun x _ => centre tid no x
  rw [sum_add_distrib,← Finset.mul_sum] at p
  have q : ∑ x ∈ U, (charge G x:ℝ) ≤ 12*(#T:ℝ)^2 := by exact_mod_cast paid_bound h
  exact (sq_sum_le_card_mul_sum_sq (s := U) (f := mass G t)).trans
    (mul_le_mul_of_nonneg_left (p.trans (add_le_add_left q _)) (by positivity))

#print axioms paid_bound
#print axioms centre
#print axioms energy
end Bounds766.Fan
