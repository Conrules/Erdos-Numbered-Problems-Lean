import ErdosGraph3.PackEmbed
import ErdosGraph3.PackWalks

/-!
# Packing a positive fraction of a sparse host

Previously, a crude estimate for the used mass charged the maximum point
weight M for every used site. Here we pay a constant per site and a term
for shared constraints. The parameter K bounds the total number of two-step
walks in the target from a deferred vertex through its earlier neighbours.
This version is useful for the H₅ branch of Erdős 567.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D J M a K : ℝ} {d t : ℕ} {w u : V → ℝ} {P : Law B} {U : Finset V}

def budget (n : ℝ) (t : ℕ) := (t:ℝ)*(n+2+t)

structure Capacity (n D J M a K : ℝ) (d t : ℕ) : Prop where
  single : Room n D J M a d 1
  degree : 1 ≤ D
  step : 16*a*M^2*D ≤ n
  square : M*D^2 ≤ n*J
  risk : 128*d*a*M^3*J ≤ n
  size : 768*t ≤ n
  shared : 9216*D*M^2*K ≤ n^2
  tests : budget n t ≤ exp (a/16)

lemma cost_nonneg (h : Host G B n D J) (b : Room n D J M a d t) :
    0 ≤ cost n J M a := by
  have p := h.pos
  have j := h.jp
  have m := b.mp
  unfold cost
  positivity

lemma Capacity.cost_cap (q : Capacity n D J M a K d t)
    (host : Host G B n D J) {j : ℕ} (hj : j ≤ d) :
    (j:ℝ)*cost n J M a ≤ a/16 := by
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (cost_nonneg host q.single)).trans ?_
  unfold cost
  rw [← mul_div_assoc,div_le_iff₀ host.pos]
  linarith only [mul_le_mul_of_nonneg_left q.risk q.single.ap.le]

lemma Capacity.mid (q : Capacity n D J M a K d t) {v : ℝ} (small : v ≤ budget n t) :
    v ≤ exp (a/8) :=
  small.trans (q.tests.trans (Real.exp_le_exp.mpr (by linarith [q.single.ap])))

lemma Capacity.mult (q : Capacity n D J M a K d t) (host : Host G B n D J) :
    a/n * (8*D*M^2) ≤ 1 := by
  rw [div_mul_eq_mul_div,div_le_one host.pos]
  linarith only [q.step,host.pos]

lemma Capacity.single_mult (q : Capacity n D J M a K d t) (host : Host G B n D J) :
    a/n * (2*M) ≤ 1 := by
  rw [div_mul_eq_mul_div,div_le_one host.pos]
  linarith only [q.single.step,mul_le_mul_of_nonneg_left q.degree
    (mul_pos q.single.ap q.single.mp).le,host.pos]

lemma Capacity.total_cost (q : Capacity n D J M a K d t)
    (host : Host G B n D J) :
    (a/n)^2 * (2*D*M^2)^2 ≤ cost n J M a := by
  have p := host.pos
  have m := q.single.mp
  unfold cost
  field_simp
  have j := host.jp
  nlinarith only [q.square,mul_pos p j]

#print axioms Capacity.cost_cap
#print axioms Capacity.total_cost
end Bounds567.Packing
