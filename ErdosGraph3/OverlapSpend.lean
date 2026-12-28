import ErdosGraph3.OverlapAllowance

/-!
# Mass on occupied sites

Compare a new site's expected weight to the overlap of its sampling row
and the future row. The charge is uniform up to the joint-neighbour term.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D J M a K : ℝ} {d t : ℕ} {w u : V → ℝ} {P : Law B} {U : Finset V}

def spent (U : Finset V) (n J M a : ℝ) (i : ℕ) (C : ℝ) (w : V → ℝ) :=
  exp (a/n * (mass U w - C) - (i:ℝ) * cost n J M a)

lemma spent_limit (host : Host G B n D J) (q : Capacity n D J M a K d t)
    {i : ℕ} {C : ℝ} (hi : i ≤ d) (hc : C ≤ n/8)
    (small : spent U n J M a i C w ≤ budget n t) :
    mass U w ≤ n/4 := by
  have h := Real.exp_le_exp.mp (small.trans q.tests)
  have l : a/n * (mass U w - C) ≤ a/8 := by
    linarith only [h,q.cost_cap host hi]
  rw [div_mul_eq_mul_div,div_le_iff₀ host.pos] at l
  apply le_of_mul_le_mul_left _ q.single.ap
  linarith only [l,mul_le_mul_of_nonneg_left hc q.single.ap.le]

lemma Law.weight_le (bw : Bounded B w M) (point : ∀ z ∈ B, P.p z * n ≤ 2 * u z) :
    P.avg w * n ≤ 2 * overlap B w u := by
  unfold Law.avg overlap mass
  rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_le_sum
  intro z hz
  linarith only [mul_le_mul_of_nonneg_right (point z hz) (bw z hz).1]

lemma Law.weight_due (host : Host G B n D J) (q : Capacity n D J M a K d t)
    (bw : Bounded B w M) (point : ∀ z ∈ B, P.p z * n ≤ 2 * u z) {c : ℕ}
    (cap : overlap B w u ≤ 2*n + 24*D*M^2*c) :
    6*P.avg (fun z => a/n * (2*w z)) ≤ a/n * due n D M c := by
  have e : 12*P.avg w ≤ due n D M c := by
    unfold due
    rw [div_mul_eq_mul_div]
    apply le_of_mul_le_mul_right _ host.pos
    rw [add_mul,div_mul_cancel₀ _ host.pos.ne']
    linarith only [Law.weight_le bw point,cap]
  rw [P.mul,P.mul]
  linarith only [mul_le_mul_of_nonneg_left e (div_pos q.single.ap host.pos).le]

#print axioms spent_limit
#print axioms Law.weight_due
end Bounds567.Packing
