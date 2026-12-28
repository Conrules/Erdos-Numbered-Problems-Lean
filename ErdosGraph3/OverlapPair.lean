import ErdosGraph3.OverlapProduct

/-!
# The pair test

For a pair of rows keep an exponential test of their inner product. The
threshold increases only on simultaneous updates. On a single update the
ordinary drift bound is sufficient.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D J M a K : ℝ} {d t : ℕ} {w u : V → ℝ} {P : Law B} {U : Finset V}

def pairPrice (B : Finset V) (n D J M a : ℝ) (i j c : ℕ) (w u : V → ℝ) :=
  exp (a/n * (overlap B w u - n - 24*D*M^2*c) - ((i:ℝ)+j) * cost n J M a)

lemma pair_swap (B : Finset V) (n D J M a : ℝ) (i j c : ℕ) (w u : V → ℝ) :
    pairPrice B n D J M a i j c w u = pairPrice B n D J M a j i c u w := by
  rw [pairPrice,pairPrice,overlap_comm,add_comm (i:ℝ)]

lemma pair_limit (host : Host G B n D J) (q : Capacity n D J M a K d t)
    {i j c : ℕ} (hi : i ≤ d) (hj : j ≤ d)
    (small : pairPrice B n D J M a i j c w u ≤ budget n t) :
    overlap B w u ≤ 2*n + 24*D*M^2*c := by
  have ap := q.single.ap
  have h := Real.exp_le_exp.mp (small.trans q.tests)
  have l : a/n * (overlap B w u - n - 24*D*M^2*c) ≤ a := by
    linarith only [h,q.cost_cap host hi,q.cost_cap host hj,ap]
  rw [div_mul_eq_mul_div,div_le_iff₀ host.pos] at l
  apply le_of_mul_le_mul_left _ ap
  linarith only [l]

lemma Law.Light.pair_one (h : P.Light G n D M) (host : Host G B n D J)
    (q : Capacity n D J M a K d t) (bw : Bounded B w M) (bu : Bounded B u M)
    (i j c : ℕ) :
    P.avg (fun z => pairPrice B n D J M a (i+1) j c (P.row G w z) u) ≤
      pairPrice B n D J M a i j c w u := by
  unfold pairPrice
  apply Law.pay (h.exponential host q (bw.times bu) Subset.rfl)
  intro z _
  rw [P.row_mul,Nat.cast_add,Nat.cast_one]
  unfold overlap Law.change
  exact le_of_eq (by ring)

lemma Law.Light.pair_two (h : P.Light G n D M) (host : Host G B n D J)
    (q : Capacity n D J M a K d t) (bw : Bounded B w M) (bu : Bounded B u M)
    (i j c : ℕ) :
    P.avg (fun z => pairPrice B n D J M a (i+1) (j+1) (c+1) (P.row G w z) (P.row G u z)) ≤
      pairPrice B n D J M a i j c w u := by
  apply P.le_const
  intro z _
  unfold pairPrice
  apply Real.exp_le_exp.mpr
  simp only [Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left (h.both host q bw bu z)
    (div_pos q.single.ap host.pos).le,cost_nonneg host q.single]

#print axioms pair_limit
#print axioms Law.Light.pair_one
#print axioms Law.Light.pair_two
end Bounds567.Packing
