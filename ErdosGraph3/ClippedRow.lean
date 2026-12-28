import ErdosGraph3.ClippedGuard

/-!
# A lower test for the score

The expected cost for the future row w is controlled by the contact of
w with the current sampling row v. Clipping is already included.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D k M a : ℝ} {d t : ℕ} {w u v : V → ℝ} {P : Law B} {z i j : V}

def creditTest (B : Finset V) (n D k M a : ℝ) (i : ℕ) (w : V → ℝ) :=
  test n D k M a i (n - mass B (fun u => score M (w u)))

lemma full (b : Board G B n D k) (q : Margin n D k M a d t) (sw : Sites B w M)
    {i : ℕ} (lo : i ≤ d) (small : creditTest B n D k M a i w ≤ (t:ℝ)*(1+t)) :
    3*n/4 ≤ mass B w := by
  have e := test_limit b q (by omega : i ≤ 2*d) small
  have c : mass B (fun u => score M (w u)) ≤ mass B w :=
    sum_le_sum (fun _ hu => (sw.score_range q.cap hu).2)
  linarith only [c,e]

lemma Choice.credit_le (l : Choice P G n D M v) (b : Board G B n D k)
    (q : Margin n D k M a d t) (sw : Sites B w M)
    (cap : contact G B w v ≤ 2*n*D) (i : ℕ) :
    P.avg (fun z => creditTest B n D k M a (i+1) (clip P G M w z)) ≤
      creditTest B n D k M a i w := by
  let s (j : V) := score M (w j)
  have cen : P.avg (fun z => -shift P G s z) = 0 := by
    have eq := P.mul (-1) (shift P G s)
    rw [l.center,mul_zero] at eq
    simpa only [neg_one_mul] using eq
  have safe (z : V) (hz : z ∈ B) : |-shift P G s z| ≤ 8*D*M^3 := by
    have mp := one_pos.trans q.cap
    have dp := b.dp
    rw [abs_neg]
    refine (l.shift_bound b q.cap mp.le (sw.scores q.cap) hz).trans ?_
    linarith only [mul_le_mul_of_nonneg_left q.cap.le
      (by positivity : 0 ≤ D*M^2),show 0 ≤ D*M^2 by positivity]
  unfold creditTest
  apply test_guard b q le_rfl cen safe
  intro z _
  have e : mass B (P.row G s z) - ∑ j ∈ B, 4*w j*P.hit G j/log M ≤
      mass B (fun j => score M (clip P G M w z j)) := by
    unfold mass
    rw [← sum_sub_distrib]
    exact sum_le_sum fun _ hj => l.score_step q.cap sw.bound hj z
  unfold shift
  unfold s at *
  linarith only [e,l.tax b q.cap sw.bound cap,(q.nonneg b).2.1]

#print axioms full
#print axioms Choice.credit_le
end Bounds567.Packing.Clipped
