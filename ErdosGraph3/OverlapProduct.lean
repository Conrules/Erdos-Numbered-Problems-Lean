import ErdosGraph3.OverlapPay

/-!
# Controlling the overlap of two candidate lists

When both rows are updated at once the product can grow. The increase
in its sum is at most 24DM². Such a charge occurs just once for each
common neighbour already placed.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D J M a K : ℝ} {d t : ℕ} {w u : V → ℝ} {P : Law B} {U : Finset V}

def overlap (B : Finset V) (w u : V → ℝ) := mass B (fun v => w v * u v)

lemma overlap_comm (B : Finset V) (w u : V → ℝ) :
    overlap B w u = overlap B u w := by
  unfold overlap mass
  exact sum_congr rfl fun _ _ => mul_comm ..

lemma Law.row_mul (P : Law B) (G : SimpleGraph V) (w u : V → ℝ) (z : V) :
    overlap B (P.row G w z) u = mass B (P.row G (fun v => w v * u v) z) := by
  unfold overlap mass
  refine sum_congr rfl (fun v _ => ?_)
  unfold Law.row Law.raised
  by_cases e : G.Adj z v <;> simp only [e,if_true,if_false] <;> ring

lemma Law.Light.both (h : P.Light G n D M) (host : Host G B n D J)
    (q : Capacity n D J M a K d t) (bw : Bounded B w M) (bu : Bounded B u M)
    (z : V) :
    overlap B (P.row G w z) (P.row G u z) ≤ overlap B w u + 24*D*M^2 := by
  have safe := h.safe host q.single
  have p := host.pos
  have dp := host.dp
  have gain (v : V) (hv : v ∈ B) :
      P.row G w z v * P.row G u z v ≤ w v*u v + 3*(8*D/n)*M^2 := by
    have a := (bw.times bu) v hv
    unfold Law.row
    split
    · rw [zero_mul]
      exact add_nonneg a.1 (by positivity)
    have le : (1 + 8*D/n)^2 ≤ 1 + 3*(8*D/n) := by
      have d1 : 8*D/n ≤ 1 := by
        rw [div_le_one p]
        have r := q.single.fraction dp p
        rw [div_le_iff₀ p] at r
        linarith
      nlinarith [show 0 ≤ 8*D/n by positivity]
    calc
      _ ≤ ((1 + 8*D/n) * w v) * ((1 + 8*D/n) * u v) :=
        mul_le_mul (h.gain safe hv (bw v hv).1) (h.gain safe hv (bu v hv).1)
          ((bu v hv).1.trans (safe.gain hv (bu v hv).1).1)
          (mul_nonneg (by positivity) (bw v hv).1)
      _ = (1 + 8*D/n)^2 * (w v * u v) := by ring
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right le a.1,
          mul_le_mul_of_nonneg_left a.2 (by positivity : 0 ≤ 8*D/n)]
  refine (sum_le_sum gain).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,host.size]
  unfold overlap mass
  rw [show n*(3*(8*D/n)*M^2) = 24*D*M^2 by field_simp; ring]

#print axioms Law.row_mul
#print axioms Law.Light.both
end Bounds567.Packing
