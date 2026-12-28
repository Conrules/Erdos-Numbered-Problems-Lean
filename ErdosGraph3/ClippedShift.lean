import ErdosGraph3.ClippedEntropy

/-!
# Uniform control of the centered motion

For every nonnegative row, the ordinary update has zero drift. A shift
of a product row will represent the linear part of a pair update.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D k M a : ℝ} {d t : ℕ} {w u v : V → ℝ} {P : Law B} {z i j : V}

def shift (P : Law B) (G : SimpleGraph V) (w : V → ℝ) (z : V) :=
  mass B (P.row G w z) - mass B w

lemma Choice.center (l : Choice P G n D M v) (w : V → ℝ) :
    P.avg (shift P G w) = 0 := l.safe.zero w Subset.rfl

lemma Choice.raise (l : Choice P G n D M v) (bw : Bounded B w M) (hi : i ∈ B) :
    0 ≤ P.raised G w i - w i ∧ P.raised G w i - w i ≤ 4*D*M^2/n := by
  have p := (bw i hi).1
  have hp := P.hit_nonneg G i
  obtain ⟨lo,g⟩ := l.safe.gain hi p
  refine ⟨sub_nonneg.mpr lo,?_⟩
  have e := mul_le_mul_of_nonneg_left (bw i hi).2 hp
  have c := mul_le_mul_of_nonneg_right (l.hit i hi) (p.trans (bw i hi).2)
  rw [div_mul_eq_mul_div] at c
  linarith only [e,c,g,show 4*D*M^2/n = 2*(2*D*M*M/n) by ring]

lemma Choice.shift_bound (l : Choice P G n D M v) (b : Board G B n D k)
    (m : 1 < M) {L : ℝ} (ln : 0 ≤ L) (bw : Bounded B w L) (hz : z ∈ B) :
    |shift P G w z| ≤ 4*D*M*L := by
  have mp := one_pos.trans m
  have dp := b.dp
  have np := b.np
  apply abs_le.mpr
  unfold shift
  constructor
  · have e := l.safe.drop_bound bw Subset.rfl z
    linarith only [e,mul_le_mul_of_nonneg_right (b.red z hz) ln,
      mul_le_mul_of_nonneg_left m.le (mul_nonneg dp.le ln),mul_nonneg dp.le ln]
  unfold mass
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ B, (4*D*M*L/n) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨p,c⟩ := bw i hi
      have e := (l.safe.gain hi p).2
      have u := mul_le_mul_of_nonneg_left c (P.hit_nonneg G i)
      have g := mul_le_mul_of_nonneg_right (l.hit i hi) ln
      rw [div_mul_eq_mul_div] at g
      unfold Law.row
      split
      · exact le_trans (by linarith : 0 - w i ≤ 0) (by positivity)
      linarith only [e,u,g,show 4*D*M*L/n = 2*(2*D*M*L/n) by ring]
    _ = _ := by rw [sum_const,nsmul_eq_mul,b.size,mul_div_cancel₀ _ np.ne']

#print axioms Choice.center
#print axioms Choice.raise
#print axioms Choice.shift_bound
end Bounds567.Packing.Clipped
