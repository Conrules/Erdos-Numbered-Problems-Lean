import ErdosGraph3.ClippedMixed

/-!
# Summing the mixed term

The two-deletion cost is at most k M² after division by D. The smooth
part is at most 16 D² M⁴/n. Both are deterministic bounds.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D k M a : ℝ} {d t : ℕ} {w u v : V → ℝ} {P : Law B} {z i j : V}

lemma Board.constant (b : Board G B n D k) {c : ℝ} (p : 0 ≤ c) :
    ∑ i ∈ B, ∑ _j ∈ near G B i, c ≤ n*D*c := by
  calc
    _ ≤ ∑ _i ∈ B, D*c := by
      apply sum_le_sum
      intro i hi
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (b.red i hi) p
    _ = _ := by rw [sum_const,nsmul_eq_mul,b.size,mul_assoc]

lemma Choice.mixed_le (l : Choice P G n D M v) (b : Board G B n D k)
    (bw : Bounded B w M) (bu : Bounded B u M) (hz : z ∈ B) :
    mixed G B w u (P.row G w z) (P.row G u z) ≤ D * pairTax n D k M := by
  have dp := b.dp
  have np := b.np
  have kn := b.kn
  have main : mixed G B w u (P.row G w z) (P.row G u z) ≤
      ∑ i ∈ B, ∑ j ∈ near G B i,
        ((if G.Adj z i ∧ G.Adj z j then M^2 else 0) + (4*D*M^2/n)^2) :=
    sum_le_sum fun _ hi => sum_le_sum fun _ hj => l.mixed_edge bw bu hi (near_subset hj) z
  simp_rw [sum_add_distrib] at main
  rw [both_cost] at main
  have c := b.constant (sq_nonneg (4*D*M^2/n))
  rw [show n*D*(4*D*M^2/n)^2 = D*(16*D^2*M^4/n) by field_simp; ring] at c
  unfold pairTax
  linarith only [main,c,mul_le_mul_of_nonneg_right (b.local_edges z hz) (sq_nonneg M),
    show 0 ≤ D*k*M^2 by positivity]

lemma Choice.clip_le (l : Choice P G n D M v) (bw : Bounded B w M) (z : V) :
    ∀ i ∈ B, 0 ≤ clip P G M w z i ∧ clip P G M w z i ≤ P.row G w z i := by
  intro i hi
  obtain ⟨p,c⟩ := bw i hi
  refine ⟨le_min (p.trans c) ?_,min_le_right ..⟩
  unfold Law.row
  split
  · exact le_rfl
  exact p.trans (l.safe.gain hi p).1

#print axioms Choice.mixed_le
#print axioms Choice.clip_le
end Bounds567.Packing.Clipped
