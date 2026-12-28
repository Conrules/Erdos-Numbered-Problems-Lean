import ErdosGraph3.ClippedGuard

/-!
# The upper tests for contact

Use both orders of every pair, including the diagonal. In a simultaneous
update the linear changes are centered and the mixed term is paid for
by the deterministic bound.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D k M a : ℝ} {d t : ℕ} {w u v : V → ℝ} {P : Law B} {z i j : V}

def edgeTest (G : SimpleGraph V) (B : Finset V) (n D k M a : ℝ) (i j : ℕ)
    (w u : V → ℝ) := test n D k M a (i+j) (contact G B w u / D - n)

lemma swap_test (G : SimpleGraph V) (B : Finset V) (n D k M a : ℝ) (i j : ℕ)
    (w u : V → ℝ) : edgeTest G B n D k M a i j w u = edgeTest G B n D k M a j i u w := by
  rw [edgeTest,edgeTest,contact_swap,add_comm i]

lemma light (b : Board G B n D k) (q : Margin n D k M a d t)
    {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d)
    (small : edgeTest G B n D k M a i j w u ≤ (t:ℝ)*(1+t)) :
    contact G B w u ≤ 2*n*D := by
  have e := test_limit b q (by omega : i+j ≤ 2*d) small
  rw [sub_le_iff_le_add,div_le_iff₀ b.dp] at e
  linarith only [e,mul_pos b.np b.dp]

lemma Choice.edge_one (l : Choice P G n D M v) (b : Board G B n D k)
    (q : Margin n D k M a d t) (bw : Bounded B w M) (bu : Bounded B u M) (i j : ℕ) :
    P.avg (fun z => edgeTest G B n D k M a (i+1) j (clip P G M w z) u) ≤
      edgeTest G B n D k M a i j w u := by
  have bd (z : V) (hz : z ∈ B) : |motion P G D w u z| ≤ 8*D*M^3 := by
    linarith only [l.motion_size b q.cap bw bu hz,abs_nonneg (motion P G D w u z)]
  unfold edgeTest
  apply test_guard b q (by omega) (l.motion_center w u D) bd
  intro z _
  linarith only [l.one b bw bu z,(q.nonneg b).1,(q.nonneg b).2.1]

lemma Choice.edge_two (l : Choice P G n D M v) (b : Board G B n D k)
    (q : Margin n D k M a d t) (bw : Bounded B w M) (bu : Bounded B u M) (i j : ℕ) :
    P.avg (fun z => edgeTest G B n D k M a (i+1) (j+1) (clip P G M w z) (clip P G M u z)) ≤
      edgeTest G B n D k M a i j w u := by
  have avg : P.avg (fun z => motion P G D w u z + motion P G D u w z) = 0 := by
    rw [P.add,l.motion_center,l.motion_center,add_zero]
  unfold edgeTest
  apply test_guard b q (by omega) avg
  · intro z hz
    refine (abs_add_le _ _).trans ?_
    linarith only [l.motion_size b q.cap bw bu hz,l.motion_size b q.cap bu bw hz]
  intro z hz
  linarith only [l.two b bw bu hz,(q.nonneg b).1]

#print axioms light
#print axioms Choice.edge_one
#print axioms Choice.edge_two
end Bounds567.Packing.Clipped
