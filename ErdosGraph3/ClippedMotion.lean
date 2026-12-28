import ErdosGraph3.ClippedTax

/-!
# The linear part of a contact test

A change on the first endpoint is the ordinary mass change for a product
row divided by the degree bound. Its magnitude does not depend on a
maximum codegree for nonadjacent vertices.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D k M a : ℝ} {d t : ℕ} {w u v : V → ℝ} {P : Law B} {z i j : V}

def probe (G : SimpleGraph V) (B : Finset V) (w u : V → ℝ) :=
  fun i => w i * mass (near G B i) u

def motion (P : Law B) (G : SimpleGraph V) (D : ℝ) (w u : V → ℝ) (z : V) :=
  shift P G (probe G B w u) z / D

lemma Board.probe_bound (b : Board G B n D k) (bw : Bounded B w M) (bu : Bounded B u M) :
    Bounded B (probe G B w u) (D*M^2) := by
  intro i hi
  obtain ⟨p,c⟩ := bw i hi
  have mp := p.trans c
  have e : mass (near G B i) u ≤ D*M :=
    (mass_bound near_subset bu).trans (mul_le_mul_of_nonneg_right (b.red i hi) mp)
  have a := mass_nonneg (show near G B i ⊆ B from near_subset) bu
  exact ⟨mul_nonneg p a,(mul_le_mul c e a mp).trans_eq (by ring)⟩

lemma motion_eq (P : Law B) (G : SimpleGraph V) (D : ℝ) (w u : V → ℝ) (z : V) :
    motion P G D w u z = (contact G B (P.row G w z) u - contact G B w u) / D := by
  rw [motion,shift,contact_row]
  rfl

lemma Choice.motion_center (l : Choice P G n D M v) (w u : V → ℝ) (D : ℝ) :
    P.avg (motion P G D w u) = 0 := by
  have e : motion P G D w u = fun z => D⁻¹ * shift P G (probe G B w u) z :=
    funext fun z => by rw [motion,div_eq_inv_mul]
  rw [e,P.mul,l.center, mul_zero]

lemma Choice.motion_size (l : Choice P G n D M v) (b : Board G B n D k) (m : 1 < M)
    (bw : Bounded B w M) (bu : Bounded B u M) (hz : z ∈ B) :
    |motion P G D w u z| ≤ 4*D*M^3 := by
  have dp := b.dp
  have e := l.shift_bound b m (by positivity) (b.probe_bound bw bu) hz
  rw [motion,abs_div,abs_of_pos dp,div_le_iff₀ dp]
  linarith only [e]

lemma Choice.one (l : Choice P G n D M v) (b : Board G B n D k)
    (bw : Bounded B w M) (bu : Bounded B u M) (z : V) :
    contact G B (clip P G M w z) u / D - contact G B w u / D ≤ motion P G D w u z := by
  rw [motion_eq,← sub_div]
  apply div_le_div_of_nonneg_right _ b.dp.le
  exact sub_le_sub
    (contact_mono (G := G) (l.clip_le bw z) (fun i hi => ⟨(bu i hi).1,le_rfl⟩)) (le_refl _)

lemma Choice.two (l : Choice P G n D M v) (b : Board G B n D k)
    (bw : Bounded B w M) (bu : Bounded B u M) (hz : z ∈ B) :
    contact G B (clip P G M w z) (clip P G M u z) / D - contact G B w u / D ≤
      motion P G D w u z + motion P G D u w z + pairTax n D k M := by
  have q := contact_mono (G := G) (l.clip_le bw z) (l.clip_le bu z)
  rw [motion_eq,motion_eq,contact_swap G B (P.row G u z),contact_swap G B u w,← sub_div,
    ← add_div,div_le_iff₀ b.dp,add_mul,div_mul_cancel₀ _ b.dp.ne']
  linarith only [q,expand G B w u (P.row G w z) (P.row G u z),l.mixed_le b bw bu hz]

#print axioms Choice.motion_center
#print axioms Choice.motion_size
#print axioms Choice.one
#print axioms Choice.two
end Bounds567.Packing.Clipped
