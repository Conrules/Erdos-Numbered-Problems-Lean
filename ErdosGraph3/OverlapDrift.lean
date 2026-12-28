import ErdosGraph3.OverlapCapacity

/-!
# One updated row in the extra tests

The same exponential estimate works for mass on a subset of sites and
for the inner product of two rows when only one changes. In the latter
case, multiply the old row pointwise by the unchanged row first.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D J M a K : ℝ} {d t : ℕ} {w u : V → ℝ} {P : Law B} {U : Finset V}

lemma Bounded.square (b : Bounded B w M) (m : 1 ≤ M) : Bounded B w (M^2) :=
  fun z hz => ⟨(b z hz).1,(b z hz).2.trans (by nlinarith)⟩

lemma Bounded.times (bw : Bounded B w M) (bu : Bounded B u M) :
    Bounded B (fun z => w z*u z) (M^2) := by
  intro z hz
  obtain ⟨pw,hw⟩ := bw z hz
  obtain ⟨pu,hu⟩ := bu z hz
  exact ⟨mul_nonneg pw pu,(mul_le_mul hw hu pu (pw.trans hw)).trans_eq (sq M).symm⟩

def Law.change (P : Law B) (G : SimpleGraph V) (U : Finset V) (w : V → ℝ) (a n : ℝ)
    (z : V) := a/n * (mass U (P.row G w z) - mass U w)

lemma Law.Light.change_le (h : P.Light G n D M) (host : Host G B n D J)
    (q : Capacity n D J M a K d t) (bw : Bounded B w (M^2)) (sub : U ⊆ B) (z : V) :
    P.change G U w a n z ≤ 1 := by
  have p := host.pos
  have dp := host.dp
  have ap := q.single.ap
  have u : mass U w ≤ n*M^2 := (mass_bound sub bw).trans
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sub)).trans_eq host.size)
      (sq_nonneg M))
  have sq : P.Light G n D (M^2) :=
    ⟨fun v hv => (h.point v hv).trans
      (div_le_div_of_nonneg_right (by nlinarith [q.single.m]) p.le),h.hit⟩
  have b := (sq.rise_bound (h.safe host q.single) bw sub z).trans
    (mul_le_mul_of_nonneg_left u (by positivity))
  rw [show 8*D/n*(n*M^2) = 8*D*M^2 by field_simp] at b
  exact (mul_le_mul_of_nonneg_left b (div_pos ap p).le).trans (q.mult host)

lemma Law.Light.exponential (h : P.Light G n D M) (host : Host G B n D J)
    (q : Capacity n D J M a K d t) (bw : Bounded B w (M^2)) (sub : U ⊆ B) :
    P.avg (fun z => exp (P.change G U w a n z)) ≤ exp (cost n J M a) := by
  have safe := h.safe host q.single
  have l : P.avg (fun z => (P.loss G w U z)^2) ≤ (2*D*M^2)^2 := by
    apply P.le_const
    intro z hz
    obtain ⟨u,b⟩ := safe.loss_bound bw sub z
    have sm := (Nat.cast_le.mpr (deg_mono G sub z)).trans (host.red z hz)
    refine pow_le_pow_left₀ u (b.trans ?_) _
    linarith only [mul_le_mul_of_nonneg_right sm (sq_nonneg M)]
  have shift (z : V) (_ : z ∈ B) :
      mass U (P.row G w z) - mass U w = (mass U (P.raised G w) - mass U w) - P.loss G w U z := by
    rw [P.loss_eq]
    ring
  have e := P.drift (a := a/n) (b := 0) shift (safe.zero w sub)
    (fun z _ => h.change_le host q bw sub z)
    ((mul_le_mul_of_nonneg_left l (sq_nonneg (a/n))).trans (q.total_cost host))
  simpa only [zero_add,Real.exp_zero,one_mul,Law.change] using e

#print axioms Law.Light.change_le
#print axioms Law.Light.exponential
end Bounds567.Packing
