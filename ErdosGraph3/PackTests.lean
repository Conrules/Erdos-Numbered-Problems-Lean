import ErdosGraph3.PackVariance

/-!
# Two families of exponential tests

The first test penalizes rows whose total mass drops. One further test
for each vertex of the host penalizes rows concentrating in its red
neighbourhood. Only updates due to a target edge incur a cost.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D J M a : ℝ} {d t : ℕ} {w : V → ℝ} {P : Law B} {U : Finset V}

def energy (G : SimpleGraph V) (B : Finset V) (n D a : ℝ) (w : V → ℝ) : ℝ :=
  exp (a + (-a/n)*mass B w) +
    ∑ v ∈ B, exp (-a + (a/D)*mass (near G B v) w)

def price (G : SimpleGraph V) (B : Finset V) (n D J M a : ℝ) (j : ℕ) (w : V → ℝ) : ℝ :=
  exp (-(j:ℝ)*cost n J M a) * energy G B n D a w

lemma price_nonneg (G : SimpleGraph V) (B : Finset V) (n D J M a : ℝ)
    (j : ℕ) (w : V → ℝ) : 0 ≤ price G B n D J M a j w := by
  unfold price energy
  exact mul_nonneg (exp_pos _).le (add_nonneg (exp_pos _).le
    (sum_nonneg fun _ _ => (exp_pos _).le))

lemma Law.Light.total_step (h : P.Light G n D M) (host : Host G B n D J)
    (q : Room n D J M a d t) (bw : Bounded B w M) :
    ∀ z ∈ B, (-a/n) * (mass B (P.row G w z) - mass B w) ≤ 1 := by
  intro z hz
  have p := host.pos
  have m := q.mp
  have ap := q.ap
  have b := ((h.safe host q).drop_bound bw Subset.rfl z).trans
    (mul_le_mul_of_nonneg_right (host.red z hz) (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ p]
  linarith only [mul_le_mul_of_nonneg_left b ap.le,q.step,p]

lemma Law.Light.red_step (h : P.Light G n D M) (host : Host G B n D J)
    (q : Room n D J M a d t) (bw : Bounded B w M) (bal : Balanced G B n D w)
    {v : V} (hv : v ∈ B) :
    ∀ z ∈ B, (a/D) * (mass (near G B v) (P.row G w z) - mass (near G B v) w) ≤ 1 := by
  intro z _
  have p := host.pos
  have dp := host.dp
  have ap := q.ap
  have b := (h.rise_bound (h.safe host q) bw near_subset z).trans
    (mul_le_mul_of_nonneg_left (bal.2 v hv) (by positivity))
  have s : 16*a*D ≤ n := by
    linarith only [q.step,mul_le_mul_of_nonneg_left q.m (mul_pos ap dp).le]
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ a/D)).trans ?_
  rw [show a/D * (8*D/n * (2*D)) = 16*a*D/n by field_simp; ring]
  exact (div_le_one p).mpr s

lemma Law.Light.energy_le (h : P.Light G n D M) (host : Host G B n D J)
    (q : Room n D J M a d t) (bw : Bounded B w M) (bal : Balanced G B n D w) :
    P.avg (fun z => energy G B n D a (P.row G w z)) ≤
      energy G B n D a w * exp (cost n J M a) := by
  have p := host.pos
  have dp := host.dp
  unfold energy
  rw [P.add,add_mul]
  refine add_le_add (h.test host q bw Subset.rfl (by field_simp)
    host.all_walks (h.total_step host q bw) a) ?_
  rw [P.swap B (fun z v => exp (-a + (a/D)*mass (near G B v) (P.row G w z))),
    Finset.sum_mul]
  apply sum_le_sum
  intro v hv
  exact h.test host q bw near_subset (by field_simp) (host.walks v hv)
    (h.red_step host q bw bal hv) (-a)

lemma Law.Light.price_le (h : P.Light G n D M) (host : Host G B n D J)
    (q : Room n D J M a d t) (bw : Bounded B w M) (bal : Balanced G B n D w) (j : ℕ) :
    P.avg (fun z => price G B n D J M a (j+1) (P.row G w z)) ≤
      price G B n D J M a j w := by
  unfold price
  rw [P.mul]
  refine (mul_le_mul_of_nonneg_left (h.energy_le host q bw bal) (exp_pos _).le).trans_eq ?_
  rw [mul_comm (energy ..),← mul_assoc,← exp_add,Nat.cast_add,Nat.cast_one]
  congr 2
  ring

#print axioms Law.Light.energy_le
#print axioms Law.Light.price_le
end Bounds567.Packing
