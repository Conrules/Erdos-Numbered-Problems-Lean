import ErdosGraph3.PackLaw

/-!
# Host and parameter hypotheses for weighted packing

The hypothesis on G[B] controls the sum of squared codegrees from a
fixed vertex, including the diagonal term. The four real scales D,J,M,a
bound red degrees, two-step concentration, point weights and the multiplier
in the exponential tests respectively.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D J M a : ℝ} {d t : ℕ}

structure Host (G : SimpleGraph V) (B : Finset V) (n D J : ℝ) : Prop where
  size : (#B : ℝ) = n
  pos : 0 < n
  dp : 0 < D
  red : ∀ v ∈ B, (deg G B v : ℝ) ≤ D
  spread : D^2 ≤ n*J
  walks : ∀ v ∈ B, ∑ z ∈ B, (deg G (near G B v) z : ℝ)^2 ≤ J*D^2

structure Room (n D J M a : ℝ) (d t : ℕ) : Prop where
  m : 1 ≤ M
  slope : 1 ≤ a
  step : 16*a*M*D ≤ n
  used : 4*t*M ≤ n
  point : exp (8*D/n*d) ≤ M
  risk : 64*d*a*M^3*J ≤ n
  count : t*(n+1) ≤ exp (a/8)

def cost (n J M a : ℝ) := 8*a^2*M^3*J/n

lemma Host.jp (h : Host G B n D J) : 0 < J :=
  pos_of_mul_pos_right ((pow_pos h.dp 2).trans_le h.spread) h.pos.le

lemma Room.mp (q : Room n D J M a d t) : 0 < M := lt_of_lt_of_le one_pos q.m

lemma Room.ap (q : Room n D J M a d t) : 0 < a := lt_of_lt_of_le one_pos q.slope

lemma Room.fraction (q : Room n D J M a d t) (dp : 0 < D) (np : 0 < n) :
    4*D/n ≤ 1/2 := by
  have e : D ≤ a*M*D :=
    le_mul_of_one_le_left dp.le (one_le_mul_of_one_le_of_one_le q.slope q.m)
  rw [div_le_iff₀ np]
  linarith [q.step]

lemma Room.discount (q : Room n D J M a d t) (np : 0 < n) :
    (d:ℝ) * cost n J M a ≤ a/8 := by
  unfold cost
  rw [← mul_div_assoc,div_le_iff₀ np]
  linarith only [mul_le_mul_of_nonneg_left q.risk q.ap.le]

def mass (U : Finset V) (w : V → ℝ) : ℝ := ∑ u ∈ U, w u

def Bounded (B : Finset V) (w : V → ℝ) (M : ℝ) : Prop :=
  ∀ v ∈ B, 0 ≤ w v ∧ w v ≤ M

def Balanced (G : SimpleGraph V) (B : Finset V) (n D : ℝ) (w : V → ℝ) : Prop :=
  3*n/4 ≤ mass B w ∧ ∀ v ∈ B, mass (near G B v) w ≤ 2*D

lemma mass_bound {U : Finset V} {w : V → ℝ} (sub : U ⊆ B) (h : Bounded B w M) :
    mass U w ≤ (#U : ℝ)*M := by
  simpa [mass] using sum_le_sum (s := U) (fun u hu => (h u (sub hu)).2)

lemma mass_nonneg {U : Finset V} {w : V → ℝ} (sub : U ⊆ B) (h : Bounded B w M) :
    0 ≤ mass U w := sum_nonneg fun u hu => (h u (sub hu)).1

#print axioms Room.fraction
#print axioms Room.discount
end Bounds567.Packing
