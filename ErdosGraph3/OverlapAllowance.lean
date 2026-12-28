import ErdosGraph3.OverlapJoint

/-!
# Allowances from two-step walks in the target

Pay 48 for each placed vertex and a supplement for shared neighbours.
The count of visits is a sum of target codegrees. Equivalently it is the
sum of the current degrees of the already placed neighbours of y.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D J M a K : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y v : W} {f : W → V} {w : W → V → ℝ}

def visits (H : SimpleGraph W) (T : Finset W) (y : W) : ℝ :=
  ∑ x ∈ T, (joint H T y x : ℝ)

def FewVisits (H : SimpleGraph W) (A : Finset W) (d : ℕ) (K : ℝ) : Prop :=
  ∀ T ⊆ A, ∀ y ∈ A, deg H T y ≤ d → visits H T y ≤ K

def credit (H : SimpleGraph W) (T : Finset W) (n D M : ℝ) (y : W) : ℝ :=
  48 * #T + (576*D*M^2/n) * visits H T y

def due (n D M : ℝ) (c : ℕ) := 48 + (576*D*M^2/n) * c

lemma visits_eq (H : SimpleGraph W) (T : Finset W) (y : W) :
    visits H T y = ∑ x ∈ near H T y, (deg H T x:ℝ) :=
  incidence H T (near H T y)

lemma visits_more (hx : x ∉ T) (H : SimpleGraph W) (y : W) :
    (joint H T y x:ℝ) + visits H T y ≤ visits H (insert x T) y := by
  unfold visits
  rw [sum_insert hx]
  have sub := near_mono H (subset_insert x T) y
  exact add_le_add (Nat.cast_le.mpr (deg_mono H sub _))
    (sum_le_sum (fun _ _ => Nat.cast_le.mpr (deg_mono H sub _)))

lemma few_of_degree {A : Finset W} {L : ℝ} (lp : 0 ≤ L)
    (cap : ∀ x ∈ A, (deg H A x : ℝ) ≤ L) (d : ℕ) :
    FewVisits H A d (d*L) := by
  intro T sub y _ lo
  rw [visits_eq]
  calc
    _ ≤ ∑ _x ∈ near H T y, L := sum_le_sum (fun x hx =>
      (Nat.cast_le.mpr (deg_mono H sub x)).trans (cap x (sub (near_subset hx))))
    _ = (deg H T y:ℝ) * L := by rw [sum_const,nsmul_eq_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lo) lp

lemma credit_more (host : Host G B n D J) (hx : x ∉ T)
    (H : SimpleGraph W) (y : W) (M : ℝ) :
    credit H T n D M y + due n D M (joint H T y x) ≤ credit H (insert x T) n D M y := by
  have p := host.pos
  have dp := host.dp
  unfold credit due
  rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left (visits_more hx H y)
    (by positivity : 0 ≤ 576*D*M^2/n)]

lemma credit_le (host : Host G B n D J) (q : Capacity n D J M a K d t)
    (sz : #T ≤ t) (cap : visits H T y ≤ K) : credit H T n D M y ≤ n/8 := by
  have p := host.pos
  have dp := host.dp
  have a : 576*D*M^2/n * visits H T y ≤ n/16 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ D*M^2),q.shared]
  unfold credit
  linarith only [a,q.size,show (#T:ℝ) ≤ t by exact_mod_cast sz]

#print axioms visits_eq
#print axioms few_of_degree
#print axioms credit_more
#print axioms credit_le
end Bounds567.Packing
