import ErdosGraph3.OverlapSpend

/-!
# Joint accounting of movement and occupation

The old occupied set can gain weight when a row is reweighted. Account
for that change together with the new site. This applies to constant
rows as well, with zero movement and no additional discount.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D J M a K : ℝ} {d t : ℕ} {w u : V → ℝ} {P : Law B} {U : Finset V}

lemma mass_insert {r : V → ℝ} {z : V} {b : ℝ} (p : 0 ≤ b) (h : r z ≤ b) (U : Finset V) :
    mass (insert z U) r ≤ mass U r + b := by
  by_cases hz : z ∈ U
  · rw [insert_eq_of_mem hz]
    exact le_add_of_nonneg_right p
  unfold mass
  rw [sum_insert hz,add_comm]
  exact add_le_add_right h _

lemma Law.charge (host : Host G B n D J) (q : Capacity n D J M a K d t)
    (bw : Bounded B w M) (point : ∀ z ∈ B, P.p z * n ≤ 2 * u z) {c : ℕ}
    (cap : overlap B w u ≤ 2*n + 24*D*M^2*c)
    {C C' : ℝ} (pay : C + due n D M c ≤ C') {i j : ℕ}
    {r : V → V → ℝ} {b : ℝ} {f : V → ℝ}
    (small : ∀ z ∈ B, f z ≤ 1) (bn : 0 ≤ b)
    (inc : P.avg (fun z => exp (f z)) ≤ exp b)
    (diag : ∀ z ∈ B, r z z ≤ 2*w z)
    (eq : ∀ z ∈ B, a/n * (mass U (r z) - mass U w) - ((j:ℝ)-i) * cost n J M a = f z - b) :
    P.avg (fun z => spent (insert z U) n J M a j C' (r z)) ≤ spent U n J M a i C w := by
  have ap := (div_pos q.single.ap host.pos).le
  have extra (z : V) (hz : z ∈ B) : 0 ≤ a/n * (2*w z) ∧ a/n * (2*w z) ≤ 1 := by
    obtain ⟨p,v⟩ := bw z hz
    exact ⟨mul_nonneg ap (by positivity),
      (mul_le_mul_of_nonneg_left (by linarith only [v]) ap).trans (q.single_mult host)⟩
  have e := Law.extra small extra bn inc (Law.weight_due host q bw point cap)
  unfold spent
  apply Law.pay e
  intro z hz
  have p := (bw z hz).1
  have more := mass_insert (by positivity) (diag z hz) U
  linarith only [eq z hz,mul_le_mul_of_nonneg_left more ap,mul_le_mul_of_nonneg_left pay ap]

#print axioms Law.charge
end Bounds567.Packing
