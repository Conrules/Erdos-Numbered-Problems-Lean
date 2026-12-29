import ErdosGraph3.SparseRankCosts

/-!
# A finite lower bound with free choice of scale

The inequalities on δ and c leave at least half of the leading
term after paying both costs. The parameter x is the positive
a-th root of n.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

variable {a b r k n m s t : ℕ} {δ L p c x : ℝ}

lemma combine {D B C R T M Y Z W : ℝ}
    (d : 0 ≤ D) (r : 0 ≤ R) (t : 0 ≤ T) (l : 0 < L) (g : 0 ≤ δ) (j : 1 ≤ c)
    (bulk : c*T*L ≤ D*M)
    (bad : Y ≤ C*(B*T)) (tie : Z ≤ C*(T*c^(a+1)))
    (pay : M-Y*L*δ-16*R*Z ≤ 22*R*L*W)
    (small : 4*D*C*B*δ ≤ 1) (fit : 64*D*R*C*c^a ≤ L) :
    c*T ≤ 44*D*R*W := by
  rw [pow_succ] at tie
  have cp : 0 ≤ c := by linarith
  apply (mul_le_mul_iff_left₀ l).mp
  linarith only [bulk,mul_le_mul_of_nonneg_left pay d,
    mul_le_mul_of_nonneg_right bad (show 0 ≤ D*L*δ by positivity),
    mul_le_mul_of_nonneg_right tie (show 0 ≤ D*R by positivity),
    mul_le_mul_of_nonneg_right fit (show 0 ≤ c*T by positivity),
    mul_le_mul_of_nonneg_right (small.trans j) (show 0 ≤ T*L by positivity)]

structure Params (a b r n : ℕ) (x p δ L c : ℝ) : Prop where
  hx : 1 ≤ x
  root : x^a = n
  prob : 0 ≤ p
  below : p ≤ 1
  factor : p*δ*x^b = c
  weight : Real.exp (-L) = δ
  one : 1 ≤ c
  budget : 16*((a+1:ℕ):ℝ) ≤ L
  room : (p*x^b)^cap r (r+b) ≤ x
  small : 4*(base r:ℝ)*count r (r+b)*cap r (r+b)*δ ≤ 1
  fit : 64*(base r:ℝ)*((a+1:ℕ):ℝ)*count r (r+b)*c^a ≤ L

theorem finite_bound (t : 0 < b) (d : ¬a ∣ b) (hn : 0 < n) (en : 2*r ≤ n)
    (u : Params a b r n x p δ L c) :
    ∃ I ⊆ ambient r n, Strict a b r (r+b) I ∧
      c*unitSize r b n x ≤ 44*(base r:ℝ)*((a+1:ℕ):ℝ)*#I := by
  have z : 0 < L := (show 0 < 16*((a+1:ℕ):ℝ) by positivity).trans_le u.budget
  have g : 0 < δ := (Real.exp_pos _).trans_eq u.weight
  have w : δ ≤ 1 := u.weight.symm.le.trans (Real.exp_le_one_iff.mpr (by linarith))
  have j : 1 ≤ p*x^b := calc
    1 ≤ c := u.one
    _ = p*x^b*δ := by rw [← u.factor]; ring
    _ ≤ p*x^b := mul_le_of_le_one_right
      (mul_nonneg u.prob (pow_nonneg (zero_le_one.trans u.hx) _)) w
  obtain ⟨I,i,f,h⟩ := sample_bound (r := r) (ambient r n) u.prob u.below d t u.budget u.weight
  refine ⟨I,i,f,?_⟩
  exact combine (by positivity) (by positivity) (unit_pos hn (zero_lt_one.trans_le u.hx) r b).le
    z g.le u.one (bulk en u.hx u.factor z.le g.le u.prob)
    (strict_cost (ambient_uniform ..) hn u.hx u.root u.prob j u.room)
    (tight_cost (ambient_uniform ..) hn u.hx u.root u.one u.factor t) h u.small u.fit

#print axioms combine
#print axioms finite_bound
end Bounds766.Rank
