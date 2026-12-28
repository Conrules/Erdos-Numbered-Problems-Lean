import ErdosGraph3.PackGain
import ErdosGraph3.PackDrift

/-!
# The role of squared codegrees

For a test set U with scale R, it suffices that the sum of squared degrees
into U is at most J R². We use R = n for all sites and R = D for a red
neighbourhood. This includes the centre of the neighbourhood in the sum.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D J M a : ℝ} {d t : ℕ} {w : V → ℝ} {P : Law B} {U : Finset V}

lemma Host.all_walks (h : Host G B n D J) :
    ∑ z ∈ B, (deg G B z : ℝ)^2 ≤ J*n^2 := by
  calc
    _ ≤ ∑ _z ∈ B, D^2 :=
      sum_le_sum fun z hz => pow_le_pow_left₀ (Nat.cast_nonneg _) (h.red z hz) _
    _ = n*D^2 := by rw [sum_const,nsmul_eq_mul,h.size]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h.spread h.pos.le]

lemma Law.Light.second (h : P.Light G n D M) (host : Host G B n D J)
    (q : Room n D J M a d t) (bw : Bounded B w M) (sub : U ⊆ B)
    {R r : ℝ} (slope : r^2 * R^2 = a^2)
    (walks : ∑ z ∈ B, (deg G U z : ℝ)^2 ≤ J*R^2) :
    r^2 * P.avg (fun z => (P.loss G w U z)^2) ≤ cost n J M a := by
  have p := host.pos
  have m := q.mp
  have sq : P.avg (fun z => (P.loss G w U z)^2) ≤ (2*M/n)*(2*M)^2*(J*R^2) := by
    calc
      _ ≤ ∑ z ∈ B, (2*M/n)*(2*M)^2*(deg G U z:ℝ)^2 := by
        apply sum_le_sum
        intro z hz
        obtain ⟨l,b⟩ := (h.safe host q).loss_bound bw sub z
        calc
          _ ≤ (2*M/n)*((deg G U z:ℝ)*(2*M))^2 :=
            mul_le_mul (h.point z hz) (pow_le_pow_left₀ l b 2) (sq_nonneg _) (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left walks (by positivity)
  refine (mul_le_mul_of_nonneg_left sq (sq_nonneg r)).trans_eq ?_
  rw [cost,← slope]
  ring

lemma Law.Light.test (h : P.Light G n D M) (host : Host G B n D J)
    (q : Room n D J M a d t) (bw : Bounded B w M) (sub : U ⊆ B)
    {R r : ℝ} (slope : r^2 * R^2 = a^2)
    (walks : ∑ z ∈ B, (deg G U z : ℝ)^2 ≤ J*R^2)
    (small : ∀ z ∈ B, r * (mass U (P.row G w z) - mass U w) ≤ 1) (b : ℝ) :
    P.avg (fun z => exp (b + r * mass U (P.row G w z))) ≤
      exp (b + r * mass U w) * exp (cost n J M a) := by
  let f (z : V) := mass U (P.row G w z) - mass U w
  have shift (z : V) (_ : z ∈ B) :
      f z = (mass U (P.raised G w) - mass U w) - P.loss G w U z := by
    unfold f
    rw [P.loss_eq]
    ring
  have e := P.drift (b := b + r * mass U w) shift ((h.safe host q).zero w sub)
    small (h.second host q bw sub slope walks)
  apply le_trans _ e
  apply le_of_eq
  refine P.congr (fun z _ => congrArg exp ?_)
  unfold f
  ring

#print axioms Host.all_walks
#print axioms Law.Light.test
end Bounds567.Packing
