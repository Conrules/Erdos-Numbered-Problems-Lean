import ErdosGraph3.LocalSpherePolynomial

/-!
# A common scale for the order and average degree

Take the largest integer whose h-th power fits the upper
budget from the distance layer. Doubling it covers both
the average degree and the (h+1)-st root of the order.
-/

noncomputable section
namespace Bounds667.Sphere
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Growth (Floor increase)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u v w : V} {n N m k p q r t a b d i j h K : ℕ}

lemma integral_scale (l : 1 ≤ h) (a : d^h ≤ m) (b : p^h ≤ m) (t : 1 ≤ m) :
    ∃ u, d ≤ u ∧ p ≤ u ∧ 1 ≤ u ∧ u^h ≤ m ∧ m < (2*u)^h := by
  have e : ∃ i : ℕ, m < i^h := by
    refine ⟨m+1,lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by omega) l)⟩
    rw [pow_one]
    exact Nat.lt_succ_self _
  let v := Nat.find e
  have j : m < v^h := Nat.find_spec e
  have c (x : ℕ) (w : x^h ≤ m) : x < v := by
    by_contra! z
    exact j.not_ge ((Nat.pow_le_pow_left z h).trans w)
  have r := c 1 (by simpa using t)
  refine ⟨v-1,by have := c d a;omega,by have := c p b;omega,by omega,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min e (show v-1 < v by omega))
  exact j.trans_le (Nat.pow_le_pow_left (by omega) h)

theorem scale_degree (a : Fit p r k h) (l : 1 ≤ h) (w : 1 ≤ K)
    (e : (d+1)^h ≤ factor p k h * K) (s : n ≤ K*(d+1)) :
    ∃ u, d+1 ≤ u ∧ p ≤ u ∧ u^h ≤ factor p k h * K ∧ n ≤ (2*u)^(h+1) := by
  have b : p^h ≤ factor p k h * K := by
    have j := a.pos
    unfold factor
    rw [mul_assoc]
    exact (Nat.pow_le_pow_left (by omega) h).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have t : K ≤ factor p k h * K := Nat.le_mul_of_pos_left _ a.factor_pos
  obtain ⟨u,i,v,_,z,g⟩ := integral_scale l e b (w.trans t)
  refine ⟨u,i,v,z,?_⟩
  rw [pow_succ]
  exact s.trans (Nat.mul_le_mul (t.trans g.le) (by omega))

#print axioms integral_scale
#print axioms scale_degree
end Bounds667.Sphere
