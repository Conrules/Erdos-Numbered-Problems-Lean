import ErdosGraph3.BipartiteCountCheck

/-!
# Finite lower bounds from forbidden stars

We reuse the double covers of the polarity graph and Brown's
graph. The integer test only has to be run at the first edge
count in each interval.
-/

noncomputable section
namespace Bounds766.Count
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown Bounds766.Growth
open scoped Classical

variable {n k l m p : ℕ}

theorem pair_embed (d : Check 1 1 k m) (w : m ≤ l) (hp : p.Prime) (v : 2*p^2 ≤ n) :
    p^2*(p-1) < forcingNumber n k l := by
  obtain ⟨G,b,t,e⟩ := pair_host hp v
  by_contra! bad
  obtain ⟨H,h,g⟩ := force_above (bad.trans e) G rfl
  have u := pair_check d (CosetGraph.pair_of_copy t g) (copy_bipartite b g)
  omega

theorem triple_embed (d : Check 2 2 k m) (w : m ≤ l) (hp : p.Prime)
    (lp : 2 < p) (v : 2*p^3 ≤ n) :
    p^4*(p-1) < forcingNumber n k l := by
  obtain ⟨G,b,t,e⟩ := triple_host hp lp v
  by_contra! bad
  obtain ⟨H,h,g⟩ := force_above (bad.trans e) G rfl
  have u := triple_check d (t.of_copy g) (copy_bipartite b g)
  omega

theorem pair_lower (d : Check 1 1 k m) (w : m ≤ l) (h : 8 ≤ n) :
    n^3 ≤ 32768*(forcingNumber n k l - 1)^2 := by
  obtain ⟨m,t,v,u⟩ := pair_scale h
  obtain ⟨q,p,a,b⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have e := pair_embed d w p (n := n)
    ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left b 2)).trans
      ((show 2*(2*m)^2 = 8*m^2 by ring).le.trans v))
  have f : m^3 ≤ q^2*(q-1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left a.le 2) (by omega)
  have g : m^3 ≤ forcingNumber n k l-1 := by omega
  linarith only [Nat.pow_le_pow_left u 3,Nat.pow_le_pow_left g 2]

theorem triple_lower (d : Check 2 2 k m) (w : m ≤ l) (h : 16*100^3 ≤ n) :
    n^5 ≤ 2476099*(forcingNumber n k l - 1)^3 := by
  obtain ⟨m,t,v,_,u⟩ := scale (n := n/2) (by omega)
  have w' : n ≤ 19*m^3 := by
    have : 1 ≤ m^3 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨q,p,a,b⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have r : 2*q^3 ≤ n := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left b 3)).trans
    ((show 2*(2*m)^3 = 16*m^3 by ring).le.trans (by omega))
  have e := triple_embed d w p (by omega) r
  have f : m^5 ≤ q^4*(q-1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left a.le 4) (by omega)
  have g : m^5 ≤ forcingNumber n k l-1 := by omega
  linarith only [Nat.pow_le_pow_left w' 5,Nat.pow_le_pow_left g 3]

#print axioms pair_embed
#print axioms triple_embed
#print axioms pair_lower
#print axioms triple_lower
end Bounds766.Count
