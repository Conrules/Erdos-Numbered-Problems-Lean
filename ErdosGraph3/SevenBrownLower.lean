import ErdosGraph3.SevenBrownHost
import ErdosGraph3.SevenBrownRows
import Mathlib.NumberTheory.Bertrand

/-!
# Lower bounds of order n^(5/3) for fixed forbidden graphs

The lower construction works uniformly for all fixed patterns
with 6l > (k+1)². The balanced cut handles nonbipartite patterns.
Bertrand's postulate supplies a field for every large order.
-/

noncomputable section
namespace Bounds766.Brown
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {n k m p l a b t s : ℕ}
open scoped ENat

theorem test (v : m ≤ n^2/4) {G : SimpleGraph (Fin n)} (h : No33 G)
    (e : m ≤ G.edgeSet.ncard) (dense : (k+1)^2 < 6*l) :
    (m:ℕ∞) ≤ minExtremalNumber n k l := by
  apply all_patterns
  intro H t
  by_contra! bad
  have c : H ⊑ G := by
    by_contra f
    exact bad.not_ge (e.trans (free_le f))
  have b := (h.of_copy c).total (FieldGraph.bipartite_of_fit (bad.trans_le v))
  rw [t,Fintype.card_fin] at b
  exact dense.not_ge b

theorem field_lower (hp : p.Prime) (lp : 2 < p) (v : p^3 ≤ n)
    (dense : (k+1)^2 < 6*l) (fit : l ≤ k.choose 2) :
    p^4*(p-1) ≤ 2*(minExtremalNumber n k l).toNat := by
  obtain ⟨G,h,t⟩ := host hp lp v
  have b : p^4*(p-1) ≤ 2*(n^2/4) := by
    have u : 2*p^4*(p-1)+4 ≤ n^2 := by
      have a : 2*(p-1)+4 ≤ p^2 := by
        have g : 3 ≤ p := lp
        nlinarith only [g,show p-1+1 = p by omega]
      have w := Nat.mul_le_mul_left (p^4) a
      have r : 1 ≤ p^4 := Nat.one_le_pow _ _ (by omega)
      exact (show 2*p^4*(p-1)+4 ≤ (p^3)^2 by linarith only [w,r]).trans
        (Nat.pow_le_pow_left v 2)
    rw [mul_assoc 2 _ (p-1)] at u
    omega
  let m := (p^4*(p-1)+1)/2
  have low : (m:ℕ∞) ≤ minExtremalNumber n k l :=
    test (by unfold m; omega) h (by unfold m; omega) dense
  obtain ⟨H,_,e⟩ := minimum n fit
  have z : m ≤ extremalNumber n H := by exact_mod_cast low.trans e.ge
  rw [← e,ENat.toNat_natCast]
  unfold m at z
  omega

lemma scale (h : 8*100^3 ≤ n) :
    ∃ m, 100 ≤ m ∧ 8*m^3 ≤ n ∧ n < 8*(m+1)^3 ∧ n ≤ 9*m^3 := by
  have ex : ∃ r : ℕ, n < 8*(r+1)^3 := by
    refine ⟨n,?_⟩
    have t := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (n+1)
    omega
  let m := Nat.find ex
  have t : n < 8*(m+1)^3 := Nat.find_spec ex
  have p : 100 ≤ m := by
    by_contra! bad
    exact t.not_ge ((Nat.mul_le_mul_left 8
      (Nat.pow_le_pow_left (show m+1 ≤ 100 by omega) 3)).trans h)
  have a : 8*m^3 ≤ n := by
    have w : ¬n < 8*(m-1+1)^3 := Nat.find_min ex (show m-1 < m by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at w
    omega
  have u : (100*(m+1))^3 ≤ (101*m)^3 :=
    Nat.pow_le_pow_left (by omega) _
  exact ⟨m,p,a,t,by linarith only [t,u,Nat.zero_le (m^3)]⟩

theorem lower_at_scale (p : 100 ≤ m) (v : 8*m^3 ≤ n)
    (dense : (k+1)^2 < 6*l) (fit : l ≤ k.choose 2) :
    m^5 ≤ 2*(minExtremalNumber n k l).toNat := by
  obtain ⟨q,h,a,b⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have t : q^3 ≤ n := (Nat.pow_le_pow_left b 3).trans
    ((show (2*m)^3 = 8*m^3 by ring).le.trans v)
  rw [pow_succ]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left a.le 4) (by omega : m ≤ q-1)).trans
    (field_lower h (by omega) t dense fit)

#print axioms test
#print axioms field_lower
#print axioms scale
#print axioms lower_at_scale
end Bounds766.Brown
