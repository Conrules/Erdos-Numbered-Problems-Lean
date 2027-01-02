import ErdosGraph3.StarCubicOddRange
import Mathlib.Tactic.IntervalCases

/-!
# Exact values for binary powers with even integer square root

This proves the family in Alcántara's Corollary, including
q=16. The factorization argument removes the upper gap
condition for powers of two. The result at degree 36 and
the remainder of its admissible interval are included in
the preceding upper bound.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace EvenDegree
variable {j k q m : ℕ}

theorem upper (odd : Odd m) (large : 31 ≤ m)
    (lo : (2*j)^2 ≤ m+1) (hi : m+1+5 ≤ (2*j+1)^2) :
    ramsey (m^2+3) ≤ m^2+m+4 ∧ force4 (m^2+m+4) ≤ m+1 := by
  have g (G : SimpleGraph (Fin (m^2+m+4))) (b : Thin G) (p : ∀ x, m+1 ≤ G.degree x) :
      False := by
    have n : Near G m 3 := regular b (by rw [Fintype.card_fin]; ring) (by omega) p
    exact no_odd n odd large lo hi
  exact ⟨ramsey_upper (d := m+1) (by omega) g,force4_upper g⟩

lemma factor {a : ℕ} (o : Odd a) (e : a ∣ 2^k) : a = 1 := by
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp e
  by_cases b : i = 0
  · rw [b,pow_zero]
  have f : Even ((2:ℕ)^i) := Even.pow_of_ne_zero even_two b
  obtain ⟨l,hl⟩ := f
  obtain ⟨r,hr⟩ := o
  omega

lemma gap_square (l : 4 ≤ k) (b : 2^k < (2*j+1)^2) :
    2^k+5 ≤ (2*j+1)^2 := by
  have d : 8 ∣ (2:ℕ)^k := pow_dvd_pow 2 (by omega : 3 ≤ k)
  have u : (2*j+1)^2 % 8 = 1 := by
    rcases Nat.even_or_odd j with ⟨t,ht⟩ | ⟨t,ht⟩
    · rw [ht,show (2*(t+t)+1)^2 = 8*(2*t^2+t)+1 by ring]
      omega
    rw [ht,show (2*(2*t+1)+1)^2 = 8*(2*t^2+3*t+1)+1 by ring]
    omega
  by_contra! e
  have a : (2:ℕ)^k = 4*j*(j+1) := by
    rw [show (2*j+1)^2 = 4*j*(j+1)+1 by ring] at b e u
    omega
  have w : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) l
  have y : 2 ≤ j := by
    by_contra! v
    interval_cases j <;> norm_num at a
    omega
  rcases Nat.even_or_odd j with hj | hj
  · have v := factor (k := k) hj.add_one (by rw [a]; exact dvd_mul_left ..)
    omega
  have v := factor (k := k) hj (by rw [a,mul_assoc,mul_left_comm];exact dvd_mul_right ..)
  omega

theorem exact_binary (l : 4 ≤ k) (e : q = 2^k) (lo : (2*j)^2 ≤ q)
    (hi : q < (2*j+1)^2) :
    ramsey ((q-1)^2+3) = (q-1)*q+4 ∧ force4 ((q-1)*q+4) = q := by
  by_cases v : k = 4
  · subst k
    subst q
    exact ⟨value_228,degree_244⟩
  have u : 32 ≤ q := e.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k)
  have a : q-1+1 = q := by omega
  have o : Odd (q-1) := by
    obtain ⟨b,c⟩ := (show Even q from e.symm ▸ Even.pow_of_ne_zero even_two (by omega))
    exact ⟨b-1,by omega⟩
  have w := gap_square (j := j) l (by rwa [← e])
  rw [← e] at w
  obtain ⟨p,r⟩ := upper (j := j) o (by omega) (by omega) (by omega)
  have t : (q-1)*q+4 = (q-1)^2+(q-1)+4 := by nlinarith
  rw [← t] at p r
  rw [a] at r
  exact ⟨p.antisymm (column_ramsey (by omega) e (by omega : 3 < q)),
    r.antisymm (column_threshold (by omega) e (by omega : 4 < q))⟩

end EvenDegree
#print axioms EvenDegree.upper
#print axioms EvenDegree.gap_square
#print axioms EvenDegree.exact_binary
end Bounds552.Cubic
