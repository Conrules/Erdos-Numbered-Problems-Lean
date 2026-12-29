import ErdosGraph3.ForcingPrice

/-!
# An explicit sufficient host order

No limiting estimate is required. The finite test Cheap
holds for n ≥ 4(s+1) and n > 4^(s+1)t. Balanced parameters
are convenient at the upper endpoint.
-/

noncomputable section
namespace Bounds766
open Finset SimpleGraph
open scoped Classical

variable {n k l m a b : ℕ} {G G' : SimpleGraph (Fin n)}
  {H K : SimpleGraph (Fin k)}

variable {s t d : ℕ} {A : Finset (Fin k)} {B : Finset (Fin n)}

lemma high_cut (h : 4*(s+1) ≤ n) : n^2 ≤ 4*(2*(n^2/4)-n*s) := by
  have t : 4*(n*s)+16 ≤ n^2 := by nlinarith
  omega

theorem cheap_of_order (h : 4*(s+1) ≤ n) (e : 4^(s+1)*t < n) : Cheap n s t := by
  intro bad
  have big := Nat.pow_le_pow_left (high_cut h) (s+1)
  rw [mul_pow] at big
  have low := big.trans (Nat.mul_le_mul_left _ bad)
  have up := Nat.mul_le_mul_left (4^(s+1)) (Nat.mul_le_mul_left (n^s)
    (Nat.mul_le_mul_right t (Nat.descFactorial_le_pow n (s+1))))
  have test : n*(n^s*n^(s+1)) ≤ (4^(s+1)*t)*(n^s*n^(s+1)) := by
    calc
      _ = (n^2)^(s+1) := by rw [← pow_mul]; ring
      _ ≤ _ := low.trans up
      _ = _ := by ring
  have np : 0 < n := by omega
  exact (Nat.not_le_of_lt e) (le_of_mul_le_mul_right test (by positivity))

lemma balanced_parameters (h : 2 ≤ k) :
    (k/2-1+1)+(k-k/2-1+1) = k ∧ k^2/4 = (k/2-1+1)*(k-k/2-1+1) := by
  rw [← half_product]
  have a : k/2-1+1 = k/2 := by omega
  have b : k-k/2-1+1 = k-k/2 := by omega
  rw [a,b]
  exact ⟨by omega,rfl⟩

def sufficientOrder (k : ℕ) : ℕ :=
  max (4*(k/2)) (4^(k/2)*(k-k/2-1)+1)

theorem cheap_balanced (hk : 2 ≤ k) (hn : sufficientOrder k ≤ n) :
    Cheap n (k/2-1) (k-k/2-1) := by
  apply cheap_of_order
  · have := (max_le_iff.mp hn).1
    omega
  · rw [show k/2-1+1 = k/2 by omega]
    exact (max_le_iff.mp hn).2

#print axioms cheap_of_order
#print axioms cheap_balanced
end Bounds766
