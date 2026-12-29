import ErdosGraph3.CubeFoldThree

/-!
# The exact deficit from the square-dimension bound

Take p = 2q−1 and m = q−2. Then n = (q+1)², and the signed
degree average is q+1−4p/(p+1)³. For q = 2ᵏ this yields
an odd-square construction with exactly p·2^(n−3k−3)
edges less than the spectral bound.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Fold

open Bounds86.Weights Bounds86.Signing

variable {w v : List ℕ} {m n p q : ℕ}

variable {α : Type} {A : Action α} {C : Word → Bool}

open Bounds86.Chroma

theorem example_three {k : ℕ} (e : p+1 = 2^k) (h : 0 < p) (m : ℕ)
    (t : n = m^2+3*p) :
    ∃ H : Graph n, H ≤ cube n ∧ OddFaces (edgeRule H) ∧ mono H = 0 ∧
      4*(p+1)^3*H.edgeSet.ncard = 2^n*((p+1)^3*n + gain p m) := by
  subst n
  obtain ⟨C,v⟩ := block e
  simpa only [mul_zero,add_zero] using
    (ordinary_three v m h).graph turn_sign (total (m^2+3*p) m h)

theorem parameters (a : p+1 = 2*q) (b : m+2 = q) :
    (q+1)^2 = m^2+3*p ∧ gain p m + 4*p = (p+1)^3*(q+1) := by
  have d : p = 2*m+3 := by omega
  rw [d,← b,gain,show 2*m+3-1 = 2*m+2 by omega]
  constructor <;> ring

theorem width (k : ℕ) : 3*(k+1) ≤ (2^k+1)^2 := by
  have e : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have a := Nat.mul_self_le_mul_self e
  nlinarith only [e,a,Nat.zero_le k]

theorem exact_loss {k E : ℕ} (w : 3*(k+1) ≤ n) (e : p+1 = 2^(k+1))
    (s : gain p m + 4*p = (p+1)^3*(q+1))
    (c : 4*(p+1)^3*E = 2^n*((p+1)^3*n + gain p m)) :
    E + p*2^(n-3*(k+1)) = (n+(q+1))*2^(n-2) := by
  have j : (p+1)^3 * 2^(n-3*(k+1)) = 2^n := by
    rw [e,← pow_mul,mul_comm (k+1),← pow_add,Nat.add_sub_of_le w]
  have l : 4 * 2^(n-2) = 2^n := by
    rw [show 4 = 2^2 by rfl,← pow_add,Nat.add_sub_of_le (by omega)]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*(p+1)^3 by positivity)
  linear_combination c + 4*p*j + (2:ℕ)^n*s - (p+1)^3*(n+(q+1))*l

end Fold

#print axioms Fold.example_three
#print axioms Fold.parameters
#print axioms Fold.width
#print axioms Fold.exact_loss
end Bounds86
