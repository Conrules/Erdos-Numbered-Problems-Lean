import ErdosGraph3.CubeSigningDivisibility

/-!
# The exact maximum in the arithmetic family

The witness has odd squares. The comparison covers all
two-colorings without a monochromatic square, including
colorings with squares that have two edges of each color.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Signing

open Bounds86.Weights Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {n r : ℕ} {i j : Fin n} {x : Finset (Fin n)} {f : Word → ℤ}
  {g : Rules (Fin n)} {H : Graph n}

variable {t k a : ℕ}

def Sharp (n r : ℕ) := ∃ H : Graph n, H ≤ cube n ∧ mono H = 0 ∧
  8*r*H.edgeSet.ncard + 2^n = Signing.limit n r

def Near (n r : ℕ) :=
  15*n ≤ 15*(r^2+1)+14*r ∧ 15*(r^2+1) ≤ 15*n+14*r

theorem maximum (p : 0 < r) (e : n%2 ≠ r%2)
    (j : 8*r*H.edgeSet.ncard + 2^n = Signing.limit n r)
    {K : Graph n} (h : K ≤ cube n) (u : mono K = 0) : K.edgeSet.ncard ≤ H.edgeSet.ncard := by
  have t := compare h e
  rw [u,mul_zero,add_zero,← j] at t
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right t) (by positivity)

theorem build (p : 0 < t) (b : r = t*2^k) (q : 15*a ≤ 7*2^k ∨ 2*a = 2^k)
    (e : Around r (t*a) n) :
    ∃ H : Graph n, H ≤ cube n ∧ OddFaces (edgeRule H) ∧ Short r (edgeRule H) ∧
      mono H = 0 ∧ 8*r*H.edgeSet.ncard + 2^n = Signing.limit n r ∧
      ∀ K : Graph n, K ≤ cube n → mono K = 0 → K.edgeSet.ncard ≤ H.edgeSet.ncard := by
  subst r
  obtain ⟨H,h,o,g,u,j⟩ := attain (Weights.family p q e)
  exact ⟨H,h,o,g,u,j,fun _ h₁ h₂ => maximum (by positivity) (around_parity e) j h₁ h₂⟩

theorem criterion (p : 0 < n) (e : n%2 ≠ r%2) (o : Odd t)
    (b : r = t*2^k) (l : Near n r) : Sharp n r ↔ t ∣ n-1 := by
  have f : t ∣ r := ⟨_,b⟩
  constructor
  · rintro ⟨H,_,_,j⟩
    exact necessary o f j
  intro d
  obtain ⟨a,q⟩ := spacing p e o f d
  have v : 0 < t := by obtain ⟨i,hi⟩ := o; omega
  have u : 15*a ≤ 7*2^k := by
    apply Nat.le_of_mul_le_mul_left _ v
    rw [mul_left_comm t 15 a,mul_left_comm t 7,← b]
    unfold Near at l
    unfold Around at q
    omega
  obtain ⟨H,h,_,_,z,j,_⟩ := build v b (Or.inl u) q
  exact ⟨H,h,z,j⟩

end Signing

#print axioms Signing.maximum
#print axioms Signing.build
#print axioms Signing.criterion
end Bounds86
