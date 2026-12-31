import ErdosGraph3.EvenPolaritySix

/-!
# Odd extensions of the prime field

On a field of order p^(2n+1), n+1 iterations of Frobenius
give a square root of Frobenius. In characteristic two this
yields the expansion from q² to q³ vertices.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

theorem root_frob {p n : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [CharP F p]
    (h : Fintype.card F = p^(2*n+1)) (x : F) :
    iterateFrobenius F p (n+1) (iterateFrobenius F p (n+1) x) = x^p := by
  change (x ^ p^(n+1)) ^ p^(n+1) = _
  rw [← pow_mul,← pow_add,show n+1+(n+1) = 2*n+1+1 by omega,pow_succ p,← h,
    pow_mul,FiniteField.pow_card]

def Expand (d m q : ℕ) [NeZero d] :=
  ∀ k : ℕ, Admits d (q^m) k → Admits d (q^(m+1)) (q^m+k)

theorem Suzuki.expand (n : ℕ) : Expand 3 2 (2^(2*n+1)) := by
  let F := GaloisField 2 (2*n+1)
  let : Fintype F := Fintype.ofFinite _
  have v : Fintype.card F = 2^(2*n+1) := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card _ _ (by omega)
  intro k h
  exact Suzuki.step (root_frob v) v h

#print axioms root_frob
#print axioms Suzuki.expand
end Bounds555
