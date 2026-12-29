import ErdosGraph3.SixPrimeTheta

/-!
# A uniform supply of field orders

Only the interval (540m,660m] is needed for the graph
construction. The conclusion follows because the prime
logarithm sum strictly increases.
-/

noncomputable section
namespace Bounds766.Interval
open Finset Real Chebyshev Filter
open ArithmeticFunction hiding log id
open scoped Classical

variable {m n d N : ℕ}

lemma extract (mn : m ≤ n) (lt : θ m < θ n) :
    ∃ p : ℕ, p.Prime ∧ m < p ∧ p ≤ n := by
  by_contra! bad
  have z : ((Ioc 0 n).filter Nat.Prime) = (Ioc 0 m).filter Nat.Prime := by
    ext p
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨u,v⟩,w⟩
      exact ⟨⟨u,le_of_not_gt fun b => (bad p w b).not_ge v⟩,w⟩
    exact fun r => ⟨⟨r.1.1,r.1.2.trans mn⟩,r.2⟩
  rw [theta,theta,Nat.floor_natCast,Nat.floor_natCast,z] at lt
  exact lt.false

theorem field_prime (hm : 90000 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ 540*m < p ∧ p ≤ 660*m :=
  extract (by omega) (theta_gap hm)

#print axioms field_prime
end Bounds766.Interval
