import ErdosGraph3.CubeWeightsTwo

/-!
# The 7/15 range of prescribed coordinates

For q a power of two, one copy of q exposes every positive
integer up to 7q/15. Two, three and four copies then give the
ranges 11q/15, 13q/15 and 14q/15. Splitting a single copy
of 2q into four copies of q closes the induction.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Weights

variable {w v z : List ℕ} {a b c d r n k t : ℕ} {P : ℤ → Prop}

theorem step (k : ℕ) (h : Range [2^k] (7*2^k)) :
    Range [2^k,2^k,2^k,2^k] (14*2^k) := by
  let q := 2^k
  have u : 0 < q := by unfold q; positivity
  have h₂ : Range [q,q] (11*q) :=
    extend h (by change 7*q < 15*q; omega) (two_copies k) (by change 2*(11*q) ≤ 15*q+7*q; omega)
  have h₃ : Range [q,q,q] (13*q) :=
    extend h₂ (by omega) (fun p t => (two_copies k p t).keep q) (by omega)
  intro a ha ta
  exact extend (r := 14*q) h₃ (by change 13*q < 15*q; omega)
    (fun p t => (two_copies k p t).prepend [q,q]) (by change 2*(14*q) ≤ 15*q+13*q; omega) ha ta

theorem span (k : ℕ) : Range [2^k] (7*2^k) := by
  induction k with
  | zero => intro a p t; norm_num at t; omega
  | succ k ih =>
    intro a p t
    rw [pow_succ] at t
    exact (step k ih p (by omega)).before (split k)

theorem prescribe (p : 0 < a) (t : 15*a ≤ 7*2^k ∨ 2*a = 2^k) : Expose [2^k] a := by
  rcases t with h|h
  · exact span k p h
  cases k with
  | zero => norm_num at h
  | succ k =>
    rw [pow_succ] at h
    have e : a = 2^k := by omega
    subst a
    exact (exposed _ k [2^k,2^k]).before (split k)

end Weights

#print axioms Weights.step
#print axioms Weights.span
#print axioms Weights.prescribe
end Bounds86
