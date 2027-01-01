import ErdosGraph3.BookDegreePair

/-!
# Inverting the second moment

An upper bound d(d−1) for t times the number of other
vertices gives a mean degree at most d and hence a lower
bound for the independence number.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open Bounds544.Shearer (deg backward deg_add residual total flip twice)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

variable [Fintype V] [DecidableRel G.Adj]

lemma mean_bound {N X Y A : ℕ} (p : 1 ≤ d) (q : A + d ≤ d^2)
    (u : 2*d*X ≤ Y+N*d^2) (v : Y ≤ X+N*A) : X ≤ N*d := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  by_contra! g
  linarith only [g,u,v,Nat.mul_le_mul_left N q,Nat.mul_le_mul_left c g.le]

theorem Pair.mean (p : Pair G t) (u : 1 ≤ d)
    (v : (Fintype.card V-1)*t + d ≤ d^2) :
    (∑ x, G.degree x) ≤ Fintype.card V*d := by
  apply mean_bound u v _ p.moment
  have l (i : ℕ) : 2*d*i ≤ i^2 + d^2 := by
    nlinarith [sq_nonneg ((i:ℤ) - d)]
  have a := sum_le_sum (s := univ) fun x _ => l (G.degree x)
  rwa [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_univ] at a

theorem Pair.size (p : Pair G t) (g : Limited Gᶜ univ k) (u : 1 ≤ d)
    (v : (Fintype.card V-1)*t + d ≤ d^2) :
    Fintype.card V * f (t+1) d ≤ (k:ℝ) := by
  have a : (∑ x, deg G univ x) ≤ #(@univ V _)*d := by
    simpa only [deg,near_univ,card_neighborFinset_eq_degree,card_univ] using p.mean u v
  simpa only [card_univ] using order p.book g u a
#print axioms mean_bound
#print axioms Pair.mean
#print axioms Pair.size
end Bounds159.Weight
