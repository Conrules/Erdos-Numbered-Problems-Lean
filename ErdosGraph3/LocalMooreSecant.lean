import ErdosGraph3.LocalMooreMoment

/-!
# A linear inequality for integer degrees

The line joining consecutive squares lies below the square
at every integer. Choosing degrees three and four yields an
edge cap of 2n−5 from five through twelve vertices.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

lemma integer (d k : ℕ) : (2*d+1)*k ≤ k^2 + d*(d+1) := by
  rcases le_or_gt k d with h|h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  nlinarith

theorem secant (h : Limit G 4 3) (a : 5 ≤ #S) (d : ℕ) :
    (2*d+1)*(2*#(edges G S)) + #S ≤ #S * #S + #S*(d*(d+1)) := by
  have v := sum_le_sum (s := S) fun x _ => integer d (deg G S x)
  rw [← mul_sum,handshake,sum_add_distrib,sum_const,smul_eq_mul] at v
  linarith only [v,second h a]

theorem twelve (h : Limit G 4 3) (l : 5 ≤ n) (u : n ≤ 12) :
    Limit G n (2*n-5) := by
  intro S i
  have a := secant h (show 5 ≤ #S by omega) 3
  rw [i] at a
  have b : n*n+60 ≤ 17*n := by
    have z : (0:ℤ) ≤ (n-5:ℤ)*(12-n) := mul_nonneg (by omega) (by omega)
    zify
    linarith only [z]
  by_contra! g
  have v : 2*n-4 ≤ #(edges G S) := by omega
  omega
#print axioms integer
#print axioms secant
#print axioms twelve
end Bounds667.Moore
