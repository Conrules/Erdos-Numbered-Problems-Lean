import ErdosGraph3.LocalMooreFrame

/-!
# Constraints on the degree-four vertices

There are at least n−8 vertices of degree four. Each has at
most n−13 neighbours of degree four. The second moment with
both endpoints in this class gives a further restriction.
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

lemma Frame.mass (f : Frame G S n) :
    2 * #(edges G S) = n*3 + #(high G S) := by
  rw [← handshake,sum_congr rfl (fun x i => f.degree i),sum_add_distrib,
    mark_sum (high_sub G S),sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,f.size]

lemma Frame.high_bounds (f : Frame G S n) :
    n ≤ #(high G S)+8 ∧ 7*#(high G S)+n*10 ≤ n*n := by
  have a := f.mass
  have b := f.large
  have c := secant f.cap (f.size.symm ▸ (show 5 ≤ n from le_trans (by decide) f.low)
    : 5 ≤ #S) 3
  rw [f.size,a] at c
  omega

lemma Frame.walk_lower (f : Frame G S n) (x : V) :
    3 * deg G S x + deg G (high G S) x ≤ row G S S x :=
  restricted_lower G S (high G S) x (high_sub _ _) fun _ i => (f.degree i).ge

lemma Frame.neighbours (f : Frame G S n) (i : x ∈ high G S) :
    deg G (high G S) x + 13 ≤ n := by
  have t := f.walk_lower x
  have b := f.walks (high_sub G S i)
  rw [(high_def.mp i).2] at t
  omega

lemma totals (G : SimpleGraph V) (S : Finset V) :
    ∑ x ∈ high G S, deg G S x = #(high G S)*4 := by
  rw [sum_congr rfl (fun x i => (high_def.mp i).2),sum_const,smul_eq_mul]

theorem Frame.second (f : Frame G S n) :
    (∑ x ∈ S, (deg G (high G S) x)^2) + #(high G S) +
      (∑ x ∈ high G S, deg G (high G S) x) ≤
        #(high G S)*4 + #(high G S)*#(high G S) := by
  have a := restricted f.cap (high_sub G S) fun _ i => f.clear (high_sub G S i)
  rwa [totals] at a
#print axioms Frame.mass
#print axioms Frame.high_bounds
#print axioms Frame.neighbours
#print axioms Frame.second
end Bounds667.Moore
