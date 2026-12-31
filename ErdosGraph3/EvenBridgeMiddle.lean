import ErdosGraph3.EvenBridgeSteps

/-!
# Two splits between 2B and 4B

Choose the first split in the ratio 3:5 below 12B/5 and
1:1 otherwise. Split the larger part in the ratio 1:2
below 3B and 1:1 above it. These choices keep the cost
below 1.508 n^(2/3) throughout the interval.
-/

noncomputable section
namespace Bounds555.Bridge
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {a b k m n p q r s B N : ℕ} {x y z : ℝ}

open Filter Real
open scoped Topology

lemma Ready.middle (h : Ready N) (v : 3*N ≤ B) (b : BaseCase B)
    (j : 2*B ≤ n) (u : n < 4*B) : Fits n (1508/1000*mass n) := by
  have t := mass_nn n
  by_cases p : 5*n < 12*B
  · have g : mass B ≤ 629961/1000000*mass n :=
      mass_scale (a := 2) (b := 1) (by decide) (by norm_num) (by omega) (by norm_num)
    have i : mass (3*n/8) ≤ 520021/1000000*mass n :=
      mass_scale (a := 8) (b := 3) (by decide) (by norm_num) (by omega) (by norm_num)
    have l : mass (5*n/8/3) ≤ 351431/1000000*mass n :=
      mass_scale (a := 24) (b := 5) (by decide) (by norm_num) (by omega) (by norm_num)
    apply (h.eighths (n := n) (by omega) (h.third (by omega) (b.fit (by omega)))).weaken
    unfold slack
    linarith only [g,i,l,t]
  by_cases r : n < 3*B
  · have g : mass B ≤ 557861/1000000*mass n :=
      mass_scale (a := 12) (b := 5) (by decide) (by norm_num) (by omega) (by norm_num)
    have l : mass (n/2/3) ≤ 302854/1000000*mass n :=
      mass_scale (a := 6) (b := 1) (by decide) (by norm_num) (by omega) (by norm_num)
    apply (h.half (n := n) (by omega) (h.third (by omega) (b.fit (by omega)))).weaken
    unfold slack
    linarith only [g,l,t,mass_half n]
  have g : mass B ≤ 480750/1000000*mass n :=
    mass_scale (a := 3) (b := 1) (by decide) (by norm_num) (by omega) (by norm_num)
  have l : mass (n/2/2) ≤ 396851/1000000*mass n :=
    mass_scale (a := 4) (b := 1) (by decide) (by norm_num) (by omega) (by norm_num)
  apply (h.half (n := n) (by omega) (h.half (by omega) (b.fit (by omega)))).weaken
  unfold slack
  linarith only [g,l,t,mass_half n]
#print axioms Ready.middle
end Bounds555.Bridge
