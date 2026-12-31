import ErdosGraph3.EvenBridgeScale

/-!
# Three split ratios

Use the cost of the smaller part to pay for the crossing
pairs, then recurse on the larger part. Every n between
B/2 and 2B is within one split of the base at B.
-/

noncomputable section
namespace Bounds555.Bridge
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {a b k m n p q r s B N : ℕ} {x y z : ℝ}

open Filter Real
open scoped Topology

lemma Ready.half (h : Ready N) (v : 2*N ≤ n) (l : Fits (n/2) x) :
    Fits n (slack*mass (n/2) + x) :=
  h.split (by omega) le_rfl (by omega) (by omega) l

lemma Ready.third (h : Ready N) (v : 3*N ≤ n) (l : Fits (2*n/3) x) :
    Fits n (slack*mass (n/3) + x) :=
  h.split (by omega) (by omega) (by omega) (by omega) l

lemma Ready.eighths (h : Ready N) (v : 3*N ≤ n) (l : Fits (5*n/8) x) :
    Fits n (slack*mass (3*n/8) + x) :=
  h.split (by omega) (by omega) (by omega) (by omega) l

lemma Ready.small (h : Ready N) (v : 3*N ≤ B) (b : BaseCase B)
    (j : B ≤ 2*n) (u : n < 2*B) : Fits n (1654/1000*mass n) := by
  have t := mass_nn n
  by_cases i : n < B
  · have g : mass B ≤ 158741/100000*mass n :=
      mass_scale (a := 1) (b := 2) (by decide) (by norm_num) (by omega) (by norm_num)
    apply (b.fit i).weaken
    unfold slack
    linarith
  by_cases p : 2*n < 3*B
  · have g : mass B ≤ 1*mass n :=
      mass_scale (a := 1) (b := 1) (by decide) (by norm_num) (by omega) (by norm_num)
    apply (h.third (n := n) (by omega) (b.fit (by omega))).weaken
    unfold slack
    linarith only [g,t,mass_third n]
  have g : mass B ≤ 76315/100000*mass n :=
    mass_scale (a := 3) (b := 2) (by decide) (by norm_num) (by omega) (by norm_num)
  apply (h.half (n := n) (by omega) (b.fit (by omega))).weaken
  unfold slack
  linarith only [g,t,mass_half n]
#print axioms Ready.half
#print axioms Ready.third
#print axioms Ready.eighths
#print axioms Ready.small
end Bounds555.Bridge
