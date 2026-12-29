import ErdosGraph3.CubeFoldGap

/-!
# A family of near-extremal signings in square dimensions

For q = 2ᵏ with k ≥ 1 and n = (q+1)², three Hamming blocks
of length 2q−1 and a weight q−2 give a class of size
(n+q+1)2^(n−2) − (2q−1)2^(n−3k−3). Its complement also
contains no square. The mean signed degree misses √n by
(2q−1)/(2q³), of order 1/n on this sequence.

At q = 4 the numerical value and the use of three length-seven
codes are recorded without proof in section 6 of L. Wang,
https://arxiv.org/abs/2611.14906. The construction here is
verified for the whole family. Optimality is not asserted.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Weights Chroma Signing Fold

theorem erdos_86_three_blocks {k p m n : ℕ} (h : 0 < p) (e : p+1 = 2^k)
    (u : n = m^2+3*p) :
    ∃ H : Graph n, H ≤ cube n ∧ OddFaces (edgeRule H) ∧ mono H = 0 ∧
      4*(p+1)^3*H.edgeSet.ncard = 2^n*((p+1)^3*n + ((p-1)^3*m+6*p^3+6*p)) :=
  example_three e h m u

theorem erdos_86_square_sequence {k n r : ℕ} (h : 1 ≤ k) (a : r = 2^k+1) (e : n = r^2) :
    ∃ H : Graph n, H ≤ cube n ∧ OddFaces (edgeRule H) ∧ mono H = 0 ∧
      H.edgeSet.ncard + (2^(k+1)-1)*2^(n-3*(k+1)) = (n+r)*2^(n-2) := by
  subst n r
  let p := 2^(k+1)-1
  let m := 2^k-2
  have b := Nat.lt_two_pow_self (n := k)
  have c : p+1 = 2^(k+1) := by unfold p; rw [pow_succ]; omega
  have l : p+1 = 2*2^k := by rw [c,pow_succ']
  have v : m+2 = 2^k := by unfold m; omega
  obtain ⟨j,t⟩ := parameters l v
  obtain ⟨H,s,o,u,w⟩ := example_three c (by omega) m j
  exact ⟨H,s,o,u,exact_loss (Fold.width k) c t w⟩

theorem erdos_86_cube25 :
    ∃ H : Graph 25, H ≤ cube 25 ∧ OddFaces (edgeRule H) ∧
      squareCount H = 0 ∧ squareCount (cube 25 \ H) = 0 ∧
      H.edgeSet.ncard = 251199488 ∧ 25*2^24 - H.edgeSet.ncard = 168230912 := by
  obtain ⟨H,h,v,u,e⟩ := erdos_86_square_sequence (n := 25) (k := 2) (r := 5) (by decide) rfl rfl
  obtain ⟨q,s⟩ := Nat.add_eq_zero_iff.mp u
  exact ⟨H,h,v,q,s,by omega,by omega⟩

#print axioms erdos_86_three_blocks
#print axioms erdos_86_square_sequence
#print axioms erdos_86_cube25
end Bounds86
