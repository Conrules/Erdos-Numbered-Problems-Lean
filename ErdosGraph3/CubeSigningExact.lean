import ErdosGraph3.CubeSigningSharp

/-!
# Exact two-color values on arithmetic progressions about r²+1

Write r = t·2ᵏ with t positive. For any a ≥ 0 such that
15a ≤ 7·2ᵏ or 2a = 2ᵏ, put n = r²+1 ± 2ta. The maximum
size of one color with no monochromatic square is given
by 8rE+2ⁿ = 2ⁿ(n+2rn+r²). A witness meets every square
in one or three edges. For odd t the divisibility condition
below is necessary and sufficient throughout the central
range |n−(r²+1)| ≤ 14r/15.

The weighted refinements and the bound are based on L. Wang,
https://arxiv.org/abs/2611.14906. The point here is a range
of prescribed weights, going beyond the central and six
neighboring dimensions of Theorem 1.1 there. This does not
determine the unrestricted maximum in Erdős problem 86.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Weights Chroma Signing

theorem erdos_86_two_color_inequality {n r : ℕ} (p : n%2 ≠ r%2)
    {H : Graph n} (h : H ≤ cube n) :
    8*r*H.edgeSet.ncard + 2^n ≤ 2^n*(n+2*r*n+r^2) +
      8*(squareCount H + squareCount (cube n \ H)) :=
  Signing.compare h p

theorem erdos_86_two_color_exact {n r k t a : ℕ} (p : 0 < t) (b : r = t*2^k)
    (q : 15*a ≤ 7*2^k ∨ 2*a = 2^k)
    (e : n = r^2+1+2*(t*a) ∨ n+2*(t*a) = r^2+1) :
    ∃ H : Graph n, H ≤ cube n ∧ OddFaces (edgeRule H) ∧
      squareCount H = 0 ∧ squareCount (cube n \ H) = 0 ∧
      8*r*H.edgeSet.ncard + 2^n = 2^n*(n+2*r*n+r^2) ∧
      ∀ K : Graph n, K ≤ cube n → squareCount K = 0 → squareCount (cube n \ K) = 0 →
        K.edgeSet.ncard ≤ H.edgeSet.ncard := by
  obtain ⟨H,h,o,_,z,j,u⟩ := Signing.build p b q e
  obtain ⟨v,w⟩ := Nat.add_eq_zero_iff.mp z
  exact ⟨H,h,o,v,w,j,fun K l g c => u K l (Nat.add_eq_zero_iff.mpr ⟨g,c⟩)⟩

theorem erdos_86_two_color_iff {n r k t : ℕ} (p : 0 < n) (e : n%2 ≠ r%2)
    (o : Odd t) (b : r = t*2^k)
    (l : 15*n ≤ 15*(r^2+1)+14*r) (u : 15*(r^2+1) ≤ 15*n+14*r) :
    (∃ H : Graph n, H ≤ cube n ∧ mono H = 0 ∧
      8*r*H.edgeSet.ncard + 2^n = 2^n*(n+2*r*n+r^2)) ↔ t ∣ n-1 :=
  criterion p e o b ⟨l,u⟩

theorem erdos_86_two_color_63 :
    ∃ H : Graph 63, H ≤ cube 63 ∧ mono H = 0 ∧ H.edgeSet.ncard = 567*2^58 ∧
      ∀ K : Graph 63, K ≤ cube 63 → mono K = 0 → K.edgeSet.ncard ≤ H.edgeSet.ncard := by
  obtain ⟨H,h,_,_,u,j,w⟩ := Signing.build (n := 63) (r := 8) (k := 3) (t := 1)
    (a := 1) (by decide) rfl (Or.inl (by decide)) (Or.inr rfl)
  unfold Signing.limit at j
  exact ⟨H,h,u,by omega,w⟩

#print axioms erdos_86_two_color_inequality
#print axioms erdos_86_two_color_exact
#print axioms erdos_86_two_color_iff
#print axioms erdos_86_two_color_63
end Bounds86
