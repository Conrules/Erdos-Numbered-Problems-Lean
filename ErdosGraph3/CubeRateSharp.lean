import ErdosGraph3.CubeRateBand

/-!
# Uniform convergence in the cube square problem

For n ≥ 2 the minimum fraction of complete squares at any
edge threshold p in [0,1] differs from the limiting profile
by between −1/(n−1) and 6/(n−1). The order in n is optimal.
At p = 3/4 and n divisible by four the exact difference is
−9/(16(n−1)). This concerns the supersaturation problem
associated with https://www.erdosproblems.com/86.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Bounds86.Shape

theorem erdos_86_uniform_profile {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (h : 0 ≤ p) (hp : p ≤ 1) :
    (∀ H : Graph n, H ≤ cube n → p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
      (profile p - 1/((n:ℝ)-1))*squareCount (cube n) ≤ (squareCount H : ℝ)) ∧
    (∃ H : Graph n, H ≤ cube n ∧ p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) ∧
      (squareCount H : ℝ) ≤ (profile p + 6/((n:ℝ)-1))*squareCount (cube n)) :=
  ⟨fun _ b e => Rate.lower hn hp b e,Rate.upper hn h hp⟩

theorem erdos_86_profile_error {n d : ℕ} (hd : 0 < d) (e : n = 4*d) :
    ∃ H : Graph n, H ≤ cube n ∧ 8 * H.edgeSet.ncard = 2^n * (3*n) ∧
      (squareCount H : ℝ) =
        (profile (3/4) - (9/16)/((n:ℝ)-1))*squareCount (cube n) ∧
      ∀ K : Graph n, K ≤ cube n → 2^n * (3*n) ≤ 8 * K.edgeSet.ncard →
        squareCount H ≤ squareCount K := by
  obtain ⟨H,h,v,w,m⟩ := erdos_86_three_quarters (n := n) (by omega)
  refine ⟨H,h,v,?_,m⟩
  have a : 16 * (squareCount H : ℝ) =
      3 * (2:ℝ)^n * ((n/4:ℕ):ℝ) * ((n-2*(n/4)-2:ℕ):ℝ) := by exact_mod_cast w
  rw [Nat.cast_sub (by omega : 2 ≤ n - 2*(n/4)),
    Nat.cast_sub (by omega : 2*(n/4) ≤ n),Nat.cast_mul,Nat.cast_ofNat,show n/4 = d by omega] at a
  have b : (d:ℝ) = n / 4 := by
    have t : (n:ℝ) = 4*d := by exact_mod_cast e
    linarith
  rw [b] at a
  have l : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have r := congrArg (fun y => ((9:ℝ)/16 / ((n:ℝ)-1))*y) (all_squares n)
  have u := congrArg (fun y => y*((2:ℝ)^n*n)) (div_mul_cancel₀ ((9:ℝ)/16) (sub_pos.mpr l).ne')
  rw [contact]
  linarith only [a,r,u,all_squares n]

#print axioms erdos_86_uniform_profile
#print axioms erdos_86_profile_error
end Bounds86
