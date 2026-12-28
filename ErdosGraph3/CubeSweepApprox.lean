import ErdosGraph3.CubeSweepSharp

/-!
# Uniform estimates for the ordered extremal problem

The estimates hold uniformly in the requested excess ε between
zero and one half. Rounding the number of full directions up
costs at most 2/(n-1) in square fraction.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Sweep

variable {n k : ℕ} {H : Graph n} {ε η : ℝ}

theorem lower_band (hn : 0 < n) (he : 0 ≤ ε) (fe : ε ≤ 1/2)
    (hp : 0 ≤ η) (hh : 40*Real.sqrt n+4 ≤ η*n)
    (h : H ≤ cube n) (s : OrderedRule H)
    (e : (1/2+ε)*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    (4*ε^2-η)*squareCount (cube n) ≤ (squareCount H : ℝ) := by
  by_cases a : ε ≤ η/4
  · have z : 4*ε^2 - η ≤ 0 := by nlinarith only [he,fe,a]
    exact (mul_nonpos_of_nonpos_of_nonneg z (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
  have d : 0 ≤ ε-η/4 := by linarith
  have l : (ε-η/4)*n + 10*Real.sqrt n+1 ≤ ε*n := by linarith only [hh]
  refine le_trans ?_ (erdos_86_ordered_squares hn h s d l e)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right fe hp,sq_nonneg η]

theorem rounding {k n : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (he : 0 ≤ ε) (fe : ε ≤ 1/2) (l : k ≤ 2*ε*n+1) (u : 2 ≤ η*(n-1)) :
    k*(k-1) ≤ (4*ε^2+η)*n*(n-1) := by
  have e : k*(k-1) ≤ (2*ε*n+1)*(2*ε*n) :=
    (mul_le_mul_of_nonneg_left (by linarith only [l] : k-1 ≤ 2*ε*n) hk).trans
      (mul_le_mul_of_nonneg_right l (by positivity))
  have a : 4*ε^2+2*ε ≤ 2 := by nlinarith
  linarith only [e,mul_le_mul_of_nonneg_right (a.trans u) hn]

theorem upper_band (hn : 2 ≤ n) (he : 0 ≤ ε) (fe : ε ≤ 1/2)
    (hh : 2 ≤ η*((n:ℝ)-1)) :
    ∃ H : Graph n, H ≤ cube n ∧ OrderedRule H ∧
      (1/2+ε)*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) ∧
      (squareCount H : ℝ) ≤ (4*ε^2+η)*squareCount (cube n) := by
  let k := ⌈2*ε*n⌉₊
  have t : k ≤ n := Nat.ceil_le.mpr
    (by linarith only [mul_le_mul_of_nonneg_right fe (Nat.cast_nonneg (α := ℝ) n)])
  obtain ⟨H,h,s,a,b⟩ := erdos_86_ordered_examples hn t
  refine ⟨H,h,s,?_,?_⟩
  · have c : (2 : ℝ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [c] at a
    have l : 2*ε*n ≤ (k:ℝ) := Nat.le_ceil _
    linarith only [a,mul_le_mul_of_nonneg_right l (by positivity : (0:ℝ) ≤ 2^(n-1))]
  have l : (k:ℝ) ≤ 2*ε*n+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have w := rounding (Nat.cast_nonneg _) (Nat.cast_nonneg _) he fe l hh
  linarith only [b,mul_le_mul_of_nonneg_left w (by positivity : (0:ℝ) ≤ 2^n),
    congrArg (fun z => (4*ε^2+η)*z) (all_squares n)]

end Sweep

#print axioms Sweep.lower_band
#print axioms Sweep.rounding
#print axioms Sweep.upper_band
end Bounds86
