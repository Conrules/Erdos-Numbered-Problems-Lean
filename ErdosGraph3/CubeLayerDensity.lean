import ErdosGraph3.CubeLayerResidual

/-!
# A quadratic supersaturation inequality with a measured remainder

For density at least 1/2 + ε the fraction of full squares plus
the normalized two-way surplus is at least t², where t can be
taken within (√(2n-1)+1)/n of ε. This does not bound the surplus
of an arbitrary square-free graph from above.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph

variable {n : ℕ} {H : Graph n} {ε t : ℝ}

namespace Layer

theorem choose_rate {x : ℝ} (u : 0 ≤ x) :
    ∃ D : ℕ, 0 < D ∧ x ≤ D ∧ (D : ℝ) ≤ x+1 := by
  let h := exists_nat_gt x
  have a := Nat.find_spec h
  cases w : Nat.find h with
  | zero => rw [w,Nat.cast_zero] at a; linarith
  | succ d =>
    have b : ¬ x < (d : ℝ) := Nat.find_min h (by omega : d < Nat.find h)
    rw [w] at a
    exact ⟨d+1,Nat.succ_pos _,a.le,by rw [Nat.cast_succ]; linarith⟩

theorem dense (h : H ≤ cube n) (hn : 0 < n) (u : 0 ≤ t)
    (r : Real.sqrt (2*n-1) + 1 ≤ (ε-t)*n)
    (e : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    (2 : ℝ)^n * (t*n)^2 ≤ 8 * (squareCount H + (residual H : ℝ)) := by
  obtain ⟨D,p,a,b⟩ := choose_rate (show 0 ≤ t*n/2 by positivity)
  have pow : (2 : ℝ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hn]
  have v : (2 : ℝ)^n * (t*n) ≤
      4*H.edgeSet.ncard - (n + 2*Real.sqrt (2*n-1) + 2*D) * 2^n := by
    rw [pow]
    linarith only [e,mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ (2 : ℝ)^(n-1)),
      mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (2 : ℝ)^(n-1))]
  have l := (mul_le_mul a v (by positivity) (by positivity)).trans (scaled_graph h p)
  linarith only [l]

theorem fraction (h : H ≤ cube n) (hn : 0 < n) (u : 0 ≤ t)
    (r : Real.sqrt (2*n-1) + 1 ≤ (ε-t)*n)
    (e : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    t^2 * squareCount (cube n) ≤ squareCount H + (residual H : ℝ) := by
  have a := mul_le_mul_of_nonneg_left (sub_le_self (n : ℝ) (by norm_num : (0 : ℝ) ≤ 1))
      (by positivity : 0 ≤ (2 : ℝ)^n * n * t^2)
  linarith only [a,dense h hn u r e,congrArg (fun y : ℝ => t^2*y) (all_squares n)]

theorem counterexample (h : H ≤ cube n) (hn : 0 < n) (u : 0 ≤ t)
    (r : Real.sqrt (2*n-1) + 1 ≤ (ε-t)*n)
    (e : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ))
    (q : ¬cycleGraph 4 ⊑ H) :
    t^2 * squareCount (cube n) ≤ (residual H : ℝ) := by
  simpa only [squareCount_zero q,Nat.cast_zero,zero_add] using fraction h hn u r e

end Layer

theorem erdos_86_layers (h : H ≤ cube n) (hn : 0 < n) (u : 0 ≤ t)
    (r : Real.sqrt (2*n-1) + 1 ≤ (ε-t)*n)
    (e : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ))
    (w : (Layer.residual H : ℝ) < t^2 * squareCount (cube n)) :
    cycleGraph 4 ⊑ H :=
  by_contra fun q => w.not_ge (Layer.counterexample h hn u r e q)

#print axioms Layer.dense
#print axioms Layer.fraction
#print axioms Layer.counterexample
#print axioms erdos_86_layers
end Bounds86
