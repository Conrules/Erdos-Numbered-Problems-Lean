import ErdosGraph3.SkewUpperCeiling

/-!
# The unrounded remainder tends to zero

The elementary tests used for the ceiling hold eventually for each
fixed positive A.
-/

noncomputable section
namespace Bounds563.Upper
open Finset Real Filter Bounds563.Entropy Bounds563.Balance
open scoped Classical

variable {m n k b d : ℕ} {α p q c A D u v x y z r ε : ℝ}

open scoped Topology

lemma log_terms (a : 0 < A) (d : ℕ) :
    Tendsto (fun x : ℝ => log (A*x)^d / x) atTop (𝓝 0) := by
  have l : Tendsto (fun x : ℝ => A*x) atTop atTop := tendsto_id.const_mul_atTop a
  have w := (tendsto_pow_log_div_mul_add_atTop (1/A) 0 d (by positivity)).comp l
  refine w.congr fun x => ?_
  simp only [Function.comp_apply,add_zero,←mul_assoc,one_div,inv_mul_cancel₀ a.ne',one_mul]

lemma vanishes (a : 0 < A) : Tendsto (remainder A) atTop (𝓝 0) := by
  have t := ((log_terms a 1).const_mul (A+3/2)).add ((log_terms a 0).const_mul 4)
  rw [mul_zero,mul_zero,add_zero] at t
  refine t.congr fun x => ?_
  unfold remainder
  ring

lemma product (a : 0 < A) :
    Tendsto (fun x => log (A*x) * remainder A x) atTop (𝓝 0) := by
  have t := ((log_terms a 2).const_mul (A+3/2)).add ((log_terms a 1).const_mul 4)
  rw [mul_zero,mul_zero,add_zero] at t
  refine t.congr fun x => ?_
  unfold remainder
  ring

theorem eventually_regular (a : 0 < A) : ∀ᶠ x in atTop, regular A x := by
  have l : Tendsto (fun x : ℝ => log (A*x)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.const_mul_atTop a)
  filter_upwards [eventually_ge_atTop (2:ℝ),l.eventually_ge_atTop 2,
    (log_terms a 1).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    (product a).eventually (gt_mem_nhds (show (0:ℝ) < 2 by norm_num))] with x j u v s
  have p : 0 < x := by linarith
  refine ⟨p,u,?_,s.le⟩
  rw [pow_one,div_lt_iff₀ p] at v
  linarith only [j,v]
#print axioms log_terms
#print axioms vanishes
#print axioms product
#print axioms eventually_regular
end Bounds563.Upper
