import ErdosGraph3.SplitMomentTerminal

/-!
# From ordinary masses to the cubic trace

A finite binary tree of ordinary mass tests suffices. At
each branch the linear loss doubles and the slack is multiplied
by 12/5. After four steps the ratio between the slack and the
logarithmic cap has at least doubled.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

variable {S : Type} [Fintype S] {w : S → ℝ}
  {M L E δ θ : ℝ}

namespace Net

variable {N : Net S}

def Tests (w : S → ℝ) : ℕ → Net S → ℝ → ℝ → Prop
  | 0,_,_,_ => True
  | n+1,A,d,t => A.mass w ≤ exp (d+t/20) ∧
    Tests w n A.cols (2*d) (12/5*t) ∧ Tests w n A.rows (2*d) (12/5*t)

theorem schedule (δ : ℝ) (j : 0 ≤ θ) :
    exp (δ+θ/20)^3 * exp (3*(2*δ)+12/5*θ)^2 ≤ exp (3*δ+θ)^5 := by
  rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [j]

theorem descend {n : ℕ} (u : ∀ s, 0 ≤ w s) (v : ∑ s, w s ≤ exp L)
    (p : Cap N L) (d : 0 ≤ δ) (j : 0 ≤ θ)
    (e : 7*L ≤ (6/5)^n*θ) (h : Tests w n N δ θ) :
    N.total w ≤ exp (3*δ+θ) := by
  induction n generalizing N L δ θ with
  | zero =>
    rw [pow_zero,one_mul] at e
    exact (p.terminal u v).trans (exp_le_exp.mpr (by linarith only [d,e]))
  | succ n ih =>
    rw [Tests] at h
    rw [pow_succ] at e
    have k : 7*(2*L) ≤ (6/5)^n*(12/5*θ) := by linarith only [e]
    have f := v.trans p.increase
    have a : 0 ≤ 2*δ := by positivity
    have b : 0 ≤ 12/5*θ := by positivity
    exact N.combine u (exp_pos _) (exp_pos _) (exp_pos _) (schedule δ j) h.1
      (ih f p.up a b k h.2.1) (ih f p.down a b k h.2.2)

end Net

#print axioms Net.schedule
#print axioms Net.descend
end Bounds562.Cubic
