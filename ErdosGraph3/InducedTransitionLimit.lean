import ErdosGraph3.InducedTransitionRelative
import Mathlib.Data.Nat.Log
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The missing-edge asymptotic in Erdős 614

Twice the maximum number of missing edges divided by
2n + max(k²,n) tends to one uniformly above the explicit
threshold. Exact values in general remain open.
-/

noncomputable section
namespace Bounds614.Scale
open Finset SimpleGraph Real
open scoped Classical

open Bounds614.Balls (minimum omitted)
open Filter
open scoped Topology
variable {n k r : ℕ}

def bits (n : ℕ) := Nat.log 2 n + 1

def ratio (n k : ℕ) : ℝ := 2*(omitted n k : ℝ) / scale n k

lemma accuracy (s : k+1 ≤ n) (a : n < 2^r) (p : Series.threshold r ≤ k+2)
    {ε : ℝ} (u : 0 < ε) (b : 1/ε < r+1) : dist (ratio n k) 1 < ε := by
  obtain ⟨l,h⟩ := relative s a p
  have x : (r:ℝ)*scale n k ≤ (r+1)*(2*(omitted n k:ℝ)) := by exact_mod_cast l
  have y : (r+1:ℝ)*(2*(omitted n k:ℝ)) ≤ (r+2)*scale n k := by exact_mod_cast h
  have v : 0 < scale n k := by unfold scale; omega
  have w : 0 < (scale n k : ℝ) := by exact_mod_cast v
  have e := mul_lt_mul_of_pos_right ((div_lt_iff₀ u).mp b) w
  have j : 0 < (r:ℝ)+1 := by positivity
  rw [ratio,Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ w]
    apply lt_of_mul_lt_mul_left _ j.le
    linarith only [x,e]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ w]
  apply lt_of_mul_lt_mul_left _ j.le
  linarith only [y,e]

/-- Let n tend to infinity and allow k to vary. The logarithm-squared
threshold suffices throughout, with no assumption on n/k². -/
theorem asymptotic {ι : Type} {F : Filter ι} {N K : ι → ℕ}
    (h : Tendsto N F atTop) (s : ∀ᶠ i in F, K i+1 ≤ N i)
    (p : ∀ᶠ i in F, Series.threshold (bits (N i)) ≤ K i+2) :
    Tendsto (fun i => ratio (N i) (K i)) F (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε u
  obtain ⟨b,r⟩ := exists_nat_gt (1/ε)
  filter_upwards [h.eventually (eventually_ge_atTop (2^b)),s,p] with i m j l
  have a : N i < 2^bits (N i) := Nat.lt_pow_succ_log_self (by decide) _
  have y : b < bits (N i) := by
    by_contra! q
    exact a.not_ge ((Nat.pow_le_pow_right (by decide) q).trans m)
  exact accuracy j a l u (r.trans (by exact_mod_cast show b < bits (N i)+1 by omega))

theorem erdos614_asymptotic {K : ℕ → ℕ} (s : ∀ᶠ n in atTop, K n+1 ≤ n)
    (p : ∀ᶠ n in atTop, Series.threshold (Nat.log 2 n+1) ≤ K n+2) :
    Tendsto (fun n => (2*((n.choose 2 - minimum n (K n) : ℕ) : ℝ)) /
      (2*n + max ((K n:ℝ)*(K n)) n)) atTop (𝓝 1) := by
  have w := asymptotic (N:=fun n => n) tendsto_id s p
  simpa [ratio,omitted,scale] using w

#print axioms accuracy
#print axioms asymptotic
#print axioms erdos614_asymptotic
end Bounds614.Scale
