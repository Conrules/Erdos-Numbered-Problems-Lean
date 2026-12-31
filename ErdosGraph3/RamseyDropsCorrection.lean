import ErdosGraph3.RamseyDropsDensity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# A summable one-sided error on the dyadic subsequence

Add the cumulative error to get a bounded sequence that is
nondecreasing on a tail.
-/

noncomputable section
namespace RamseyGaps.Drops
open Finset Real Filter RamseyGaps.Inverse RamseyGaps.Mesh
open scoped Topology
open scoped Classical

variable {i j k l m n a b d J K : ℕ} {x y u v w z r ε : ℝ}

lemma corrected {f e : ℕ → ℝ} (h : ∀ n, f n ≤ v) (g : Summable e)
    (a : ∀ᶠ n in atTop, f n ≤ f (n+1) + e n) :
    ∃ r : ℝ, Tendsto f atTop (𝓝 r) := by
  obtain ⟨K,k⟩ := eventually_atTop.1 a
  let s := fun n => ∑ j ∈ range n, e j
  have b : Tendsto s atTop (𝓝 (∑' j, e j)) := g.hasSum.tendsto_sum_nat
  let F := fun n => f (n+K) + s (n+K)
  have p : Monotone F := by
    apply monotone_nat_of_le_succ
    intro n
    have l := k (n+K) (by omega)
    unfold F s
    rw [show n+1+K = n+K+1 by omega,sum_range_succ]
    linarith only [l]
  obtain ⟨M,u⟩ := b.bddAbove_range
  have t : BddAbove (Set.range F) := by
    refine ⟨v+M,?_⟩
    rintro _ ⟨n,rfl⟩
    exact add_le_add (h _) (u (Set.mem_range_self _))
  have j := (tendsto_atTop_ciSup p t).sub (b.comp (tendsto_add_atTop_nat K))
  refine ⟨(⨆ n, F n) - ∑' j, e j,(tendsto_add_atTop_iff_nat K).mp ?_⟩
  simpa only [F,Function.comp_apply,add_sub_cancel_right] using j

lemma bounded (p : 0 < n) : slope diag n ≤ L 1 + 4 := by
  have j := increment (show 0 < (1:ℕ) by decide) p
  have r : 1 ≤ (n:ℝ) := by exact_mod_cast p
  have q : 0 ≤ L 1 := log_natCast_nonneg _
  change L n / n ≤ _
  rw [div_le_iff₀ (by positivity)]
  rw [Nat.cast_one] at j
  linarith only [j,mul_le_mul_of_nonneg_left r q]
#print axioms corrected
#print axioms bounded
end RamseyGaps.Drops
