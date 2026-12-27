import ErdosGraph3.BoxEarlier
import ErdosGraph3.BoxLower
import Mathlib.Topology.MetricSpace.Sequences

/-!
# A lower-bound family for Erdős 609 with dimension o(r_n)

Let r_n = Z n 1 be the number of colours from Zhu's recurrence.
For every fixed positive integer A and all sufficiently large n,
already floor(r_n/A) colours suffice on 2^k+1 vertices for a
colouring with shortest monochromatic odd cycle at least 2n+1,
where k is the number of colours used. More generally, the same
conclusion holds at every k satisfying r_n ≤ A k.

The comparison is with the dimension of a construction. This is
not a determination of the order of f. The code dimension ratio
also vanishes relative to any choice from the earlier recurrence
described in BoxEarlier.
-/

namespace Bounds609.Box
open Filter Topology

noncomputable def dimension (n : ℕ) := sInf {d | Lift n 1 d}

theorem realized {n : ℕ} (hn : 0 < n) : Lift n 1 (dimension n) :=
  Nat.sInf_mem (s := {d | Lift n 1 d}) ⟨_,ordinary hn (by decide)⟩

theorem dimension_le {n d : ℕ} (h : Lift n 1 d) : dimension n ≤ d :=
  Nat.sInf_le (s := {k | Lift n 1 k}) h

theorem small_dimension (A : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, A*dimension n ≤ Z n 1 := by
  obtain ⟨N,hN⟩ := saving A
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨d,hd,he⟩ := hN n hn
  exact (Nat.mul_le_mul_left A (dimension_le hd)).trans he

theorem ratio_zero :
    Tendsto (fun n : ℕ => (dimension n:ℝ) / Z n 1) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A,hA⟩ := exists_nat_gt (1/ε)
  have hp : 0 < (A:ℝ) := lt_trans (by positivity) hA
  obtain ⟨N,hN⟩ := small_dimension A
  refine eventually_atTop.2 ⟨N,?_⟩
  intro n hn
  have hz : 0 < (Z n 1:ℝ) := by exact_mod_cast Z_pos n 1
  have hd : (A:ℝ) * dimension n ≤ Z n 1 := by exact_mod_cast hN n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt (b := 1/(A:ℝ)) ?_ ?_
  · rw [div_le_div_iff₀ hz hp]
    linarith
  rw [div_lt_iff₀ hp]
  rw [div_lt_iff₀ hε] at hA
  linarith

theorem all_large (A : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, Z n 1 ≤ A*k → 2*n+1 ≤ f k := by
  obtain ⟨N,hN⟩ := small_dimension A
  refine ⟨N+1,?_⟩
  intro n hn k hk
  have hp : 0 < A := by
    by_contra! ha
    have := Z_pos n 1
    rw [show A = 0 by omega,zero_mul] at hk
    omega
  exact (realized (by omega : 0 < n)).lower (by omega)
    (Nat.le_of_mul_le_mul_left ((hN _ (by omega)).trans hk) hp)

theorem floor_bound {A : ℕ} (hA : 0 < A) :
    ∃ N : ℕ, ∀ n ≥ N, 2*n+1 ≤ f (Z n 1 / A) := by
  obtain ⟨N,hN⟩ := small_dimension A
  refine ⟨N+1,?_⟩
  intro n hn
  have he := hN n (by omega)
  rw [mul_comm] at he
  exact (realized (by omega : 0 < n)).lower (by omega) ((Nat.le_div_iff_mul_le hA).mpr he)

theorem earlier_bound {A : ℕ} (hA : 0 < A) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k, Earlier n 1 k → 2*n+1 ≤ f (k/A) := by
  obtain ⟨N,hN⟩ := versus_earlier A
  refine ⟨N+1,?_⟩
  intro n hn k hk
  obtain ⟨d,hd,he⟩ := hN n (by omega)
  have hu := he k hk
  rw [mul_comm] at hu
  exact hd.lower (by omega) ((Nat.le_div_iff_mul_le hA).mpr hu)

#print axioms ratio_zero
#print axioms all_large
#print axioms floor_bound
#print axioms earlier_bound
end Bounds609.Box
