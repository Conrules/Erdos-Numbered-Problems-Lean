import ErdosGraph3.RareIterBalance

/-!
# Combining the two neighbourhood arguments

If the adjusted inner parameter comes from the low-end cutoff,
the greedy cost is already paid. Otherwise use the local core
and the improved parameter inequality.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {X r p q β u γ : ℝ} {d e z : ℕ}

lemma choose_iter (one : 1 ≤ X)
    (cap : (2:ℝ)^100*(d:ℝ)^5 ≤ X^2*(log X)^5)
    (mix : (2:ℝ)^256*(d:ℝ)^10*(e:ℝ)^5 ≤ X^6*(log X)^11*(gain X)^4)
    (hard : ¬ 2916*(d:ℝ)^5 ≤ X^2) :
    ∃ r q β u γ z, min d e ≤ z ∧ Phase X r q β d ∧ Phase X r u γ z ∧
      1024 ≤ log r ∧ (SparseCost X q γ d ∨ IterCost X r q γ d) := by
  obtain ⟨r,size,huge,logbig,lo,top⟩ := dual_base one cap hard
  obtain ⟨q,β,h⟩ := make_phase size huge logbig lo top
  let z := max (min d e) ⌈r^50⌉₊
  have a : min d e ≤ z := le_max_left _ _
  have b : r^50 ≤ (z:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have c : z ≤ d := max_le (min_le_left _ _) (Nat.ceil_le.mpr lo)
  have zz := pow_le_pow_left₀ (Nat.cast_nonneg z : (0:ℝ) ≤ z) (Nat.cast_le.mpr c) 5
  obtain ⟨u,γ,k⟩ := make_phase size huge logbig b
    ((mul_le_mul_of_nonneg_left zz (by positivity : (0:ℝ) ≤ 2^65)).trans top)
  refine ⟨r,q,β,u,γ,z,a,h,k,logbig,?_⟩
  rcases max_choice (min d e) ⌈r^50⌉₊ with hz|hz
  · have l : z ≤ e := le_trans hz.le (min_le_right _ _)
    apply Or.inr
    apply iter_balance h k logbig
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg z) (Nat.cast_le.mpr l) 5)
      (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) 256)
        (pow_nonneg (Nat.cast_nonneg d) 10))).trans mix
  refine Or.inl (mixed_cost h k (padded_cost size huge logbig top ?_))
  change (↑(max (min d e) ⌈r^50⌉₊) : ℝ) ≤ _
  rw [hz]
  have s := one_le_pow₀ h.one (n := 50)
  linarith only [Nat.ceil_lt_add_one (zero_le_one.trans s),s]

#print axioms choose_iter
end Bounds567.Packing.Rare
