import ErdosGraph3.RareDualScale

/-!
# Choosing the smaller price without a lower cutoff

Only the outer parameter needs to be above the direct greedy
range. The second degree bound can be zero. If it exceeds d we
use the bound already available by restriction.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {X r p q β u γ : ℝ} {d e z : ℕ}

lemma find_dual (one : 1 ≤ X)
    (cap : (2:ℝ)^100*(d:ℝ)^5 ≤ X^2*(log X)^5)
    (mix : (2:ℝ)^240*(d:ℝ)^10*(e:ℝ)^5 ≤ X^6*(log X)^11) :
    2916*(d:ℝ)^5 ≤ X^2 ∨
      ∃ r q β u γ z, min d e ≤ z ∧ Phase X r q β d ∧ Phase X r u γ z ∧
        SparseCost X q γ d := by
  by_cases easy : 2916*(d:ℝ)^5 ≤ X^2
  · exact Or.inl easy
  obtain ⟨r,size,huge,logbig,lo,top⟩ := dual_base one cap easy
  obtain ⟨q,β,h⟩ := make_phase size huge logbig lo top
  let z := max (min d e) ⌈r^50⌉₊
  have a : min d e ≤ z := le_max_left _ _
  have b : r^50 ≤ (z:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have c : z ≤ d := max_le (min_le_left _ _) (Nat.ceil_le.mpr lo)
  have zz := pow_le_pow_left₀ (Nat.cast_nonneg z : (0:ℝ) ≤ z) (Nat.cast_le.mpr c) 5
  obtain ⟨u,γ,k⟩ := make_phase size huge logbig b
    ((mul_le_mul_of_nonneg_left zz (by positivity : (0:ℝ) ≤ 2^65)).trans top)
  refine Or.inr ⟨r,q,β,u,γ,z,a,h,k,mixed_cost h k ?_⟩
  rcases max_choice (min d e) ⌈r^50⌉₊ with hz|hz
  · have l : z ≤ e := le_trans hz.le (min_le_right _ _)
    have m : (2:ℝ)^163*(d:ℝ)^10*(e:ℝ)^5 ≤ X^6*(log r)^11 := by
      rw [show log X = 128*log r by rw [size,log_pow]; norm_num] at mix
      linarith only [mix]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg z) (Nat.cast_le.mpr l) 5)
      (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) 163)
        (pow_nonneg (Nat.cast_nonneg d) 10))).trans m
  exact padded_cost size huge logbig top (by
    change (↑(max (min d e) ⌈r^50⌉₊) : ℝ) ≤ _
    rw [hz]
    have s := one_le_pow₀ h.one (n := 50)
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans s),s])

#print axioms find_dual
end Bounds567.Packing.Rare
