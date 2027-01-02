import ErdosGraph3.SplitRoleDifference
import Mathlib.Combinatorics.Pigeonhole

/-!
# Polynomial price of testing few roles

The number of terms in the reconstruction is polynomial in the
number of roles when each scope has bounded size. The bound is
uniform in their tag multiplicities.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

variable {I : Type*} {d : ℕ} {s : Finset I}

def tests (s : Finset I) (d : ℕ) := s.powerset.filter (fun u => u.card ≤ d)

theorem tests_card (s : Finset I) (d : ℕ) :
    (tests s d).card ≤ (d+1)*(s.card+1)^d := by
  have sub : tests s d ⊆ (range (d+1)).biUnion (fun i => powersetCard i s) := by
    intro u hu
    obtain ⟨m,n⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le n),
      mem_powersetCard.mpr ⟨mem_powerset.mp m,rfl⟩⟩
  have num (i : ℕ) (hi : i ∈ range (d+1)) : (powersetCard i s).card ≤ (s.card+1)^d := by
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) i).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hi))))
  refine (card_le_card sub).trans ?_
  simpa only [card_range] using card_biUnion_le_card_mul _ _ _ num

theorem diff_le {f : Finset I → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ v ⊆ s, v.card ≤ d → |f v| ≤ M) {u : Finset I} (hu : u ∈ tests s d) :
    |diff f u| ≤ 2^d * M := by
  obtain ⟨p,q⟩ := mem_filter.mp hu
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ u.powerset, M := by
      apply sum_le_sum
      intro v hv
      have t := mem_powerset.mp hv
      simpa [abs_mul,abs_pow] using h v (t.trans (mem_powerset.mp p))
        ((card_le_card t).trans q)
    _ = 2 ^ u.card * M := by simp [card_powerset]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) q) hm

theorem OrderAtMost.test [DecidableEq I] {f : Finset I → ℝ} {M : ℝ}
    (h : OrderAtMost d f) (hm : 0 ≤ M) (b : ∀ v ⊆ s, v.card ≤ d → |f v| ≤ M) :
    |f s| ≤ (d+1:ℝ) * (s.card+1:ℝ)^d * (2^d*M) := by
  have g : ∑ u ∈ tests s d, diff f u = f s := by
    rw [← recover f s]
    apply sum_subset (filter_subset _ _)
    intro u hu hn
    exact h u (lt_of_not_ge (fun k => hn (mem_filter.mpr ⟨hu,k⟩)))
  rw [← g]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun _ hu => diff_le hm b hu)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast tests_card s d

theorem three [DecidableEq I] {f : Finset I → ℝ} {M E : ℝ}
    (h : OrderAtMost 3 f) (hm : 0 ≤ M) (b : ∀ v ⊆ s, v.card ≤ 3 → |f v - E| ≤ M) :
    |f s - E| ≤ 32 * (s.card+1:ℝ)^3 * M := by
  exact ((h.center E).test hm b).trans (by norm_num; ring_nf; exact le_rfl)

#print axioms tests_card
#print axioms three
end Bounds562.Role
