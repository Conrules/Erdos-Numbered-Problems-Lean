import ErdosGraph3.GapDensityEndpoint

/-!
# Infinitely many strict factors above the endpoint

The logarithmic count implies that the set of indices
with ratio strictly larger than √2 is unbounded.
-/

noncomputable section
namespace RamseyGaps.Density
open Finset SimpleGraph Real Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

variable {c C : ℝ}

theorem many (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, m < #(jumps √2 n) := by
  have g : Tendsto (fun n : ℕ => ((n:ℝ)+1)/10) atTop atTop := by
    exact Tendsto.atTop_div_const (by norm_num)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have v : 0 ≤ log (576/23) - log √2 := sub_nonneg.mpr
    (log_le_log (by positivity) ((sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)).le)
  have u := (tendsto_log_atTop.comp g).eventually
    (eventually_gt_atTop ((m:ℝ)*(log (576/23) - log √2)))
  filter_upwards [eventually_ge_atTop 17,u] with n h l
  change (m:ℝ)*(log (576/23) - log √2) < log (((n:ℝ)+1)/10) at l
  by_contra! r
  have a := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr r) v
  linarith only [at_endpoint h,a,l,log_pos (by norm_num : (1:ℝ) < 2)]

theorem often : ∃ᶠ k : ℕ in atTop, √2 * (diag k:ℝ) < diag (k+1) := by
  rw [frequently_atTop]
  intro m
  obtain ⟨n,r⟩ := (many m).exists
  have i : ¬jumps √2 n ⊆ range m := by
    intro a
    have l := card_le_card a
    rw [card_range] at l
    exact r.not_ge l
  obtain ⟨j,g,e⟩ := not_subset.mp i
  have h := (mem_filter.mp g).2
  rw [mem_range] at e
  exact ⟨j+1,by omega,h⟩
#print axioms many
#print axioms often
end RamseyGaps.Density
