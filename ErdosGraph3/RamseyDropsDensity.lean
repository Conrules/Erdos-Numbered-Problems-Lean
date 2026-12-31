import ErdosGraph3.RamseyDropsFraction

/-!
# A natural density criterion for the existence part of Erdős 77

Besides convergence at powers of two it suffices that, for every
positive tolerance, the tripling comparison fails on a set of
natural density zero. These two conditions are also necessary.
-/

noncomputable section
namespace RamseyGaps.Drops
open Finset Real Filter RamseyGaps.Inverse RamseyGaps.Mesh
open scoped Topology
open scoped Classical

variable {i j k l m n a b d J K : ℕ} {x y u v w z r ε : ℝ}

lemma rare_of_noDrop (h : NoDrop (slope diag)) : rare := by
  intro ε p
  obtain ⟨K,g⟩ := eventually_atTop.1 (h ε p)
  have f (N : ℕ) : exceptions ε N ⊆ range K := by
    intro n i
    apply mem_range.mpr
    exact lt_of_not_ge fun w => (mem_filter.mp i).2.not_ge (g n w)
  have t := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K:ℝ)
  rw [mul_zero] at t
  refine tendsto_const_nhds.squeeze t (fun n => ?_) (fun n => ?_)
  · unfold fraction
    positivity
  have v := card_le_card (f n)
  rw [card_range] at v
  rw [←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr v) (by positivity)

theorem density (r : ℝ) :
    Tendsto (fun n : ℕ => (diag n:ℝ) ^ (1/(n:ℝ))) atTop (𝓝 (exp r)) ↔
    Dyadic (slope diag) r ∧ rare := by
  rw [ramsey]
  exact and_congr_right fun _ => ⟨rare_of_noDrop,of_rare⟩

theorem existence :
    (∃ t : ℝ, Tendsto (fun n : ℕ => (diag n:ℝ) ^ (1/(n:ℝ))) atTop (𝓝 t)) ↔
    (∃ r : ℝ, Dyadic (slope diag) r) ∧ rare := by
  constructor
  · rintro ⟨t,h⟩
    have e := limit_lower diagonal le_rfl (by norm_num) h
    have v : 0 < t := lt_of_lt_of_le (exp_pos _) e
    obtain ⟨u,g⟩ := (density (log t)).mp (by rwa [exp_log v])
    exact ⟨⟨_,u⟩,g⟩
  rintro ⟨⟨r,l⟩,g⟩
  exact ⟨_,(density r).mpr ⟨l,g⟩⟩
#print axioms rare_of_noDrop
#print axioms density
#print axioms existence
end RamseyGaps.Drops
