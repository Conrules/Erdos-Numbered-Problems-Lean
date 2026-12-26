import ErdosGraph3.OddMean

/-!
# Charging the maximum to its centre

When the winning denominator is s and the centre is w, all other
terms are cut off at μ(w)/s. In a tie the upper estimate may charge
several centres. Only one is required for the pointwise inequality.
-/

namespace Bounds609.Sample
noncomputable section
open Real Finset

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {L : ℕ}

def den (s : Fin L) : ℝ := s.val + 1
theorem den_pos (s : Fin L) : 0 < den s := by unfold den; positivity
theorem den_le (s : Fin L) : den s ≤ L := by
  unfold den
  exact_mod_cast s.isLt
theorem one_le_den (s : Fin L) : 1 ≤ den s := by
  unfold den
  simp

def amp (μ : V → ℝ) (ξ : V → Fin L) (z : V) : ℝ := μ z / den (ξ z)
def peak (μ : V → ℝ) (ξ : V → Fin L) : ℝ := univ.sup' univ_nonempty (amp μ ξ)
omit [DecidableEq V] in
theorem amp_le_peak (μ : V → ℝ) (ξ : V → Fin L) (z : V) :
    amp μ ξ z ≤ peak μ ξ := Finset.le_sup' _ (mem_univ z)
def score (μ : V → ℝ) (ξ : V → Fin L) : ℝ :=
  ∑ z, reward ((amp μ ξ z / peak μ ξ)^2)
def part (μ : V → ℝ) (w : V) (s : Fin L) (z : V) (j : Fin L) : ℝ :=
  if z = w then (if j = s then exp (3/8) else 0)
  else factor (μ z * den s / μ w) (den j)

omit [Fintype V] [Nonempty V] in
theorem part_nn (μ : V → ℝ) (w : V) (s : Fin L) (z : V) (j : Fin L) :
    0 ≤ part μ w s z j := by
  unfold part
  split
  · split
    · exact (exp_pos _).le
    · exact le_rfl
  · exact factor_nonneg _ _

theorem win (μ : V → ℝ) (hμ : ∃ z, 0 < μ z) (ξ : V → Fin L) :
    exp (score μ ξ) ≤ ∑ w ∈ univ.filter (fun w => 0 < μ w),
      ∑ s : Fin L, ∏ z, part μ w s z (ξ z) := by
  obtain ⟨x,hx⟩ := hμ
  obtain ⟨w,_,hw⟩ := exists_mem_eq_sup' univ_nonempty (amp μ ξ)
  change peak μ ξ = amp μ ξ w at hw
  have hm : 0 < peak μ ξ := lt_of_lt_of_le (div_pos hx (den_pos (ξ x))) (amp_le_peak μ ξ x)
  have ha := den_pos (ξ w)
  have hp : 0 < μ w := by
    rw [hw,amp,lt_div_iff₀ ha] at hm
    simpa using hm
  have one (z : V) :
      exp (reward ((amp μ ξ z / peak μ ξ)^2)) = part μ w (ξ w) z (ξ z) := by
    by_cases hz : z = w
    · subst z
      rw [← hw,div_self hm.ne']
      norm_num [part,reward]
    have hb := den_pos (ξ z)
    have ht : μ z * den (ξ w) / μ w ≤ den (ξ z) := by
      have hl := amp_le_peak μ ξ z
      rw [hw,amp,amp,div_le_div_iff₀ hb ha] at hl
      rw [div_le_iff₀ hp]
      linarith
    rw [part,if_neg hz,factor,if_pos ht,hw,amp,amp]
    have e : μ z / den (ξ z) / (μ w / den (ξ w)) =
        μ z * den (ξ w) / μ w / den (ξ z) := by field_simp
    rw [e]
  rw [score,Real.exp_sum]
  simp_rw [one]
  refine le_trans ?_ (Finset.single_le_sum (f := fun w =>
    ∑ s : Fin L, ∏ z, part μ w s z (ξ z))
    (fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => part_nn _ _ _ _ _)
    (mem_filter.mpr ⟨mem_univ w,hp⟩))
  exact Finset.single_le_sum (f := fun s => ∏ z, part μ w s z (ξ z))
    (fun _ _ => prod_nonneg fun _ _ => part_nn _ _ _ _ _) (mem_univ _)

end
end Bounds609.Sample
