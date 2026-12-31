import ErdosGraph3.ShadowAngleTally

/-!
# The average number of completions

An m-edge set contains at most m(m−1) directed angles.
The deficit 6(m−1) therefore gives a factor at most
3(m−2)/m, bounded by 3(k−3)/(k−1) for m < k.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def ratio (κ : ℕ) : ℝ := 3*κ/(κ+2 : ℝ)

lemma ratio_nn (κ : ℕ) : 0 ≤ ratio κ := by unfold ratio; positivity

lemma ratio_le (κ : ℕ) : ratio κ ≤ κ := by
  by_cases d : κ = 0
  · simp [d,ratio]
  have y : 1 ≤ (κ:ℝ) := by exact_mod_cast (show 1 ≤ κ by omega)
  rw [ratio,div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (Nat.cast_nonneg κ : (0:ℝ) ≤ κ) (sub_nonneg.mpr y)]

lemma strict_ratio (p : 2 ≤ κ) : ratio κ < κ := by
  have y : 1 < (κ:ℝ) := by exact_mod_cast (show 1 < κ by omega)
  rw [ratio,div_lt_iff₀ (by positivity)]
  linarith only [mul_pos (show (0:ℝ) < κ by linarith) (sub_pos.mpr y)]

lemma ratio_bound (v : Valid H A) (p : S.Nonempty) (s : #S < κ+3) (r : Credit A S) :
    triples A S ≤ ratio κ * Energy.mass (inside A S) := by
  have y : Energy.mass (inside A S) + #S ≤ (#S:ℝ) * #S := by
    exact_mod_cast inside_size v S
  have i : (#S:ℝ) ≤ (κ:ℝ)+2 := by exact_mod_cast (show #S ≤ κ+2 by omega)
  have b : 1 ≤ (#S:ℝ) := by exact_mod_cast (show 1 ≤ #S from card_pos.mpr p)
  unfold Credit at r
  rw [ratio,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [y,mul_le_mul_of_nonneg_right i (sub_nonneg.mpr b),
    mul_le_mul_of_nonneg_right r (show 0 ≤ (κ:ℝ)+2 by positivity)]

lemma valid_subset (v : Valid H A) : inside A H = A := by
  apply Subset.antisymm (sub_angles _ _)
  rintro ⟨e,f⟩ p
  exact mem_inside.mpr ⟨p,(v.legal p).1,(v.legal p).2.1⟩

lemma row_count (v : Valid H A) :
    Energy.mass A = ∑ e ∈ H, Energy.mass (prior A e H) := by
  have p := inside_sum A H
  rw [valid_subset v] at p
  simpa only [arc_sum] using p

#print axioms ratio_nn
#print axioms ratio_le
#print axioms strict_ratio
#print axioms ratio_bound
#print axioms row_count
end Bounds1178.Angles
