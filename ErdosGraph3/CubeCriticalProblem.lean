import ErdosGraph3.CubeCriticalBoundary

/-!
# The Erdős square-free threshold and the square profile

The quantifiers on the left of erdos_86_iff are those of
https://www.erdosproblems.com/86. This is an equivalence.
It does not prove positivity arbitrarily close to one half.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Critical Shape SimpleGraph Filter

theorem erdos_86_fixed {p : ℝ} :
    (∀ᶠ n : ℕ in atTop, Forces p n) ↔ boundary < p := by
  rcases le_or_gt p 1 with h|h
  · exact (eventually_iff h).trans (Critical.positive h)
  refine iff_of_true ?_ (boundary_unit.trans_lt h)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (forces_iff hn).mpr ((extreme_le n).trans_lt h)

theorem erdos_86_iff :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ H : Graph n,
      H ≤ cube n → (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) → cycleGraph 4 ⊑ H) ↔
      boundary = 1/2 := by
  constructor
  · intro h
    refine le_antisymm ?_ half_le
    by_contra! t
    have e := erdos_86_fixed (p := 1/2 + (boundary - 1/2)) |>.mp
      (h _ (sub_pos.mpr t))
    linarith only [e]
  intro e ε h
  exact erdos_86_fixed.mpr (by rw [e]; exact lt_add_of_pos_right _ h)

theorem erdos_86_profile_iff :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ H : Graph n,
      H ≤ cube n → (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) → cycleGraph 4 ⊑ H) ↔
      ∀ p : ℝ, 1/2 < p → p ≤ 1 → 0 < profile p := by
  rw [erdos_86_iff]
  constructor
  · intro e p t u
    exact (Critical.positive u).mpr (e.symm ▸ t)
  intro h
  refine le_antisymm ?_ half_le
  by_contra! t
  exact lt_irrefl boundary ((Critical.positive boundary_unit).mp (h _ t boundary_unit))

theorem erdos_86_extremal_bounds {n : ℕ} (hn : 0 < n) (p : ℝ) (hp : p ≤ 1) :
    4*(p-extreme n) ≤ ((n:ℝ)-1)*profile p ∧ profile (extreme n)*n ≤ extreme n :=
  ⟨Critical.lower hn hp,Critical.upper hn⟩

#print axioms erdos_86_fixed
#print axioms erdos_86_iff
#print axioms erdos_86_profile_iff
#print axioms erdos_86_extremal_bounds
end Bounds86
