import ErdosGraph3.CubeCriticalExtremal

/-!
# A finite criterion for positive square density

For each fixed edge threshold p at most one, positive
limiting square density is equivalent to forcing a square
in a single positive dimension. It then forces a positive
proportion of the squares in all sufficiently large dimensions.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Critical

open Bounds86.Dense Bounds86.Shape

variable {m n : ℕ} {f : Rules (Fin n)} {g : Rules (Fin m)} {p q s : ℝ}

open Bounds86.Rate SimpleGraph
variable {i j : Fin n} {x : Finset (Fin n)} {H : Graph n}

open Filter

def Forces (p : ℝ) (n : ℕ) :=
  ∀ H : Graph n, H ≤ cube n → p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) → cycleGraph 4 ⊑ H

theorem forces_iff (hn : 0 < n) : Forces p n ↔ extreme n < p := by
  constructor
  · intro u
    obtain ⟨K,h,b,v⟩ := extreme_graph hn
    by_contra! t
    exact b (u K h ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right t (Nat.cast_nonneg _)) (by positivity)).trans v))
  intro t H h v
  by_contra z
  exact t.not_ge (cap hn h z v)

theorem finite_positive (hp : p ≤ 1) (hn : 0 < n) (u : Forces p n) : 0 < profile p := by
  have t := mul_pos (by norm_num : (0:ℝ) < 4) (sub_pos.mpr ((forces_iff hn).mp u))
  have e := t.trans_le (Critical.lower hn hp)
  exact pos_of_mul_pos_right e (sub_nonneg.mpr (by exact_mod_cast hn))

theorem positive_eventually (hp : p ≤ 1) (v : 0 < profile p) :
    ∀ᶠ n : ℕ in atTop, Forces p n := by
  filter_upwards [eventually_ge_atTop 2,large 1 (half_pos v)] with n hn l
  intro H h e
  have u := Shape.lower (by omega) hp h e l
  have w := mul_pos (show 0 < profile p-profile p/2 by linarith) (square_pos hn)
  exact cycle_of_positive_squares (by exact_mod_cast w.trans_le u)

theorem positive_iff (hp : p ≤ 1) :
    0 < profile p ↔ ∃ n : ℕ, 0 < n ∧ extreme n < p := by
  refine ⟨fun v => ?_,?_⟩
  · obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop 1).and (positive_eventually hp v)).exists
    exact ⟨n,hn,(forces_iff hn).mp h⟩
  rintro ⟨n,hn,t⟩
  exact finite_positive hp hn ((forces_iff hn).mpr t)

theorem zero_iff (hp : p ≤ 1) : profile p = 0 ↔ ∀ n : ℕ, 0 < n → p ≤ extreme n := by
  have e : profile p = 0 ↔ ¬0 < profile p := by
    rw [not_lt]
    exact ⟨Eq.le,fun h => le_antisymm h (profile_nn hp)⟩
  rw [e,positive_iff hp]
  push Not
  rfl

theorem eventually_iff (hp : p ≤ 1) : (∀ᶠ n : ℕ in atTop, Forces p n) ↔ 0 < profile p := by
  refine ⟨fun w => ?_,positive_eventually hp⟩
  obtain ⟨n,hn,t⟩ := ((eventually_ge_atTop 1).and w).exists
  exact finite_positive hp hn t

end Critical

#print axioms Critical.forces_iff
#print axioms Critical.finite_positive
#print axioms Critical.positive_iff
#print axioms Critical.zero_iff
#print axioms Critical.eventually_iff
end Bounds86
