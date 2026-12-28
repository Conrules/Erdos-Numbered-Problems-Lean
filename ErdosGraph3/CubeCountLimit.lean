import ErdosGraph3.CubeCountTower

/-!
# Growing exact-count budgets in Erdős 86

Write L(n) for the triple iterated integer logarithm to base two.
At fixed positive excess one may use floor((L(n)-B)/4) exact
subset counts on each pair, for a constant B. The counts may be
read jointly, even if the sets overlap. The error allowance stays
positive as the query budget tends to infinity.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Palette
open Filter

def log3 (n : ℕ) := Nat.log 2 (Nat.log 2 (Nat.log 2 n))

def queries (N n : ℕ) := (log3 n - shift N) / 4

theorem tower_lower {n t : ℕ} (v : tower t ≤ n) : t ≤ log3 n :=
  Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide)
    (Nat.le_log_of_pow_le (by decide) v))

theorem tower_upper {n t : ℕ} (p : 0 < t) (v : t ≤ log3 n) : tower t ≤ n := by
  have a := (Nat.log_pos_iff.mp (p.trans_le v)).1
  have b := (Nat.log_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) a)).1
  have c := (Nat.log_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) b)).1
  have h : 2^t ≤ Nat.log 2 (Nat.log 2 n) :=
    (Nat.pow_le_pow_right (by decide) v).trans (Nat.pow_log_le_self _ (by omega))
  have u : 2^(2^t) ≤ Nat.log 2 n :=
    (Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_log_le_self _ (by omega))
  exact (Nat.pow_le_pow_right (by decide) u).trans (Nat.pow_log_le_self _ (by omega))

theorem size_queries {n N : ℕ} (v : tower (shift N) ≤ n) : size N (queries N n) ≤ n := by
  apply (size_tower N (queries N n)).trans
  have b := tower_lower v
  have p : 0 < shift N := by unfold shift; omega
  apply tower_upper (by omega)
  unfold queries
  omega

theorem grows (N : ℕ) : Tendsto (queries N) atTop atTop := by
  apply tendsto_atTop.2
  intro r
  filter_upwards [eventually_ge_atTop (tower (4*r + shift N))] with n hn
  have t := tower_lower hn
  unfold queries
  omega

end Palette

open SimpleGraph Filter

theorem erdos_86_growing_counts (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ Tendsto (Palette.queries N) atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ cube n → Palette.Queries N (Palette.queries N n) univ (edgeRule H) →
      (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) → cycleGraph 4 ⊑ H := by
  obtain ⟨N,l⟩ := exists_nat_gt (6/ε)
  have t : 0 < (N : ℝ) := lt_trans (by positivity) l
  have p : 0 < N := by exact_mod_cast t
  refine ⟨N,p,Palette.grows N,?_⟩
  filter_upwards [eventually_ge_atTop (Palette.tower (Palette.shift N))] with n hn H h a e
  exact (erdos_86_count_queries p (Palette.size_queries hn) h a ((div_lt_iff₀ he).mp l).le e).2

#print axioms Palette.size_queries
#print axioms Palette.grows
#print axioms erdos_86_growing_counts
end Bounds86
