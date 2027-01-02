import ErdosGraph3.LocalGirthMoore

/-!
# A finite average-degree estimate at a chosen scale

The multiplier is one for vertex balls and two for balls
around edges. Use an integer d with m d^k at least the order.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

/-- Permitted multiplier for a radius-k bound in a local forest. -/
def Allow (p k m : ℕ) := (m = 1 ∧ 2*k ≤ p) ∨ (m = 2 ∧ 2*k+1 ≤ p)

lemma Allow.pos (a : Allow p k m) : 0 < m := by
  unfold Allow at a
  omega

theorem Allow.bound (a : Allow p k m) (g : Sparse G S p)
    (f : Floor G S 2) (s : S.Nonempty) :
    (m:ℝ) * (avg G S - 1)^k ≤ (#S:ℝ) := by
  rcases a with ⟨rfl,l⟩|⟨rfl,l⟩
  · simpa using power g f s l
  simpa using twice_power g f s l

theorem average_cap (a : Allow p k m) (g : Sparse G S p)
    (f : Floor G S 2) (s : S.Nonempty) (b : 1 ≤ k) (v : #S ≤ m*d^k) :
    avg G S ≤ (d:ℝ)+1 := by
  have t : (m:ℝ) * (avg G S - 1)^k ≤ (m:ℝ) * (d:ℝ)^k :=
    (a.bound g f s).trans (by exact_mod_cast v)
  have w := le_of_mul_le_mul_left t (Nat.cast_pos.mpr a.pos)
  by_contra! l
  exact (pow_lt_pow_left₀ (by linarith : (d:ℝ) < avg G S - 1)
    (Nat.cast_nonneg _) (by omega : k ≠ 0)).not_ge w

lemma small_degree_bound (a : Allow p k m) (g : Sparse G S p)
    (f : Floor G S 2) (s : S.Nonempty) (b : 1 ≤ k) (v : #S ≤ m*d^k) :
    2 * #(edges G S) ≤ #S * (d+1) := by
  have t := mul_le_mul_of_nonneg_left (average_cap a g f s b v) (positive s).le
  rw [mass_avg G s,mass_eq] at t
  exact_mod_cast t
#print axioms Allow.bound
#print axioms average_cap
#print axioms small_degree_bound
end Bounds667.Growth
