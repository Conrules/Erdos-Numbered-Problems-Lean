import ErdosGraph3.PlaneWeightsLow
import ErdosGraph3.PlaneGreedyStart
import ErdosGraph3.PlaneLogUniform

/-!
# An explicit intersection bound for linear families

For every finite linear family of at most n² blocks of
size n ≥ 1, there is a point set meeting each block between
one and e log n − (log (log n + 4))/2 + 14 times. Both
the ground set size and the point degrees are unrestricted.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

theorem integer_uniform (n : ℕ) : Solvable n ⌈target n⌉₊ := by
  intro P L _ _ A h
  have p : (1:ℝ) ≤ n := by exact_mod_cast h.pos
  have r := log_nonneg p
  obtain ⟨k,α,β,a,m,e,l,b,j,c⟩ := steps (show 4 ≤ log n+4 by linarith) p
    (Nat.cast_nonneg (α := ℝ) (Fintype.card P))
  let H := ⌈target n⌉₊
  have v : target n ≤ H := Nat.le_ceil _
  have d : 2 ≤ H := by exact_mod_cast (target_ge p).trans v
  have w : Forecast H (α*n) (walk β (seed H)) := by
    rw [e]
    exact forecast l (by linarith) d
  refine start h w a m (low_start p l b j c v) ?_
  rw [e]
  exact growth (by linarith) l j c

theorem explicit_uniform (n : ℕ) :
    Solvable n (exp 1 * log n - log (log n+4)/2 + 14) := by
  intro P L f t A h
  obtain ⟨S,g⟩ := integer_uniform n P L A h
  have p : (1:ℝ) ≤ n := by exact_mod_cast h.pos
  have u := Nat.ceil_lt_add_one (show 0 ≤ target n by linarith only [target_ge p])
  unfold target at u
  refine ⟨S,g.weaken ?_⟩
  unfold target
  linarith only [u]
#print axioms integer_uniform
#print axioms explicit_uniform
end Bounds1159.Greedy
