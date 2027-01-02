import ErdosGraph3.StarPlaneLower
import ErdosGraph3.StarTiny

/-!
# Parsons' upper bound and the prime-power square case

A strict two-step walk bound suffices below a square. At a
square the zero-defect divisibility excludes equality in the
walk count. This includes every n ≥ 2.
-/

noncomputable section
namespace Bounds552.Plane
open Finset SimpleGraph
open scoped Classical

open Real Filter
open scoped Topology
variable {n N q m k d r : ℕ} {x y c ε : ℝ}

theorem at_most (m : ℕ) (i : 2 ≤ m) (b : n ≤ m^2) :
    ramsey n ≤ n+m+1 := by
  apply ramsey_upper (d := m+1) (by omega)
  intro G h f
  let x : Fin (n+m+1) := ⟨0,by omega⟩
  have w : G.degree x * m ≤ #(reach G x) := by
    rw [h.sum_paths,← card_neighborFinset_eq_degree G x,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun y _ => by have := f y; omega
  have e := partition G x
  rw [Fintype.card_fin] at e
  have z : Fintype.card (Fin (n+m+1)) = (m+1)*m+1+0 := by
    rw [Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_right m (f x),Nat.zero_le ((gap G).degree x)]
  have v := (regular h z (by omega) f).tiny (by omega) (by decide)
  have j := Int.le_of_dvd (by norm_num) v
  norm_num at j
  omega

theorem parsons (i : 2 ≤ n) : ramsey n ≤ n + ⌈√(n:ℝ)⌉₊ + 1 := by
  have b : n ≤ ⌈√(n:ℝ)⌉₊^2 := by
    have z := pow_le_pow_left₀ (sqrt_nonneg _) (Nat.le_ceil √(n:ℝ)) 2
    rw [sq_sqrt (Nat.cast_nonneg _)] at z
    exact_mod_cast z
  exact at_most _ (by nlinarith) b

theorem squares (h : IsPrimePow q) : ramsey (q^2) = q^2+q+1 :=
  le_antisymm (at_most q h.two_le le_rfl)
    (lower h (by rw [sq]) le_rfl)
#print axioms at_most
#print axioms parsons
#print axioms squares
end Bounds552.Plane
