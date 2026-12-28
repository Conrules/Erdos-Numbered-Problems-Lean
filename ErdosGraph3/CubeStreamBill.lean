import ErdosGraph3.CubeStreamTotal

/-!
# Converting excess bias to a global pair cost

Use a common scale equal to the dimension divided by N times
an upper bound for the mean number of parts. Cancellations in
the summed tangent inequality recover the same constant as on
a single fixed large set.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

variable {V : Type*} [LinearOrder V] [Fintype V] {I : Finset V}
  {N R : ℕ} {f : Rules V} {w : V → V → ℝ} {z : ℝ}

open Window

variable {C : Type*} {c : Finset V → V → C} {F : V → V → Finset V → ℝ}

theorem Controls.many (p : Partition I c) (q : Controls N R I c f F)
    (h : ∀ i j x, 0 ≤ F i j x) {r : ℝ} (hr : 0 < r) (m : colors I c ≤ r)
    (hp : 0 < N) (l : 2 * (R : ℝ) * (N * r) ≤ I.card)
    (b : 12 * (I.card : ℝ) ≤ N * (∑ i ∈ I, bias f i)) :
    (I.card : ℝ)^2 ≤ 4 * (N : ℝ)^2 * R * r * bill F I := by
  let t := (I.card : ℝ) / (N * r)
  have n : 0 < (N : ℝ) * r := by positivity
  have e : t * ((N : ℝ)*r) = I.card := div_mul_cancel₀ _ n.ne'
  have g : 2 * (R : ℝ) ≤ t := (le_div_iff₀ n).mpr l
  have tn : 0 ≤ t := by dsimp [t]; positivity
  have d : 3*t*I.card ≤ 2*N*t^2*r + 4*(N : ℝ)*R*bill F I := by
    refine le_trans ?_ ((q.total p h g).trans (add_le_add
      (mul_le_mul_of_nonneg_left m (by positivity)) le_rfl))
    exact mul_le_mul_of_nonneg_left (by linarith only [b]) (by positivity)
  have a : t*I.card ≤ 4*(N : ℝ)*R*bill F I := by
    linarith only [d,congrArg (fun y => t*y) e]
  have w := mul_le_mul_of_nonneg_right a n.le
  linarith only [w,congrArg (fun y => y * (I.card : ℝ)) e]

theorem budget_exact (h : Control I f w) (hp : 0 < N) (nn : ∀ i j, 0 ≤ w i j) :
    Budget N I f (fun i j => ((N : ℝ)^2 / 2) * w i j) := by
  intro J t a K s L u d i hi j hj
  refine (h K (s.trans t) L (u.trans t) d i hi j hj).trans ?_
  have b := a i (s hi) j (u hj) (d i hi j hj).ne
  have v := (le_add_of_nonneg_right (mul_nonneg
    (by positivity : 0 ≤ (N : ℝ)^2/2) (nn j i))).trans b
  rw [le_div_iff₀ (by positivity)]
  linarith only [v]

end Stream

#print axioms Stream.Controls.many
#print axioms Stream.budget_exact
end Bounds86
