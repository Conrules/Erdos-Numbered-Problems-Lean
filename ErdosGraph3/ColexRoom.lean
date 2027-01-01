import ErdosGraph3.ColexObstruction
import ErdosGraph3.GapDensityEndpoint

/-!
# An exact result from a one-sided gap

The gap needed is measured by the number of core
vertices incident with the outside, divided by n.
The factor n in the diagonal lower bound absorbs
the additive error in the neighbourhood argument.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

lemma gap_room (l : 180 ≤ n) : (n:ℝ)*2^((n:ℝ)/3) ≤ diag n := by
  have t : (180:ℝ) ≤ n := by exact_mod_cast l
  have v : 10 * (2:ℝ)^((n:ℝ)/3) ≤ 2^((n:ℝ)/2) := by
    calc
      _ ≤ 2^(4:ℝ) * (2:ℝ)^((n:ℝ)/3) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := by
        rw [←Real.rpow_add (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  apply le_trans _ (RamseyGaps.Density.linear_factor (by omega : 18 ≤ n))
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg n)]

def Room (n r : ℕ) :=
  n * R n (n-1) + r * RamseyGaps.diag n ≤ n * RamseyGaps.diag n

theorem Shape.exact [Fintype V] (g : Shape G n r f) (l : 180 ≤ n)
    (s : 128*r ≤ n) (t : 64*f ≤ n) (a : Room n (max 1 r)) :
    diagonalGraphRamsey G ≤ RamseyGaps.diag n := by
  by_contra! b
  have j := g.obstruction l s t b
  unfold Room at a
  rw [show max 1 r = (r-1)+1 by omega] at a
  have v := (Nat.cast_le (α := ℝ)).mpr a
  push_cast at v
  linarith only [v,j,gap_room l]

#print axioms gap_room
#print axioms Shape.exact
end Bounds545
