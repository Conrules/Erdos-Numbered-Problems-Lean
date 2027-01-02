import ErdosGraph3.StarCubicSpread
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Detecting whole defect components by positive entries

The iteration eventually detects every ordered pair joined
by a defect path, even when the path is arbitrarily long.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {i j k : V} {n : ℕ}

omit [Fintype V] in
theorem adj_good (G : SimpleGraph V) [DecidableRel G.Adj] : Good (M G) := by
  intro x y
  simp only [M,adjMatrix_apply]
  split <;> norm_num

theorem initial (h : G.Adj i j) : 0 < Eₙ (M G) 0 i j := by
  simp [Eₙ,h.ne,M,adjMatrix_apply,h]

theorem path (w : G.Reachable i j) : ∃ n, 0 < Eₙ (M G) n i j := by
  rw [reachable_iff_reflTransGen] at w
  induction w with
  | refl => exact ⟨0,diagonal (adj_good G) 0 i⟩
  | tail _ e ih =>
    obtain ⟨m,h⟩ := ih
    exact ⟨m+1,propagate (adj_good G) h (persistent (adj_good G) (initial e) m)⟩

theorem strong (w : G.Reachable i j) : ∃ n, ∀ m, n ≤ m → 0 < Pₙ (M G) m i j := by
  obtain ⟨r,t⟩ := path w
  exact ⟨r+1,fun _ h => (detected (adj_good _) t).trans_le (increase (adj_good G) i j h)⟩

theorem trace_lower {X : Matrix V V ℝ} (p : Good X) (a : G.Adj i j) :
    X j i ≤ (M G * X).trace := by
  have v := through (adj_good G) p i j i
  rw [M,adjMatrix_apply,if_pos a,one_mul] at v
  exact v.trans (single_le_sum (f := fun k => (M G * X) k k)
    (fun k _ => ((adj_good G).mul p) k k) (mem_univ i))

theorem vanishes (h : Near G 19 3) (a : G.Adj i j) (n : ℕ) :
    Pₙ (M (gap G)) n i j = 0 := by
  have d := adj_good (gap G)
  apply le_antisymm _ ((good d n).2 i j)
  by_contra! p
  obtain ⟨s,t⟩ := exists_pow_lt_of_lt_one
    (div_pos p (by norm_num : (0:ℝ) < 400)) (show (1/2:ℝ) < 1 by norm_num)
  have b : s ≤ 2^(n+s) := (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le
  have f := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) b).trans_lt t
  have z := (increase d i j (Nat.le_add_right n s)).trans
    ((trace_lower (good d (n+s)).2 a.symm).trans (trace_upper h (n+s)))
  linarith only [z,f]

theorem separated (h : Near G 19 3) (a : G.Adj i j) : ¬ (gap G).Reachable i j := by
  intro w
  obtain ⟨n,f⟩ := strong w
  exact (f n le_rfl).ne' (vanishes h a n)

end Lift

#print axioms Lift.separated
#print axioms Lift.path
#print axioms Lift.strong
#print axioms Lift.trace_lower
end Bounds552.Cubic
