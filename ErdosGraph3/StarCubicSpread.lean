import ErdosGraph3.StarCubicIncreasing

/-!
# Propagation of strict positivity along the defect graph

Positive entries of the residual stay positive and two
consecutive positive entries generate a new one. This lets
us apply the trace estimate to paths of arbitrary length.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D X Y : Matrix V V ℝ}
  {i j k : V} {n : ℕ}

omit [DecidableEq V] in
theorem through (x : Good X) (y : Good Y) (i j k : V) :
    X i j * Y j k ≤ (X*Y) i k :=
  single_le_sum (f := fun l => X i l * Y l k)
    (fun l _ => mul_nonneg (x i l) (y l k)) (mem_univ j)

theorem propagate (d : Good D) (e : 0 < Eₙ D n i j) (f : 0 < Eₙ D n j k) :
    0 < Eₙ D (n+1) i k := by
  have g := (good d n).1
  have t := (mul_pos e f).trans_le (through g g i j k)
  have u := (good_I (V := V) (by norm_num : (0:ℝ) ≤ 3)).add g
  have v : 0 < ((3:ℝ) • (1 : Matrix V V ℝ) + Eₙ D n) k k := by
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul]
    linarith [g k k]
  rw [Eₙ,Matrix.smul_apply,smul_eq_mul]
  exact mul_pos (by norm_num) ((mul_pos t v).trans_le (through (g.mul g) u i k k))

theorem diagonal (d : Good D) (n : ℕ) (i : V) : 0 < Eₙ D n i i := by
  induction n with
  | zero =>
    simp only [Eₙ,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.one_apply_eq]
    linarith [d i i]
  | succ n h => exact propagate d h h

theorem persistent (d : Good D) (h : 0 < Eₙ D 0 i j) (n : ℕ) : 0 < Eₙ D n i j := by
  induction n with
  | zero => exact h
  | succ n ih => exact propagate d ih (diagonal d n j)

theorem detected (d : Good D) (h : 0 < Eₙ D n i j) : 0 < Pₙ D (n+1) i j := by
  obtain ⟨u,v⟩ := good d n
  have a : 0 < Pₙ D n i i :=
    lt_of_lt_of_le (show 0 < Pₙ D 0 i i by simp [Pₙ]) (increase d i i (Nat.zero_le _))
  have b := u.scale (by norm_num : (0:ℝ) ≤ 2⁻¹)
  have c : 0 < ((2:ℝ)⁻¹ • Eₙ D n) i j := by
    rw [Matrix.smul_apply,smul_eq_mul]
    exact mul_pos (by norm_num) h
  rw [Pₙ,one_smul,Matrix.mul_add,Matrix.mul_one,Matrix.add_apply]
  exact add_pos_of_nonneg_of_pos (v i j) ((mul_pos a c).trans_le (through v b i i j))

end Lift

#print axioms Lift.propagate
#print axioms Lift.persistent
#print axioms Lift.detected
end Bounds552.Cubic
