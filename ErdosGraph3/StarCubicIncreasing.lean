import ErdosGraph3.StarCubicResidual

/-!
# Monotone entrywise lower certificates

The inverse-square-root iterates increase entrywise.
This also follows without a choice of eigenbasis.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {D X Y : Matrix V V ℝ}

def Good (X : Matrix V V ℝ) : Prop := ∀ i j, 0 ≤ X i j

omit [DecidableEq V] in
lemma Good.mul (u : Good X) (v : Good Y) : Good (X*Y) :=
  fun i j => sum_nonneg fun k _ => mul_nonneg (u i k) (v k j)

omit [Fintype V] in
lemma good_I {c : ℝ} (h : 0 ≤ c) : Good (c • (1 : Matrix V V ℝ)) := by
  intro i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split <;> simp [h]

omit [Fintype V] [DecidableEq V] in
lemma Good.add (u : Good X) (v : Good Y) : Good (X+Y) :=
  fun i j => add_nonneg (u i j) (v i j)

omit [Fintype V] [DecidableEq V] in
lemma Good.scale (u : Good X) {c : ℝ} (h : 0 ≤ c) : Good (c • X) :=
  fun i j => mul_nonneg h (u i j)

theorem good (d : Good D) (n : ℕ) : Good (Eₙ D n) ∧ Good (Pₙ D n) := by
  induction n with
  | zero =>
    rw [Eₙ,Pₙ]
    exact ⟨((good_I (by norm_num : (0:ℝ) ≤ 6)).add d).scale (by norm_num),
      good_I (by norm_num)⟩
  | succ n ih =>
    obtain ⟨r,s⟩ := ih
    rw [Eₙ,Pₙ]
    exact ⟨((r.mul r).mul ((good_I (by norm_num : (0:ℝ) ≤ 3)).add r)).scale (by norm_num),
      s.mul ((good_I (by norm_num : (0:ℝ) ≤ 1)).add (r.scale (by norm_num)))⟩

theorem increase (d : Good D) (i j : V) : Monotone (fun n => Pₙ D n i j) := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨r,s⟩ := good d n
  change Pₙ D n i j ≤ Pₙ D (n+1) i j
  rw [Pₙ,one_smul,Matrix.mul_add,Matrix.mul_one,Matrix.add_apply]
  exact le_add_of_nonneg_right ((s.mul (r.scale (by norm_num : (0:ℝ) ≤ 2⁻¹))) i j)
end Lift
#print axioms Lift.good
#print axioms Lift.increase
end Bounds552.Cubic
