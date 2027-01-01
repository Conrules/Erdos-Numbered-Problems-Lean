import ErdosGraph3.TreeEditsScale

/-!
# The exponent bound for arbitrary uniformities

The estimate holds simultaneously for every positive uniformity,
including uniformities growing with the desired clique size.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

variable {I : Type} {e : V → V → I} {α β δ ε x y : ℝ}

lemma high_power (w : Marks S F ⌊exp x⌋₊) (u : F ⊆ S.powersetCard r)
    (l : 0 < r) (p : 0 < #S) (a : log 2 ≤ x) (b : 2*x ≤ log #S)
    (d : log 8 + 2*x ≤ ε*log #S) :
    ((#S:ℝ)^(1-ε))^r ≤ #F := by
  let t := ⌊exp x⌋₊
  obtain ⟨i,j⟩ := room a b p
  have q : 2 ≤ t := i
  have z : ((2*t:ℕ):ℝ) ≤ (#S:ℝ)^ε := calc
    _ ≤ 2*exp x := by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (exp_pos _).le) (by norm_num)
    _ = exp (log 2+x) := by rw [exp_add,exp_log (by norm_num)]
    _ ≤ _ := by
      rw [rpow_def_of_pos (by positivity),mul_comm (log _)]
      apply exp_le_exp.mpr
      linarith only [a,d,log_nonneg (by norm_num : (1:ℝ) ≤ 8)]
  have g := polynomial w u l (by change t < 2*t; omega) j
  have h : (#S)^r ≤ #F*(2*t)^r := (Nat.le_mul_of_pos_left _ (by change 0 < 2*t-t; omega)).trans g
  apply le_of_mul_le_mul_right _ (pow_pos (rpow_pos_of_pos (by positivity : (0:ℝ) < #S) ε) r)
  rw [←mul_pow,←rpow_add (by positivity),sub_add_cancel,rpow_one]
  calc
    _ ≤ (#F:ℝ)*((2*t:ℕ):ℝ)^r := by exact_mod_cast h
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z _) (by positivity)

#print axioms high_power
end Bounds564.Edits
