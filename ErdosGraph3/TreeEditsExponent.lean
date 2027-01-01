import ErdosGraph3.TreeEditsCubic

/-!
# From the alteration estimate to a power bound

If the largest unmarked set has size at most exp x, the exponent
loss is controlled by (log 8 + 2x) / log |S|.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

variable {I : Type} {e : V → V → I} {α β δ ε x y : ℝ}

lemma room (a : log 2 ≤ x) (b : 2*x ≤ log n) (p : 0 < n) :
    2 ≤ ⌊exp x⌋₊ ∧ 2*⌊exp x⌋₊ ≤ n := by
  have h : (2:ℝ) ≤ exp x := by rw [←log_le_iff_le_exp (by norm_num)]; exact a
  constructor
  · exact Nat.le_floor (by push_cast; exact h)
  have v : (2:ℝ)*⌊exp x⌋₊ ≤ n := calc
    _ ≤ exp x * exp x := mul_le_mul h (Nat.floor_le (exp_pos x).le)
      (by positivity) (exp_pos _).le
    _ ≤ n := by
      rw [←exp_add,←two_mul,←le_log_iff_exp_le (by positivity)]
      exact b
  exact_mod_cast v

lemma to_power (p : 0 < n) (v : (t:ℝ) ≤ exp x) (a : log 8 + 2*x ≤ ε*log n)
    (q : (n:ℝ)^3 ≤ 8*m*t^2) : (n:ℝ)^(3-ε) ≤ m := by
  have g : (8:ℝ)*t^2 ≤ exp (ε*log n) := calc
    _ ≤ 8*(exp x)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) v _) (by norm_num)
    _ = exp (log 8 + 2*x) := by
      rw [exp_add,exp_log (by norm_num),two_mul,exp_add,sq]
    _ ≤ _ := exp_le_exp.mpr a
  rw [rpow_sub (by positivity),rpow_ofNat,div_le_iff₀ (by positivity),
    rpow_def_of_pos (by positivity),mul_comm (log _)]
  linarith only [q,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) m)]

theorem exponent (w : Marks S F ⌊exp x⌋₊) (u : F ⊆ S.powersetCard 3)
    (p : 0 < #S) (a : log 2 ≤ x) (b : 2*x ≤ log #S)
    (d : log 8 + 2*x ≤ ε*log #S) : (#S:ℝ)^(3-ε) ≤ #F := by
  obtain ⟨i,j⟩ := room a b p
  exact to_power p (Nat.floor_le (exp_pos _).le) d (cubic w u (by omega) j)

#print axioms room
#print axioms exponent
end Bounds564.Edits
