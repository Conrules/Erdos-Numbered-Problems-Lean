import ErdosGraph3.RatioPascalPrice

/-!
# A uniform bound for consecutive product Ramsey thresholds

Inside the central range use two Pascal rectangles. Outside it,
the entropy estimate is already paid for by the diagonal lower
bound. This argument includes the small orders.
-/

noncomputable section
namespace Bounds627.Pascal
open Finset SimpleGraph Real Filter RamseyGaps Bounds627
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

lemma short_bound (v : 0 < t) (h : s*t ≤ (k+1)^2) (q : 41*t ≤ 2*(k+1)) :
    ((s+t).choose s:ℝ) ≤ (2:ℝ)^(((k+1:ℕ):ℝ)/2) := by
  have u := price (Nat.cast_pos.mpr v : 0 < (t:ℝ))
    (Nat.cast_pos.mpr (Nat.succ_pos k) : 0 < ((k+1:ℕ):ℝ))
    (by exact_mod_cast q) (z := s) (by exact_mod_cast h)
  have g := (tilted s v (Nat.succ_pos k)).trans u
  have pos := Nat.choose_pos (show s ≤ s+t by omega)
  rw [←log_le_log_iff (by positivity) (by positivity),log_rpow (by norm_num)]
  exact g

lemma skew_diag (h : s*t ≤ (k+1)^2) (q : 41*t ≤ 2*(k+1)) :
    R (s+1) (t+1) ≤ 16 * RamseyGaps.diag (k+1) := by
  by_cases i : t = 0
  · have g : R (s+1) (t+1) ≤ 1 := (R_choose s t).trans (by simp [i])
    exact g.trans (Nat.le_trans (positive k k : 1 ≤ RamseyGaps.diag (k+1))
      (Nat.le_mul_of_pos_left _ (by decide)))
  have v := Nat.pos_of_ne_zero i
  have r := short_bound v h q
  have d := r.trans (Spencer.all_orders (Nat.succ_pos k))
  have e : (s+t).choose s ≤ 16*RamseyGaps.diag (k+1) := by exact_mod_cast d
  exact (R_choose s t).trans e

lemma skew (h : s*t ≤ (k+1)^2) (q : 41*t ≤ 2*(k+1)) :
    R (s+1) (t+1) ≤ 16 * P k :=
  (skew_diag h q).trans (Nat.mul_le_mul_left 16 (diag_le k))

lemma step_pair (l : t ≤ s) (h : s*t ≤ (k+1)^2) :
    R (s+1) (t+1) ≤ 42 * P k := by
  rcases le_total (2*(k+1)) (41*t) with v|v
  · exact central l h v
  exact (skew h v).trans (Nat.mul_le_mul_right _ (by decide))

theorem ratio (k : ℕ) : P (k+1) ≤ 42 * P k := by
  apply Finset.sup_le
  rintro ⟨s,t⟩ j
  have h := (mem_pairs.mp j).2.2
  rcases le_total t s with v|v
  · exact step_pair v h
  exact (Blocks.swap_le s t).trans (step_pair v (by rwa [mul_comm]))
#print axioms short_bound
#print axioms skew_diag
#print axioms skew
#print axioms step_pair
#print axioms ratio
end Bounds627.Pascal
