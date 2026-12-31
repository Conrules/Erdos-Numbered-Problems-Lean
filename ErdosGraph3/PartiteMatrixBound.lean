import ErdosGraph3.PartiteMatrixSolve

/-!
# Balanced Zarankiewicz bound with leading coefficient one

The induction proves Nikiforov’s rectangular estimate with
s = k+2. Its diagonal specialization gives the Füredi
coefficient, independent of r.
-/

noncomputable section
namespace Bounds1158.Matrix
open Finset Filter
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x : ℝ}

lemma balance (p : 1 ≤ t) (z : 0 ≤ x) (h : (#R:ℝ) ≤ x^t) (k : ℕ) :
    (#R:ℝ) * (↑(t-1 : ℕ) * x^(t+k)) ≤
      (x^(t-1) + k + 1) * (↑(t-1 : ℕ) * x^(t+(k+1))) := by
  calc
    _ ≤ x^t * (↑(t-1 : ℕ) * x^(t+k)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = x^(t-1) * (↑(t-1 : ℕ) * x^(t+(k+1))) := by
      rw [mul_left_comm,mul_left_comm (x^(t-1)),← pow_add,← pow_add,
        show t-1+(t+(k+1)) = t+(t+k) by omega]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      have := Nat.cast_nonneg (α := ℝ) k
      linarith) (by positivity)

theorem Free.bound (a : Free P R C (k+2) t) (p : 1 ≤ t)
    (z : 0 ≤ x) (h : (#R:ℝ) ≤ x^t) :
    (entries P R C:ℝ) ≤ (x^(t-1)+k)*#C + (↑(t-1 : ℕ):ℝ)*x^(t+k) := by
  induction k generalizing R C with
  | zero => simpa using a.base p z h
  | succ k ih =>
    have w : ∀ i ∈ R, (entries P (R.erase i) (row P C i):ℝ) ≤
        (x^(t-1)+k)*#(row P C i) + (↑(t-1 : ℕ):ℝ)*x^(t+k) := by
      intro i m
      exact ih (a.delete m) ((Nat.cast_le.mpr (card_le_card (erase_subset i R))).trans h)
    rw [Nat.cast_succ,← add_assoc]
    exact solve (by positivity) (by positivity) (by positivity) (quadratic w) (balance p z h k)

theorem balanced (a : Free P R C r r) (p : 2 ≤ r)
    (z : 0 ≤ x) (h : (#R:ℝ) ≤ x^r) :
    (entries P R C:ℝ) ≤ (x^(r-1)+↑(r-2 : ℕ))*#C + (↑(r-1 : ℕ):ℝ)*x^(r+(r-2)) :=
  Free.bound (k := r-2) (by rwa [Nat.sub_add_cancel p]) (by omega) z h

#print axioms balance
#print axioms Free.bound
#print axioms balanced
end Bounds1158.Matrix
