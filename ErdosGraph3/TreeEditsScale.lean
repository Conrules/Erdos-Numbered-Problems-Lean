import ErdosGraph3.TreeEditsExponent
import ErdosGraph3.ErdosRadoSlope

/-!
# Uniform room at quadratic depth

The sample size can be chosen uniformly for all depths n above
a fixed multiple of k² and all induced sets of size at least
exp(β n).
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

variable {I : Type} {e : V → V → I} {α β δ ε x y : ℝ}

lemma cost_eventually (a : 0 < α) (d : 0 < δ) (y : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n → y ≤ δ*n := by
  filter_upwards [Bounds562.Rado.absorb (mul_pos d a) y] with k i
  intro n h
  have j : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide) k
  rw [mul_assoc] at i
  exact i.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left j a.le).trans h) d.le)

lemma at_scale (a : 0 < α) (b : 0 < β) (u : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n →
      ∀ m : ℕ, exp (β*n) ≤ m → 0 < m ∧ log 2 ≤ δ*n ∧
        2*(δ*n) ≤ log m ∧ log 8 + 2*(δ*n) ≤ ε*log m := by
  let δ := min (β/2) (ε*β/4)
  have d : 0 < δ := lt_min (by positivity) (by positivity)
  have i : 2*δ ≤ β := by linarith only [show δ ≤ β/2 from min_le_left _ _]
  have j : 4*δ ≤ ε*β := by linarith only [show δ ≤ ε*β/4 from min_le_right _ _]
  refine ⟨δ,d,?_⟩
  filter_upwards [cost_eventually a d (log 2),cost_eventually a (by positivity : 0 < 2*δ)
    (log 8)] with k p q
  intro n h m t
  have l := log_le_log (exp_pos _) t
  rw [log_exp] at l
  refine ⟨Nat.cast_pos.mp ((exp_pos _).trans_le t),p n h,?_,?_⟩
  · rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right i (Nat.cast_nonneg _)).trans l
  linarith only [q n h,mul_le_mul_of_nonneg_right j (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left l u.le]

#print axioms cost_eventually
#print axioms at_scale
end Bounds564.Edits
