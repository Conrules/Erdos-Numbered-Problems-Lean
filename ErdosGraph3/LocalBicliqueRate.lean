import ErdosGraph3.LocalBicliqueBounds

/-!
# Transferring power estimates through logarithmic comparisons

Work with any Ramsey threshold R with a two-way comparison to
H(p,q,n). This isolates the two inequalities needed to use the
argument for other forbidden graphs.
-/

noncomputable section
namespace Bounds667.Pair
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Square (NoTri)
open scoped Classical

open Filter
open Bounds627.Scale (logs loglog)
open scoped Topology
variable {R : ℕ → ℕ} {k n m p q : ℕ} {a u v ε C : ℝ}

def Rate (R : ℕ → ℕ) (u : ℝ) :=
  ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (R k:ℝ) ≤ C * (k:ℝ)^u

def Saving (R : ℕ → ℕ) :=
  ∃ (ε : ℝ) (_ : 0 < ε) (C : ℝ), ∀ k : ℕ, 1 ≤ k →
    (R k:ℝ) ≤ C * (k:ℝ)^(2-ε)

structure Relation (R : ℕ → ℕ) (p q : ℕ) : Prop where
  lower : ∀ n, n < R (H p q n + 1)
  estimate : ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ log n → 1 ≤ k → n < R k →
    (H p q n:ℝ) ≤ C * log n * k

lemma Rate.pos (h : Rate R u) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → (R k:ℝ) ≤ C * (k:ℝ)^u := by
  obtain ⟨A,t⟩ := h
  exact ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),fun k i =>
    (t k i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

lemma normalize : Saving R ↔ ∃ u : ℝ, 0 < u ∧ u < 2 ∧ Rate R u := by
  constructor
  · rintro ⟨ε,a,C,t⟩
    obtain ⟨B,b,w⟩ := Rate.pos (R := R) (u := 2-ε) ⟨C,t⟩
    refine ⟨max 1 (2-ε),zero_lt_one.trans_le (le_max_left _ _),
      max_lt (by norm_num) (by linarith),B,fun k i => ?_⟩
    exact (w k i).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast i) (le_max_right _ _)) b.le)
  rintro ⟨u,_,a,C,t⟩
  exact ⟨2-u,sub_pos.mpr a,C,by rw [sub_sub_cancel];exact t⟩
#print axioms Rate.pos
#print axioms normalize
end Bounds667.Pair
