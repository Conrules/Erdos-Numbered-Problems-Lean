import ErdosGraph3.SquareThinImproved

/-!
# Normalizing the exponent in Erdős 159

The exponent can be required to be positive and the implicit
constant can be increased to at least one.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

open Filter
open Bounds627.Scale (logs loglog)
open scoped Topology
variable {k n m p q : ℕ} {a u v ε C : ℝ}

def Upper (u : ℝ) :=
  ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (R4 k:ℝ) ≤ C * (k:ℝ)^u

/-- The polynomial improvement of Erdős 159, with the graph
Ramsey threshold from ChromaRamseyBase. -/
def PowerSaving :=
  ∃ (ε : ℝ) (_ : 0 < ε) (C : ℝ), ∀ k : ℕ, 1 ≤ k →
    (R4 k:ℝ) ≤ C * (k:ℝ)^(2-ε)

lemma Upper.pos (h : Upper u) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → (R4 k:ℝ) ≤ C * (k:ℝ)^u := by
  obtain ⟨A,t⟩ := h
  exact ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),fun k i =>
    (t k i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

lemma normalize : PowerSaving ↔ ∃ u : ℝ, 0 < u ∧ u < 2 ∧ Upper u := by
  constructor
  · rintro ⟨ε,a,C,t⟩
    obtain ⟨B,b,w⟩ := Upper.pos (u := 2-ε) ⟨C,t⟩
    refine ⟨max 1 (2-ε),zero_lt_one.trans_le (le_max_left _ _),
      max_lt (by norm_num) (by linarith),B,fun k i => ?_⟩
    exact (w k i).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast i) (le_max_right _ _)) b.le)
  rintro ⟨u,_,a,C,t⟩
  exact ⟨2-u,sub_pos.mpr a,C,by rw [sub_sub_cancel];exact t⟩
#print axioms Upper.pos
#print axioms normalize
end Bounds667.Square
