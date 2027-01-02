import ErdosGraph3.LocalFlagLimit

/-!
# The first strict step for every p ≥ 3

Both exponents are limits. The dimensions p−1 and p−2
in the flag construction yield the exact values at one
and two local edges. Other adjacent comparisons remain.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open scoped Topology

theorem first_two (w : q = 1 ∨ q = 2) (h : q < p) :
    c p q = 1/((p:ℝ)-q) ∧
      Tendsto (ratio p q) atTop (𝓝 (1/((p:ℝ)-q))) := by
  have i : q.choose 2 < q := by rcases w with rfl|rfl <;> decide
  have l : 1 ≤ p-q := by omega
  have t : Fits (q+(p-q)) q (p-q) := by rw [add_comm];exact fit_add _ _
  have a := value t i l
  have b := squeeze t i l
  rw [Nat.add_sub_of_le h.le,Nat.cast_sub h.le] at a b
  exact ⟨a,b⟩

theorem ramsey (h : 2 ≤ p) : c p 1 = 1/((p:ℝ)-1) := by
  simpa using (first_two (p := p) (q := 1) (Or.inl rfl) h).1

theorem second (h : 3 ≤ p) : c p 2 = 1/((p:ℝ)-2) := by
  simpa using (first_two (p := p) (q := 2) (Or.inr rfl) h).1

theorem gap (h : 3 ≤ p) :
    c p 2 - c p 1 = 1/(((p:ℝ)-2)*((p:ℝ)-1)) := by
  have v : (2:ℝ) < p := by exact_mod_cast h
  have i : (1:ℝ) < p := by linarith only [v]
  rw [ramsey (by omega),second h]
  rw [div_sub_div _ _ (sub_pos.mpr v).ne' (sub_pos.mpr i).ne']
  congr 1
  ring

theorem first_step (h : 3 ≤ p) : c p 1 < c p 2 := by
  have v : (2:ℝ) < p := by exact_mod_cast h
  rw [ramsey (by omega), second h]
  exact one_div_lt_one_div_of_lt (by linarith only [v]) (by linarith)

#print axioms first_two
#print axioms ramsey
#print axioms second
#print axioms gap
#print axioms first_step
end Bounds667.Flags
