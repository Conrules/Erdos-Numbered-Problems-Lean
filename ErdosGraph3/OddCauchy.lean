import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A common finite Cauchy factorization by elimination

Pivot on a point z. After one rank-one subtraction, the remaining
kernel is a diagonal rescaling of the same kernel and vanishes at z.
In particular we can use exactly |V| coordinates in every colour.
-/

namespace Bounds609
open Finset
variable {V ι : Type*} [Fintype V]

private theorem pivot {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 / (a+b) = Real.sqrt (2*c) / (a+c) * (Real.sqrt (2*c) / (b+c)) +
      ((a-c)/(a+c) * ((b-c)/(b+c))) * (1 / (a+b)) := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
  field_simp
  ring

theorem cauchy_factor_all (c : ι → V → ℝ) (hc : ∀ i x, 0 < c i x) :
    ∃ B : ι → Fin (Fintype.card V) → V → ℝ,
      ∀ i x y, 1 / (c i x + c i y) = ∑ j, B i j x * B i j y := by
  classical
  suffices h : ∀ s : Finset V, ∃ B : ι → Fin s.card → V → ℝ,
      ∀ i x y, x ∈ s → 1 / (c i x + c i y) = ∑ j, B i j x * B i j y by
    obtain ⟨B,hB⟩ := h univ
    exact ⟨B,fun i x y => hB i x y (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ _ => 0, by simp⟩
  | @insert z s hz ih =>
    obtain ⟨B,hB⟩ := ih
    rw [card_insert_of_notMem hz]
    let a (i : ι) (x : V) := Real.sqrt (2*c i z) / (c i x+c i z)
    let d (i : ι) (x : V) := (c i x-c i z)/(c i x+c i z)
    refine ⟨fun i j x => Fin.cases (a i x) (fun m => d i x * B i m x) j, ?_⟩
    intro i x y hx
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero,Fin.cases_succ]
    rw [pivot (hc i x) (hc i y) (hc i z)]
    change a i x * a i y + d i x * d i y * (1 / (c i x+c i y)) = _
    congr 1
    rcases mem_insert.mp hx with rfl|hh
    · simp [d]
    rw [hB i x y hh, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

#print axioms cauchy_factor_all
end Bounds609
