import ErdosGraph3.BipartiteColumn
import ErdosGraph3.BipartiteMinor

/-!
# Integrality and the projection diagonal

Cauchy–Schwarz implies |Eᵢⱼ|² < (7/30)·12 < 4. Thus every
entry is 0, 1 or −1. Every nonzero row must have at least
five nonzero entries. In the rank-three case each projection
diagonal exceeds 1/5 by subtraction from the trace.
-/

noncomputable section
namespace Bounds558.Thirteen
open Matrix Finset
open scoped Classical
open Trace (Projector J)

variable {V H : Type} [Fintype V] [Fintype H] [DecidableEq V]
  {E P B : Matrix V V ℚ} {Y : Matrix H V ℚ}
  {i j k z : V}

omit [DecidableEq V] in
theorem project_square (p : Projector E P) (i : V) : ∑ k, P i k ^ 2 = P i i := by
  calc
    _ = (P*P) i i := by
      rw [Matrix.mul_apply]
      exact sum_congr rfl fun k _ => by
        rw [sq,show P k i = P i k from congrArg (fun A : Matrix V V ℚ => A i k) p.symmetric]
    _ = _ := by rw [p.proj]

omit [DecidableEq V] in
theorem proj_le (p : Projector E P) (i j : V) :
    E i j ^ 2 ≤ (∑ k, E i k ^ 2) * P j j := by
  have f := sum_mul_sq_le_sq_mul_sq univ (E i) (P j)
  rw [project_square p] at f
  have e : ∑ k, E i k * P j k = E i j := by
    calc
      _ = (E*P) i j := by
        rw [Matrix.mul_apply]
        exact sum_congr rfl fun k _ => congrArg (E i k * ·)
          (congrArg (fun A : Matrix V V ℚ => A k j) p.symmetric)
      _ = E i j := by rw [p.right]
  rwa [e] at f

namespace Panel
variable (g : Panel B E Y)
include g

theorem sign (h : E i j ≠ 0) : E i j = 1 ∨ E i j = -1 := by
  obtain ⟨P,p⟩ := Trace.project g.es
  have v : 0 ≤ P j j := by rw [← project_square p]; exact sum_nonneg fun k _ => sq_nonneg _
  have a := (proj_le p i j).trans (mul_le_mul_of_nonneg_right (g.row_norm i) v)
  obtain ⟨z,e,hz⟩ := g.signed i j
  have u : E i j < 2 := by nlinarith only [a,g.small p j]
  rw [e] at h u ⊢
  have h0 : z ≠ 0 := by exact_mod_cast h
  have hu : z < 2 := by exact_mod_cast u
  rcases (show z = 1 ∨ z = -1 by omega) with rfl|rfl <;> norm_num

theorem unit_sq (h : E i j ≠ 0) : E i j ^ 2 = 1 := by
  rcases g.sign h with a|a <;> rw [a] <;> norm_num

theorem min_energy (h : E i j ≠ 0) : 4 < ∑ k, E i k ^ 2 := by
  obtain ⟨P,p⟩ := Trace.project g.es
  have a := proj_le p i j
  rw [g.unit_sq h] at a
  have v : 0 ≤ P j j := by rw [← project_square p]; exact sum_nonneg fun k _ => sq_nonneg _
  by_contra! t
  linarith only [a,g.small p j,mul_le_mul_of_nonneg_right t v]

theorem rank_le : E.rank ≤ 3 := by
  obtain ⟨P,p⟩ := Trace.project g.es
  have u := sum_le_sum (s := univ) (fun i _ => (g.small p i).le)
  rw [sum_const,nsmul_eq_mul,card_univ,g.low] at u
  change P.trace ≤ _ at u
  rw [rank_projector p] at u
  have a : (E.rank:ℚ) < 4 := by norm_num at u; linarith only [u]
  exact Nat.le_of_lt_succ (by exact_mod_cast a)

theorem wide (h : E.rank = 3) (p : Projector E P) (i : V) : 1/5 < P i i := by
  let S := univ.erase i
  have e : #S = 12 := by simp [S,card_erase_of_mem,g.low]
  have f : S.Nonempty := card_pos.mp (by omega)
  have a := sum_lt_sum_of_nonempty f (fun x _ => g.small p x)
  rw [sum_const,nsmul_eq_mul,e] at a
  have r : (∑ x ∈ S, P x x) + P i i = P.trace :=
    sum_erase_add _ _ (mem_univ i)
  rw [rank_projector p,h] at r
  norm_num at a r
  linarith only [a,r]

end Panel
#print axioms Panel.sign
#print axioms Panel.rank_le
#print axioms Panel.wide
end Bounds558.Thirteen
