import ErdosGraph3.RadoPower
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# A finite criterion in terms of the directed Ramsey number

Round the real bound down before applying the induction. The
difference B^j between the real order bound at n and at n-1
is at least one, which takes care of the rounding.
-/

noncomputable section
namespace Bounds112
open Finset HardCore Real

theorem avoid_failure {N k m : ℕ} (f : ¬ property (k+1) m N) :
    ∃ G : Digraph (Fin N), Avoid G.Adj k m univ := by
  unfold property at f
  push Not at f
  obtain ⟨G,a,b⟩ := f
  refine ⟨G,⟨?_,fun l _ len nd => b l len nd⟩⟩
  intro I _ ind
  by_contra! z
  obtain ⟨J,s,e⟩ := exists_subset_card_eq (show k+1 ≤ #I by omega)
  exact a J e ((independent_iff G J).mp (restrict ind s))

theorem erdos112_criterion {n : ℕ} {B L y s : ℝ}
    (hn : 1 ≤ n) (h : Test n B L y s) (j : ℕ) :
    (directed n (j+2) : ℝ) ≤ n * B^j := by
  obtain _|k := n
  · omega
  have b := h.base
  let N := ⌊((k+1 : ℕ) : ℝ)*B^j⌋₊
  have a : property (k+1) (j+2) N := by
    by_contra no
    obtain ⟨G,g⟩ := avoid_failure no
    have hi := (h.power (show (k : ℝ) ≤ ((k+1 : ℕ) : ℝ) by simp) j _ g).1
    rw [card_univ,Fintype.card_fin] at hi
    have le : ((k+1 : ℕ) : ℝ)*B^j < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [Nat.cast_succ] at le
    linarith only [hi,le,one_le_pow₀ (n := j) b]
  have e : directed (k+1) (j+2) ≤ N := csInf_le' a
  exact (Nat.cast_le.mpr e).trans (Nat.floor_le (by positivity))

#print axioms erdos112_criterion
end Bounds112
