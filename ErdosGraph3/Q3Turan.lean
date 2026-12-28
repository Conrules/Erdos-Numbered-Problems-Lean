import ErdosGraph3.Q3Cut
import ErdosGraph3.Q3Power

/-!
# A finite cube extremal estimate

For a cube-free graph on N = s⁵ vertices the degree sum is at most 1024s⁸.
We need only the order of growth in the Erdős–Simonovits cube theorem.
Füredi obtains much better constants in https://arxiv.org/abs/1307.1062.
-/

noncomputable section
namespace Bounds567.Cube
open Finset Real
open scoped Classical

open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ℝ}

theorem degree_sum (size : (Fintype.card V : ℝ) = s^5) (one : 1 ≤ s) (no : ¬ Q3 ⊑ G) :
    ∑ x, (deg G univ x : ℝ) ≤ 1024*s^8 := by
  obtain ⟨A,B,dis,_,b⟩ := cut G univ
  have ha : (#A:ℝ) ≤ s^5 := (Nat.cast_le.mpr (card_le_univ A)).trans_eq size
  have hb : (#B:ℝ) ≤ s^5 := (Nat.cast_le.mpr (card_le_univ B)).trans_eq size
  have e := cube_cut dis no one ha hb
  have c : (∑ x, (deg G univ x:ℝ)) ≤ 4*(#(grid G.Adj A B):ℝ) := by
    rw [grid_rows] at b
    change (∑ x, (#(row G.Adj univ x):ℝ)) ≤ _
    exact_mod_cast b
  linarith only [e,c]

theorem large_part (size : (Fintype.card V : ℝ) = s^5) (one : 1 ≤ s) (no : ¬ Q3 ⊑ G) :
    ∃ B : Finset V, Fintype.card V ≤ 2 * #B ∧ ∀ v ∈ B, (deg G B v:ℝ) ≤ 2048*s^3 := by
  let f (x : V) := (deg G univ x:ℝ)
  let B := univ.filter (fun x => f x ≤ 2048*s^3)
  let T := univ.filter (fun x => ¬f x ≤ 2048*s^3)
  have split : #B + #T = Fintype.card V := by
    rw [← card_univ]
    exact card_filter_add_card_filter_not _
  have h : (#T:ℝ) * (2048*s^3) ≤ 1024*s^8 := by
    calc
      _ = ∑ _x ∈ T, 2048*s^3 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, f x := sum_le_sum fun _ hx => le_of_not_ge (mem_filter.mp hx).2
      _ ≤ ∑ x, f x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ => Nat.cast_nonneg _
      _ ≤ _ := degree_sum size one no
  have sp : 0 < s := by linarith
  have bound : 2 * #T ≤ Fintype.card V := by
    have r : 2*(#T:ℝ) ≤ Fintype.card V := by
      rw [size]
      apply le_of_mul_le_mul_right _ (pow_pos sp 3)
      linarith only [h]
    exact_mod_cast r
  exact ⟨B,by omega,fun v hv => (Nat.cast_le.mpr (deg_mono G (subset_univ B) v)).trans
    (mem_filter.mp hv).2⟩

#print axioms degree_sum
#print axioms large_part
end Bounds567.Cube
