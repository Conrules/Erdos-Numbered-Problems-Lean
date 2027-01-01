import ErdosGraph3.ColexPack

/-!
# From incidences to a maximum degree bound

Test the estimate on exactly the high-degree vertices.
This permits an arbitrarily small loss of vertices without
doubling the main term d/k in the degree bound.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

theorem Packed.trim (h : Packed C U k d z) (j : ℕ) :
    ∃ T ⊆ U, j*(#U-#T) ≤ #U ∧
      ∀ x ∈ T, k * #(ball C T x) ≤ d*#U + k*z*j := by
  let B := U.filter fun x => d*#U + k*z*j < k * #(ball C U x)
  have u : B ⊆ U := filter_subset _ _
  have m : j*#B ≤ #U := by
    by_contra! l
    have i : B.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left l.bot_lt)
    have a : #B * (d*#U + k*z*j) < k * ∑ x ∈ B, #(ball C U x) := by
      rw [mul_sum]
      have t := sum_lt_sum_of_nonempty i (fun x y => (mem_filter.mp y).2)
      simpa only [sum_const,smul_eq_mul] using t
    have v := h B
    rw [total] at v
    exact a.not_ge (v.trans (by linarith only [Nat.mul_le_mul_left (k*z) l.le]))
  refine ⟨U \ B,sdiff_subset,?_,?_⟩
  · have a := card_sdiff_add_card_eq_card u
    rwa [show #U-#(U \ B) = #B by omega]
  intro x i
  obtain ⟨v,e⟩ := mem_sdiff.mp i
  have t : ball C (U \ B) x ⊆ ball C U x := by
    intro y a
    obtain ⟨l,b⟩ := mem_ball.mp a
    exact mem_ball.mpr ⟨sdiff_subset l,b⟩
  exact (Nat.mul_le_mul_left k (card_le_card t)).trans
    (le_of_not_gt fun f => e (mem_filter.mpr ⟨v,f⟩))

#print axioms Packed.trim
end Bounds545
