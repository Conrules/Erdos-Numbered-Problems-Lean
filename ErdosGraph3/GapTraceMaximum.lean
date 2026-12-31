import ErdosGraph3.GapTraceMoment

/-!
# Using a maximum blue clique

A maximum clique has no slack in the blue bound.
Sum the degrees within it by interchanging the two
variables of the symmetric closed neighbourhood relation.
-/

noncomputable section
namespace RamseyGaps.Trace
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

lemma maximum (G : SimpleGraph V) (S : Finset V) :
    ∃ B ⊆ S, Gᶜ.IsClique (B : Set V) ∧ Limited Gᶜ S (#B) := by
  let C := S.powerset.filter (fun A : Finset V => Gᶜ.IsClique (A : Set V))
  have e : C.Nonempty := ⟨∅,by simp [C]⟩
  obtain ⟨B,i,j⟩ := exists_max_image C Finset.card e
  obtain ⟨b,c⟩ := mem_filter.mp i
  exact ⟨B,mem_powerset.mp b,c,fun T t g =>
    j T (mem_filter.mpr ⟨mem_powerset.mpr t,g⟩)⟩

theorem best (g : Avoid G S k k) (q : 0 < p) (r : p ≤ 1) :
    ∃ B ⊆ S, #B ≤ k ∧ mass G S B p ≤ (1+p)^(k+k) := by
  obtain ⟨B,s,c,m⟩ := maximum G S
  have h := g.2 s c
  have a := moment q r s c (m := k) (n := 0) ⟨g.1,by simpa using m⟩
  rw [pow_zero,mul_one] at a
  exact ⟨B,s,h,a.trans (pow_le_pow_right₀ (by linarith) (Nat.add_le_add_left h _))⟩

theorem total (G : SimpleGraph V) (B S : Finset V) :
    ∑ y ∈ S, #(ball G B y) = ∑ x ∈ B, #(ball G S x) := by
  simp only [ball,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases e : Gᶜ.Adj x y
  · rw [if_neg (not_not.mpr e.symm),if_neg (not_not.mpr e)]
  rw [if_pos (show ¬ Gᶜ.Adj y x from fun i => e i.symm),if_pos e]
#print axioms best
#print axioms total
end RamseyGaps.Trace
