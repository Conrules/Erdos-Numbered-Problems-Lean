import ErdosGraph3.OddPrior

/-!
# Summing dependent upper bounds on the winning terms

The product of the remaining credits telescopes, even for
nonuniform row weights and ties. This step does not use a
formula for the one-coordinate exponential moment.
-/

namespace Bounds609.Race
open Finset Real
noncomputable section

theorem telescope {X : Type*} [DecidableEq X] (t p : X → ℝ) (W : Finset X → ℝ)
    (S : Finset X)
    (h : ∀ x ∈ S, ∀ E ⊆ S, x ∉ E → (∀ y ∈ E, t y ≤ t x) →
      p x ≤ W E - W (insert x E)) :
    (∑ x ∈ S, p x) ≤ W ∅ - W S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp
    obtain ⟨x,hx,ht⟩ := exists_max_image S t hn
    have hs := erase_subset x S
    have he := h x hx (S.erase x) hs (notMem_erase _ _) (fun y hy => ht y (hs hy))
    rw [insert_erase hx] at he
    have hu := ih (S.erase x) (erase_ssubset hx)
      (fun y hy E hE => h y (hs hy) E (hE.trans hs))
    rw [← add_sum_erase _ _ hx]
    linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}

theorem start {C D ε : ℝ} (hL : 0 < L) (hc : 0 ≤ C)
    (hε : C * (Fintype.card V:ℝ) ≤ ε * L) :
    (∏ z : V, credit C D (∅ : Finset (V × Fin L)) z) ≤ exp ε := by
  have he (z : V) : credit C D (∅ : Finset (V × Fin L)) z = C/L + 1 := by
    simp only [credit,earlier,notMem_empty,filter_false,card_empty,Nat.cast_zero,mul_zero,sub_zero]
    field_simp
    ring
  simp_rw [he]
  refine le_trans (b := ∏ _z : V, exp (C/L)) ?_ ?_
  · exact prod_le_prod (fun _ _ => by positivity) (fun _ _ => add_one_le_exp _)
  rw [← exp_sum,sum_const,card_univ,nsmul_eq_mul,exp_le_exp]
  field_simp
  linarith

theorem total (μ : V → ℝ) (S : Finset (V × Fin L)) (hS : ∀ e ∈ S, 0 < μ e.1)
    (p : V × Fin L → ℝ) {C D A ε : ℝ}
    (hL : 0 < L) (hc : 0 ≤ C) (hd : 0 < D) (hd1 : D ≤ 1) (ha : 0 ≤ A)
    (hε : C * (Fintype.card V:ℝ) ≤ ε * L)
    (hp : ∀ w s, 0 < μ w → ∀ E : Finset (V × Fin L),
      (∀ e ∈ E, 0 < μ e.1) → (∀ e ∈ E, time μ e ≤ time μ (w,s)) →
      p (w,s) ≤ A/L * ∏ z ∈ univ.erase w, credit C D E z) :
    (∑ e ∈ S, p e) ≤ A/D * exp ε := by
  let W := fun E : Finset (V × Fin L) => A / D * ∏ z, credit C D E z
  refine le_trans (b := W ∅ - W S) (telescope (time μ) p W S ?_) ?_
  · rintro ⟨w,s⟩ hw E hs he ht
    refine (hp w s (hS _ hw) E (fun e h => hS e (hs h)) ht).trans_eq ?_
    rw [show W E - W (insert (w,s) E) = A/D * ((∏ z, credit C D E z) -
      (∏ z, credit C D (insert (w,s) E) z)) by unfold W; ring,credit_drop E w s he]
    field_simp
  · have hw : 0 ≤ W S := mul_nonneg (by positivity)
      (prod_nonneg fun z _ => credit_nonneg S z hc hd1)
    exact (sub_le_self _ hw).trans (mul_le_mul_of_nonneg_left
      (start hL hc hε) (by positivity))

#print axioms total
end
end Bounds609.Race
