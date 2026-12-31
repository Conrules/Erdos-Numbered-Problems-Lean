import ErdosGraph3.RatioShiftNarrow

/-!
# Transferring planar density between the two conventions

The number of exceptions at one tolerance is at most the number at
half that tolerance plus a constant independent of the square size.
-/

noncomputable section
namespace Bounds627.Shift
open Finset Real Filter RamseyGaps Bounds627 Bounds627.Pascal Bounds627.Area
open scoped Topology
open scoped Classical

variable {k m n i j a b d s t : ℕ} {r x y u v w ε : ℝ}

theorem cover (p : 0 < ε) (b : ε ≤ 1) :
    ∃ C : ℕ, ∀ n : ℕ, #(errors diagonal ε n) ≤ C + #(exceptional (ε/2) n) := by
  obtain ⟨M,u⟩ := exists_nat_gt (200/ε)
  let A := Icc 1 (M^2)
  refine ⟨#(A ×ˢ A),fun n => ?_⟩
  refine le_trans (card_le_card ?_) (card_union_le (A ×ˢ A) (exceptional (ε/2) n))
  rintro ⟨s,t⟩ i
  obtain ⟨j,l,k,h,g⟩ := mem_errors.mp i
  apply mem_union.mpr
  rcases le_or_gt k M with a|a
  · have r := h.trans (Nat.pow_le_pow_left a 2)
    exact Or.inl (mem_product.mpr ⟨mem_Icc.mpr
      ⟨j.1,(Nat.le_mul_of_pos_right _ l.1).trans r⟩,mem_Icc.mpr
      ⟨l.1,(Nat.le_mul_of_pos_left _ j.1).trans r⟩⟩)
  have v := u.trans (Nat.cast_lt.mpr a : (M:ℝ) < k)
  exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr j,mem_Icc.mpr l⟩,
    shifted (by omega) b ((div_lt_iff₀' p).mp v).le h g⟩)

lemma compare (p : 0 < ε) (b : ε ≤ 1) (h : Sparse) :
    Tendsto (density diagonal ε) atTop (𝓝 0) := by
  obtain ⟨C,v⟩ := cover p b
  have t := (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul (C:ℝ)).add
    (h _ (half_pos p))
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at t
  refine tendsto_const_nhds.squeeze t (fun n => ?_) (fun n => ?_)
  · unfold density
    positivity
  rw [div_pow,one_pow,mul_one_div,rate,←add_div]
  rw [←Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (v n)) (sq_nonneg _)

theorem rare_of_sparse (h : Sparse) : Rare diagonal := by
  intro ε p
  have t := compare (lt_min p one_pos) (min_le_right ε 1) h
  refine tendsto_const_nhds.squeeze t (fun n => ?_) (fun n => ?_)
  · unfold density
    positivity
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  rintro ⟨s,t⟩ i
  obtain ⟨a,b,k,j,g⟩ := mem_errors.mp i
  exact mem_errors.mpr ⟨a,b,k,j,lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (min_le_left ε 1) (Nat.cast_nonneg _))) g⟩
#print axioms cover
#print axioms rare_of_sparse
end Bounds627.Shift
