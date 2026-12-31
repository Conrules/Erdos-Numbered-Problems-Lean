import ErdosGraph3.RatioShiftCover

/-!
# An exact compatibility criterion for Erdős 77 and 627

Assuming a diagonal limit, the corresponding chromatic limit holds
exactly when the stated relaxed comparison holds with density one.
An exact Ramsey comparison with density one also suffices.
-/

noncomputable section
namespace Bounds627.Shift
open Finset Real Filter RamseyGaps Bounds627 Bounds627.Pascal Bounds627.Area
open scoped Topology
open scoped Classical

variable {k m n i j a b d s t : ℕ} {r x y u v w ε : ℝ}

theorem equivalent : Sparse ↔ Tendsto excess atTop (𝓝 0) :=
  (show Sparse ↔ Rare diagonal from ⟨rare_of_sparse,sparse_of_rare⟩).trans comparison

theorem compatible (a : 0 ≤ r)
    (h : Tendsto (fun n : ℕ => (RamseyGaps.diag n:ℝ) ^ (1/(n:ℝ))) atTop (𝓝 (exp r))) :
    Tendsto Scale.normalized atTop (𝓝 ((r/log 2)^2)) ↔ Sparse :=
  (Area.necessary a h).trans ⟨sparse_of_rare,rare_of_sparse⟩

theorem almost_everywhere (h : Tendsto (rate 0) atTop (𝓝 0)) : Sparse := by
  intro ε p
  refine tendsto_const_nhds.squeeze h (fun n => ?_) (fun n => ?_)
  · unfold rate
    positivity
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  rintro ⟨s,t⟩ i
  obtain ⟨a,k,g,l⟩ := mem_filter.mp i
  exact mem_filter.mpr ⟨a,k,g,lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right p.le (Nat.cast_nonneg _))) l⟩

theorem pointwise (h : ∀ i j k : ℕ, i*j ≤ k^2 →
    R i j ≤ RamseyGaps.diag k) : Tendsto (rate 0) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr fun n => ?_
  have e : exceptional 0 n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨s,t⟩ i
    obtain ⟨_,k,g,l⟩ := mem_filter.mp i
    rw [zero_mul,add_zero] at l
    exact l.not_ge (log_le_log (Nat.cast_pos.mpr (positive s t))
      (Nat.cast_le.mpr (h _ _ _ g)))
  simp [rate,e]
#print axioms equivalent
#print axioms compatible
#print axioms almost_everywhere
#print axioms pointwise
end Bounds627.Shift
