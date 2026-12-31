import ErdosGraph3.RatioAreaCount

/-!
# From density zero to a uniform sublinear error

For every profile satisfying the one-sided increment bound,
zero density of errors at every fixed tolerance is equivalent
to uniform control of the product threshold.
-/

noncomputable section
namespace Bounds627.Area
open Finset Real Filter RamseyGaps Bounds627 Bounds627.Pascal
open scoped Topology
open scoped Classical

variable {k m n i j a b d s t : ℕ} {r x y u v w ε : ℝ} {H : ℕ → ℝ}

lemma rare_uniform (f : Regular H) (h : Rare H) : Uniform H := by
  intro ε p
  let q := min ε 1
  have v : 0 < q := lt_min p one_pos
  have t := (h (q/2) (by positivity)).comp (Mesh.multiple (by decide : 0 < (22:ℕ)))
  filter_upwards [t.eventually (gt_mem_nhds (by positivity : 0 < (q/4400)^2)),
    eventually_ge_atTop 13] with k i j
  by_contra! w
  have b : H k + q*k < log (P k) := by
    linarith only [w,mul_le_mul_of_nonneg_right (show q ≤ ε from min_le_left _ _)
      (Nat.cast_nonneg (α := ℝ) k)]
  exact (many f j v (min_le_right _ _) b).not_ge i.le

lemma uniform_finite (h : Uniform H) (p : 0 < ε) :
    ∃ K, ∀ n : ℕ, #(errors H ε n) ≤ K := by
  obtain ⟨M,u⟩ := eventually_atTop.1 (h ε p)
  refine ⟨#((Icc 1 (M^2)) ×ˢ (Icc 1 (M^2))),fun n => card_le_card ?_⟩
  rintro ⟨s,t⟩ i
  obtain ⟨⟨v,_⟩,⟨w,_⟩,k,g,l⟩ := mem_errors.mp i
  have q : k < M := by
    by_contra! r
    exact l.not_ge ((log_le_log (Nat.cast_pos.mpr (positive s t))
      (Nat.cast_le.mpr (boundary g))).trans (u k r))
  have a := g.trans (Nat.pow_le_pow_left q.le 2)
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨v,(Nat.le_mul_of_pos_right _ w).trans a⟩,
    mem_Icc.mpr ⟨w,(Nat.le_mul_of_pos_left _ v).trans a⟩⟩

lemma uniform_rare (h : Uniform H) : Rare H := by
  intro ε p
  obtain ⟨K,b⟩ := uniform_finite h p
  have t := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul (K:ℝ)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at t
  refine tendsto_const_nhds.squeeze t (fun n => ?_) (fun n => ?_)
  · unfold density
    positivity
  rw [div_pow,one_pow,mul_one_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (b n)) (sq_nonneg _)

theorem criterion (f : Regular H) : Rare H ↔ Uniform H :=
  ⟨rare_uniform f,uniform_rare⟩
#print axioms rare_uniform
#print axioms uniform_finite
#print axioms uniform_rare
#print axioms criterion
end Bounds627.Area
