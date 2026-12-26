import ErdosGraph3.RadoSparse

/-!
# A partition function bound for small activities

The contribution of a vertex to the first moment is the difference
between two partition functions. Delete a vertex with at least the
average contribution. The logarithm lost at this step is large
enough to continue by induction.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset Real
open scoped Classical
variable {V : Type} {G : V → V → Prop} {S T : Finset V} {D t : ℝ}

theorem Z_mono (G : V → V → Prop) (sub : S ⊆ T) (ht : 0 < t) :
    Z G S t ≤ Z G T t :=
  sum_le_sum_of_subset_of_nonneg (subfamily G sub) (fun _ _ _ => by positivity)

theorem Z_upper (G : V → V → Prop) (S : Finset V) (ht : 0 < t) :
    log (Z G S t) ≤ (#S : ℝ)*t := by
  have b : Z G S t ≤ (1+t)^#S := by
    rw [← binomial]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
  have e := log_le_log (Z_pos G S ht) b
  rw [log_pow] at e
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [add_sub_cancel_left] using log_le_sub_one_of_pos (show 0 < 1+t by positivity)

theorem delete_sum (G : V → V → Prop) (S : Finset V) (t : ℝ) :
    ∑ x ∈ S, (Z G S t - Z G (S.erase x) t) = Y G S t := by
  have e (x : V) : Z G S t - Z G (S.erase x) t =
      ∑ I ∈ family G S, if x ∈ I then t^#I else 0 := by
    have g : family G (S.erase x) = (family G S).filter (fun I => x ∉ I) := by
      ext I
      simp only [mem_filter,mem_family,subset_erase]
      tauto
    rw [Z,Z,g,← sum_filter,sub_eq_iff_eq_add]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [e]
  rw [sum_comm,Y]
  refine sum_congr rfl fun I hi => ?_
  have g : S.filter (· ∈ I) = I := by
    ext x
    exact mem_filter.trans ⟨And.right,fun h => ⟨(mem_family.mp hi).1 h,h⟩⟩
  rw [← sum_filter,g,sum_const,nsmul_eq_mul,mul_comm]

theorem Sparse.erase_one (h : Sparse G S D) (hne : S.Nonempty) (ht : 0 < t) :
    ∃ x ∈ S, t*Z G S t ≤ (1+(1+D)*t)*(Z G S t - Z G (S.erase x) t) := by
  by_contra! f
  have e := sum_lt_sum_of_nonempty hne f
  rw [← mul_sum,delete_sum,sum_const,nsmul_eq_mul] at e
  linarith only [e,h.moment ht]

theorem Sparse.lower (h : Sparse G S D) (hd : 0 ≤ D) (ht : 0 < t) :
    (#S : ℝ)*t ≤ (1+(1+D)*t)*log (Z G S t) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · have i : Independent G ∅ := by simp [Independent]
      rw [Z,full i]
      simp
    obtain ⟨x,hx,g⟩ := h.erase_one ne ht
    have sub := erase_subset x S
    have i := ih (S.erase x) (erase_ssubset hx) (h.sub sub)
    have p := Z_pos G S ht
    have q := Z_pos G (S.erase x) ht
    have v := log_le_sub_one_of_pos (div_pos q p)
    rw [log_div q.ne' p.ne'] at v
    have u := mul_le_mul_of_nonneg_right v p.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ p.ne',one_mul] at u
    have r : t ≤ (1+(1+D)*t)*(log (Z G S t) - log (Z G (S.erase x) t)) := by
      apply le_of_mul_le_mul_right _ p
      linarith only [g,mul_le_mul_of_nonneg_left u (show 0 ≤ 1+(1+D)*t by positivity)]
    have z : (#S : ℝ) = #(S.erase x) + (1 : ℝ) := by
      exact_mod_cast (card_erase_add_one hx).symm
    rw [z]
    linarith only [i,r]

#print axioms Sparse.lower
end Bounds112.HardCore
