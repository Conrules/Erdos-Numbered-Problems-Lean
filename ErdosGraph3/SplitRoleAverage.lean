import ErdosGraph3.SplitRoleScope

/-!
# Upper estimates from comparison lower bounds

A bound for the total score controls the mean of every selection,
up to the loss on discarded terms. A selection involving at most
three roles costs at most a cubic factor in the number of tags.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

variable {I : Type*} {T : I → Type*} [∀ i, Fintype (T i)] {J : Type*}

variable [Fintype I] {S : Finset J} {a : J → Scope T} {v : J → ℝ}
  {s : Finset I} {L B t Z : ℝ}

theorem card_pos (r : ∀ i, T i) : 0 < (Fintype.card (∀ i, T i) : ℝ) := by
  have : Nonempty (∀ i, T i) := ⟨r⟩
  exact_mod_cast Fintype.card_pos

theorem mean_floor (r : ∀ i, T i) (low : ∀ q, L ≤ score S a v q s) :
    L ≤ ∑ j ∈ S, (a j).keep s (v j) := by
  apply le_of_mul_le_mul_left _ (card_pos r)
  rw [← expected]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun q _ => low q))

omit [∀ i, Fintype (T i)] [Fintype I] in
theorem keep_bound (pos : 0 ≤ Z) (floor : ∀ j ∈ S, -Z ≤ v j)
    (full : ∑ j ∈ S, v j ≤ B) (a : J → Scope T) (s : Finset I) :
    ∑ j ∈ S, (a j).keep s (v j) ≤ B + S.card * Z := by
  calc
    _ ≤ ∑ j ∈ S, (v j + Z) := by
      refine sum_le_sum ?_
      intro j hj
      unfold Scope.keep
      split
      · linarith
      · linarith [floor j hj]
    _ ≤ _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul]; gcongr

theorem selected_cap (r : ∀ i, T i) (cap : ∀ q, weight s r q ≤ t) (low : ∀ q, L ≤ score S a v q s)
    (mean : ∑ j ∈ S, (a j).keep s (v j) ≤ B) :
    score S a v r s - L ≤ t * (B-L) := by
  have tp : 0 ≤ t := (weight_nonneg s r r).trans (cap r)
  have cmp (q : ∀ i, T i) : weight s r q * (score S a v r s - L) ≤
      t * (score S a v q s - L) := by
    by_cases h : weight s r q = 0
    · rw [h,zero_mul]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (low q))
    have eqn : score S a v q s = score S a v r s :=
      sum_congr rfl (fun j _ => (a j).same (v j) (weight_ne h))
    rw [eqn]
    exact mul_le_mul_of_nonneg_right (cap q) (sub_nonneg.mpr (low r))
  have m := sum_le_sum (s := univ) (fun q _ => cmp q)
  rw [← sum_mul,weight_sum,← mul_sum,sum_sub_distrib,expected,sum_const,card_univ,
    nsmul_eq_mul] at m
  apply le_of_mul_le_mul_left _ (card_pos r)
  refine m.trans ?_
  rw [← mul_sub,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_right mean _) (by positivity)) (card_pos r).le

theorem selected (r : ∀ i, T i) (low : ∀ q, L ≤ score S a v q s)
    (mean : ∑ j ∈ S, (a j).keep s (v j) ≤ B) :
    score S a v r s - L ≤ (∏ i ∈ s, (Fintype.card (T i):ℝ)) * (B-L) := by
  apply selected_cap r _ low mean
  intro q
  exact prod_le_prod (by intros; split <;> positivity)
    (by intros; split <;> first | exact le_rfl | positivity)

theorem lost (r : ∀ i, T i) (low : ∀ q, L ≤ score S a v q s)
    (pos : 0 ≤ Z) (floor : ∀ j ∈ S, -Z ≤ v j) (full : ∑ j ∈ S, v j ≤ B)
    {j : J} (hj : j ∈ S) (drop : ¬Disjoint s (a j).multiple) :
    v j + Z ≤ B + S.card * Z - L := by
  have p (l : J) (hl : l ∈ S) : 0 ≤ v l + Z - (a l).keep s (v l) := by
    unfold Scope.keep
    split <;> linarith [floor l hl]
  have w := single_le_sum p hj
  rw [Scope.keep,if_neg drop,sub_zero,sum_sub_distrib,sum_add_distrib,sum_const,
    nsmul_eq_mul] at w
  exact w.trans (sub_le_sub (add_le_add_left full _) (mean_floor r low))

#print axioms mean_floor
#print axioms selected
end Bounds562.Role
