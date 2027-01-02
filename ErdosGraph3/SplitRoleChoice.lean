import ErdosGraph3.SplitRoleCost

/-!
# Representative choices for comparisons

Choose one tag per selected role, with the choice shared across all
occurrences of the role. A product of multiplicities integrates to
one under the uniform distribution on choices. We use unnormalized
sums throughout.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

variable {I : Type*} {T : I → Type*} [∀ i, Fintype (T i)]

def weight (s : Finset I) (r q : ∀ i, T i) : ℝ :=
  ∏ i ∈ s, if q i = r i then (Fintype.card (T i):ℝ) else 0

theorem weight_nonneg (s : Finset I) (r q : ∀ i, T i) : 0 ≤ weight s r q :=
  prod_nonneg (by intros; split <;> positivity)

theorem weight_bound {t : ℝ} (ht : 1 ≤ t) (bound : ∀ i, (Fintype.card (T i):ℝ) ≤ t)
    {s : Finset I} (hs : s.card ≤ 3) (r q : ∀ i, T i) : weight s r q ≤ t^3 := by
  have tp : 0 ≤ t := by linarith
  unfold weight
  calc
    _ ≤ ∏ _ ∈ s, t := prod_le_prod (by intros; split <;> positivity) (by
      intro i _
      split
      · exact bound i
      · exact tp)
    _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ ht hs

theorem weight_ne {s : Finset I} {r q : ∀ i, T i} (h : weight s r q ≠ 0) :
    ∀ i ∈ s, q i = r i := by
  intro i hi
  by_contra n
  exact h (prod_eq_zero hi (if_neg n))

theorem weight_sum [Fintype I] (s : Finset I) (r : ∀ i, T i) :
    ∑ q : ∀ i, T i, weight s r q = Fintype.card (∀ i, T i) := by
  let f (i : I) (x : T i) : ℝ := if i ∈ s then
    if x = r i then Fintype.card (T i) else 0 else 1
  have p (q : ∀ i, T i) : weight s r q = ∏ i, f i (q i) := by
    simp only [f, ← prod_filter,filter_mem_eq_inter,univ_inter,weight]
  have e (i : I) : ∑ x, f i x = (Fintype.card (T i) : ℝ) := by
    by_cases h : i ∈ s <;> simp [f,h]
  simp only [p,← Fintype.prod_sum f,e,Fintype.card_pi,Nat.cast_prod]

#print axioms weight_sum
#print axioms weight_bound
end Bounds562.Role
