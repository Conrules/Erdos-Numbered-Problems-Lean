import ErdosGraph3.SplitRoleEvents
import ErdosGraph3.SplitRoleReplicate

/-!
# Counting distinct tests by the actual tag numbers

A bad comparison depends only on the chosen tags of selected roles.
For any fixed subset count those choices by their exact product of
multiplicities. Then sum over subsets. No independence of the failure
events is required.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

variable {X : Type*} [Fintype X] {μ : X → ℝ} {A B : X → Prop}

variable {I : Type*} {T : I → Type*} [∀ i, Fintype (T i)]

variable [Fintype I] {τ : ℝ} {s : Finset I}

def multiplicity (T : I → Type*) [∀ i, Fintype (T i)] (s : Finset I) :=
  ∏ i ∈ s, (Fintype.card (T i):ℝ)

omit [Fintype I] in
theorem mult_nn (T : I → Type*) [∀ i, Fintype (T i)] (s : Finset I) :
    0 ≤ multiplicity T s := prod_nonneg (by intros; positivity)

omit [Fintype I] in
theorem mult_cap (s : Finset I) (r q : ∀ i, T i) : weight s r q ≤ multiplicity T s := by
  exact prod_le_prod (by intros; split <;> positivity)
    (by intros; split <;> first | exact le_rfl | positivity)

theorem tag_test (pn : ∀ x, 0 ≤ μ x) (r : ∀ i, T i)
    (P : (∀ i, T i) → X → Prop)
    (stable : ∀ x u q, (∀ i ∈ s, q i = u i) → P u x → P q x)
    (h : ∀ q, event μ (P q) ≤ τ) :
    event μ (fun x => ∃ q, P q x) ≤ multiplicity T s * τ := by
  let N := (Fintype.card (∀ i, T i):ℝ)
  let m := multiplicity T s
  have a := mult_nn T s
  have p (x : X) :
      N * (@ite ℝ (∃ q, P q x) (Classical.propDecidable _) (μ x) 0) ≤
        ∑ q, m * (if P q x then μ x else 0) := by
    have nn (q : ∀ i, T i) : 0 ≤ m * (if P q x then μ x else 0) :=
      mul_nonneg a (by split <;> first | exact pn x | exact le_rfl)
    split
    · next e =>
        obtain ⟨u,hu⟩ := e
        rw [show N = ∑ q, weight s u q from (weight_sum s u).symm,sum_mul]
        apply sum_le_sum
        intro q _
        by_cases g : weight s u q = 0
        · rw [g,zero_mul]
          exact nn q
        rw [if_pos (stable x u q (weight_ne g) hu)]
        exact mul_le_mul_of_nonneg_right (mult_cap s u q) (pn x)
    · rw [mul_zero]
      exact sum_nonneg (fun q _ => nn q)
  apply le_of_mul_le_mul_left _ (card_pos r)
  rw [event,mul_sum]
  refine (sum_le_sum (fun x _ => p x)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _q : ∀ i, T i, m * τ := by
      apply sum_le_sum
      intro q _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h q) a
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

def testsCost (T : I → Type*) [∀ i, Fintype (T i)] (d : ℕ) : ℝ :=
  (1 + ∑ i, (Fintype.card (T i):ℝ))^d

theorem total_tests (pn : ∀ x, 0 ≤ μ x) (r : ∀ i, T i) {d : ℕ}
    (P : Finset I → (∀ i, T i) → X → Prop) (t : 0 ≤ τ)
    (stable : ∀ u x v q, (∀ i ∈ u, q i = v i) → P u v x → P u q x)
    (h : ∀ u : Finset I, u.card ≤ d → ∀ q, event μ (P u q) ≤ τ) :
    event μ (fun x => ∃ u : Finset I, u.card ≤ d ∧ ∃ q, P u q x) ≤ testsCost T d * τ := by
  refine (event_mono pn (B := fun x => ∃ u ∈ tests (univ : Finset I) d,
    ∃ q, P u q x) ?_).trans ?_
  · rintro x ⟨u,hu,k⟩
    exact ⟨u,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hu⟩,k⟩
  refine (event_union pn _ (fun u x => ∃ q, P u q x)).trans ?_
  refine (sum_le_sum (fun u hu =>
    tag_test pn r (P u) (stable u) (h u (mem_filter.mp hu).2))).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (elementary_bound (a := fun i => (Fintype.card (T i):ℝ)) (by intros; positivity) _ _) t

#print axioms tag_test
#print axioms total_tests
end Bounds562.Role
