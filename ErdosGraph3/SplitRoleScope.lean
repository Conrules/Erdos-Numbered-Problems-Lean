import ErdosGraph3.SplitRoleChoice

/-!
# Local scores for copied tags

A scope records the roles used once, those used at least twice and
the tag for each role used once. Selecting a role with two or more
incidences discards that scope. Other selected roles contribute
their tag multiplicities. Unused tag labels are immaterial.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

structure Scope {I : Type*} (T : I → Type*) where
  single : Finset I
  multiple : Finset I
  tag : ∀ i, T i
  size : (single ∪ multiple).card ≤ 3

variable {I : Type*} {T : I → Type*} [∀ i, Fintype (T i)] {J : Type*}

def Scope.keep (a : Scope T) (s : Finset I) (v : ℝ) :=
  if Disjoint s a.multiple then v else 0

def Scope.copy (a : Scope T) (v : ℝ) (q : ∀ i, T i) (s : Finset I) :=
  a.keep s v * weight (s ∩ a.single) a.tag q

theorem Scope.expect [Fintype I] (a : Scope T) (v : ℝ) (s : Finset I) :
    ∑ q : ∀ i, T i, a.copy v q s = Fintype.card (∀ i, T i) * a.keep s v := by
  unfold copy
  rw [← mul_sum,weight_sum,mul_comm]

theorem Scope.degree (a : Scope T) (v : ℝ) (q : ∀ i, T i) : OrderAtMost 3 (a.copy v q) := by
  apply from_support a.size
  intro i hi u
  have h := not_or.mp (mt mem_union.mpr hi)
  have e : insert i u ∩ a.single = u ∩ a.single := by
    ext j
    by_cases w : j = i
    · subst j
      simp [h.1]
    simp [w]
  simp only [copy,keep,e,disjoint_insert_left,h.2,true_and,not_false_eq_true]

theorem Scope.same (a : Scope T) (v : ℝ) {s : Finset I} {q r : ∀ i, T i}
    (h : ∀ i ∈ s, q i = r i) : a.copy v q s = a.copy v r s := by
  unfold copy weight
  congr 1
  refine prod_congr rfl ?_
  intro i hi
  rw [h i (mem_inter.mp hi).1]

def score (S : Finset J) (a : J → Scope T) (v : J → ℝ)
    (q : ∀ i, T i) (s : Finset I) := ∑ j ∈ S, (a j).copy (v j) q s

theorem degree (S : Finset J) (a : J → Scope T) (v : J → ℝ) (q : ∀ i, T i) :
    OrderAtMost 3 (score S a v q) :=
  OrderAtMost.sum (F := fun j => (a j).copy (v j) q)
    (fun j _ => (a j).degree _ _)

theorem score_empty (S : Finset J) (a : J → Scope T) (v : J → ℝ) (q : ∀ i, T i) :
    score S a v q ∅ = ∑ j ∈ S, v j := by simp [score,Scope.copy,Scope.keep,weight]

theorem expected [Fintype I] (S : Finset J) (a : J → Scope T) (v : J → ℝ)
    (s : Finset I) :
    ∑ q : ∀ i, T i, score S a v q s =
      Fintype.card (∀ i, T i) * ∑ j ∈ S, (a j).keep s (v j) := by
  unfold score
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun j _ => (a j).expect _ _

#print axioms degree
#print axioms expected
end Bounds562.Role
