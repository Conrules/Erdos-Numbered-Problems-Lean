import ErdosGraph3.BooksAverage
import Mathlib.Data.Finset.Powerset

/-!
# Exact frequencies for partial duplication

A collision means that at least two common neighbors of an edge
are duplicated. Its indicator is at most the number of duplicated pairs.
All averages are left unnormalized for now.
-/

noncomputable section
namespace Bounds600
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] {t : ℕ} {x y : V}

def samples (V : Type*) [Fintype V] (t : ℕ) := (univ : Finset V).powersetCard t

@[simp] theorem sample_card (V : Type*) [Fintype V] (t : ℕ) :
    #(samples V t) = (Fintype.card V).choose t := by
  simp [samples]

@[simp] theorem sample_mem {S : Finset V} : S ∈ samples V t ↔ #S = t := by
  simp [samples]

theorem contain_sum (U : Finset V) (le : #U ≤ t) :
    ∑ S ∈ samples V t, (if U ⊆ S then 1 else 0 : ℕ) =
      (Fintype.card V-#U).choose (t-#U) := by
  rw [← card_filter]
  simpa only [samples,card_univ] using
    card_filter_powersetCard_subset U (univ : Finset V) t (subset_univ _) le

theorem mark_sum (ht : 1 ≤ t) (x : V) :
    ∑ S ∈ samples V t, mark S x = (Fintype.card V-1).choose (t-1) := by
  simpa [mark] using contain_sum ({x} : Finset V) (t := t) (by simpa)

theorem mark_two (ht : 2 ≤ t) (hne : x ≠ y) :
    ∑ S ∈ samples V t, mark S x * mark S y = (Fintype.card V-2).choose (t-2) := by
  have c : #({x,y} : Finset V) = 2 := by simp [hne]
  have h := contain_sum ({x,y} : Finset V) (t := t) (c.le.trans ht)
  rw [c] at h
  refine Eq.trans (sum_congr rfl fun S _ => ?_) h
  simp only [mark,Finset.subset_iff,mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  split_ifs <;> simp_all

def gross (m t : ℕ) := m.choose t + (m-1).choose (t-1) +
  (m-1).choose (t-1) + (m-2).choose (t-2)

theorem gross_sum (ht : 2 ≤ t) (hne : x ≠ y) :
    ∑ S ∈ samples V t, (1+mark S x)*(1+mark S y) = gross (Fintype.card V) t := by
  simp_rw [show ∀ a b : ℕ, (1+a)*(1+b) = 1+a+b+a*b from fun _ _ => by ring]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,mark_sum (by omega : 1 ≤ t),
    mark_sum (by omega : 1 ≤ t),mark_two ht hne,sum_const]
  simp [gross]

def collision (U S : Finset V) : ℕ := if 2 ≤ #(U ∩ S) then 1 else 0

omit [Fintype V] in
theorem no_collision {U S : Finset V} :
    collision U S = 0 ↔ #(U ∩ S) ≤ 1 := by
  unfold collision
  split <;> omega

omit [Fintype V] in
theorem collision_bound (U S : Finset V) :
    collision U S ≤ ∑ P ∈ U.powersetCard 2, (if P ⊆ S then 1 else 0 : ℕ) := by
  rw [← card_filter]
  unfold collision
  split
  next h =>
    have pos : 0 < #((U ∩ S).powersetCard 2) := by
      rw [card_powersetCard]
      exact Nat.choose_pos h
    obtain ⟨P,hP⟩ := card_pos.mp pos
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hP
    exact card_pos.mpr ⟨P,mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨sub.trans inter_subset_left,sz⟩,sub.trans inter_subset_right⟩⟩
  · exact Nat.zero_le _

theorem collisions (ht : 2 ≤ t) (U : Finset V) :
    ∑ S ∈ samples V t, collision U S ≤
      U.card.choose 2 * (Fintype.card V-2).choose (t-2) := by
  apply (sum_le_sum fun S (_ : S ∈ samples V t) => collision_bound U S).trans
  rw [sum_comm]
  have h : ∀ P ∈ U.powersetCard 2, (∑ S ∈ samples V t,
      (if P ⊆ S then 1 else 0 : ℕ)) = (Fintype.card V-2).choose (t-2) := by
    intro P hp
    have z := (mem_powersetCard.mp hp).2
    rw [contain_sum P (z.le.trans ht),z]
  exact (sum_congr rfl h).le.trans (by simp)

end Bounds600
