import ErdosGraph3.TwelveDense
import ErdosGraph3.RainbowWalks
import Mathlib.Data.Fintype.BigOperators

/-!
# Twelve disjoint sets with small local error

Each group has size s. The deficit e counts even the missing
loop in the group containing the vertex. A core need not
cover all vertices.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} {c : V → V → I} {U : I → Finset V}
variable {d s e q : ℕ}

def pool (c : V → V → I) (U : I → Finset V) (x : V) (i a : I) :=
  {y ∈ U i | x ≠ y ∧ c x y = a}

def profile (c : V → V → I) (U : I → Finset V) (x : V) : Mass :=
  fun i a => #(pool c U x i a)

def union (U : I → Finset V) := univ.biUnion U

structure Core (c : V → V → I) (U : I → Finset V) (s e : ℕ) : Prop where
  size : ∀ i, #(U i) = s
  disj : ((univ : Finset I) : Set I).PairwiseDisjoint U
  near : ∀ i, ∀ x ∈ U i, ∀ j, s ≤ profile c U x j (L i j) + e

def Correct (U : I → Finset V) (τ : V → I) : Prop :=
  ∀ i, ∀ x ∈ U i, τ x = i

def Close (c : V → V → I) (U : I → Finset V) (x : V) (a : I) (s b : ℕ) : Prop :=
  ∀ j, s ≤ profile c U x j (L a j) + b

theorem inside {i : I} {x : V} (h : x ∈ U i) : x ∈ union U :=
  mem_biUnion.mpr ⟨i,mem_univ i,h⟩

theorem Core.size_union (h : Core c U s e) : #(union U) = 12*s := by
  rw [union,card_biUnion h.disj]
  simp [h.size]

theorem Core.label (h : Core c U s e) : ∃ τ, Correct U τ := by
  have point (x : V) : ∃ i : I, ∀ j, x ∈ U j → i = j := by
    by_cases hx : x ∈ union U
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      refine ⟨i,fun j hj => ?_⟩
      by_contra ne
      exact disjoint_left.mp (h.disj (mem_univ i) (mem_univ j) ne) hi hj
    · exact ⟨0,fun _ hj => (hx (inside hj)).elim⟩
  choose τ ht using point
  exact ⟨τ,fun i x hx => ht x i hx⟩

theorem profile_row (c : V → V → I) (U : I → Finset V) (x : V) (i : I) :
    #(U i) ≤ (∑ a, profile c U x i a) + 1 := by
  have h (a : I) : pool c U x i a =
      {y ∈ (U i).erase x | c x y = a} := by
    ext y
    simp only [pool,mem_filter,mem_erase]
    grind
  unfold profile
  simp_rw [h]
  rw [sum_card_fiberwise_eq_card_filter]
  rw [filter_true_of_mem (fun _ _ => mem_univ _)]
  by_cases hx : x ∈ U i
  · rw [card_erase_of_mem hx]; omega
  rw [erase_eq_of_notMem hx]
  omega

variable [Fintype V]

theorem Core.margins (h : Core c U s e) (hc : Balanced c d) (x : V) :
    Margins (profile c U x) d (d-s+1) := by
  constructor
  · intro i
    have := profile_row c U x i
    rw [h.size] at this
    omega
  intro a
  unfold profile pool
  have hs : ((univ : Finset I) : Set I).PairwiseDisjoint
      (fun i => {y ∈ U i | x ≠ y ∧ c x y = a}) := by
    intro i hi j hj ne
    exact (h.disj hi hj ne).mono (filter_subset _ _) (filter_subset _ _)
  rw [← card_biUnion hs,← hc.degree x a]
  apply card_le_card
  intro y hy
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
  simp only [mem_filter,mem_univ,true_and] at hi ⊢
  exact hi.2

#print axioms Core.margins
end Bounds811.Twelve
