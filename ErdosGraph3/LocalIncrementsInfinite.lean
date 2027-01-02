import ErdosGraph3.LocalIncrementsPersistence

/-!
# Arbitrarily many simultaneous fixed steps

The threshold for the order may depend on the chosen finite
family. The indices themselves can be taken in an explicit
quadratic interval, starting as far to the right as desired.
-/

noncomputable section
namespace Bounds667.Increments
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Propagation (saving sigma positive converges)
open Sphere (steps)
open scoped Topology

theorem simultaneous (t : ℕ) :
    ∃ (Q : Finset ℕ) (P : ℕ), #Q = t ∧ Q ⊆ Icc 1 ((t+1).choose 2) ∧
      ∀ p ≥ P, Q ⊆ steps p := by
  obtain ⟨Q,h,j⟩ := exists_subset_card_eq (show t ≤ _ by simpa using permanent (t+1))
  have u : ∀ᶠ p in atTop, ∀ q ∈ Q, q ∈ steps p :=
    (eventually_all_finset _).mpr (fun _ i => (mem_filter.mp (h i)).2.2)
  obtain ⟨P,v⟩ := eventually_atTop.1 u
  exact ⟨Q,P,j,h.trans (filter_subset _ _),fun p l _ i => v p l _ i⟩

theorem many (a m : ℕ) (e : 1 ≤ a) :
    ∃ Q : Finset ℕ, #Q = m ∧ Q ⊆ Icc a ((a+m).choose 2) ∧
      ∀ q ∈ Q, sigma q < sigma (q+1) ∧ Persistent q := by
  have b : a ≤ (a+m).choose 2 + 1 := by
    have v := Sphere.pairs (show 1 ≤ a+m by omega)
    omega
  have w := limiting (t := a+m) e b (Nat.lt_succ_self _)
  obtain ⟨Q,h,j⟩ := exists_subset_card_eq (Nat.le_of_add_le_add_left w)
  refine ⟨Q,j,?_,?_⟩
  · intro q i
    obtain ⟨u,v⟩ := mem_Ico.mp (mem_filter.mp (h i)).1
    exact mem_Icc.mpr ⟨u,Nat.le_of_lt_succ v⟩
  intro q i
  obtain ⟨u,v⟩ := mem_filter.mp (h i)
  exact ⟨v,persists (e.trans (mem_Ico.mp u).1) v⟩

theorem infinite : Set.Infinite {q : ℕ | Persistent q} := by
  intro f
  obtain ⟨N,h⟩ := f.bddAbove
  obtain ⟨Q,j,t,w⟩ := many (N+1) 1 (by omega)
  obtain ⟨q,i⟩ := card_pos.mp (show 0 < #Q by omega)
  have l := (mem_Icc.mp (t i)).1
  exact l.not_gt (Nat.lt_succ_of_le (h (show q ∈ _ from (w q i).2)))

#print axioms simultaneous
#print axioms many
#print axioms infinite
end Bounds667.Increments
