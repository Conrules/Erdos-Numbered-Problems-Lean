import ErdosGraph3.InducedMetricShortcut

/-!
# Preserving parity and the lower length bound

A row containing the shortcut expands to a dense set with one additional
edge and at most one additional vertex. Its mass is unchanged.
-/

noncomputable section
namespace Bounds614.Metric
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

/-- Odd lengths occur precisely on edges incident to the distinguished vertex. -/
def RootParity (z : V) (w : Finset V → ℕ) (F : Finset (Finset V)) :=
  ∀ e ∈ F, Odd (w e) ↔ z ∈ e

lemma RootParity.sub (u : RootParity z w F) (i : H ⊆ F) : RootParity z w H :=
  fun _ j => u _ (i j)

lemma RootParity.step (u : RootParity z w (H ∪ spokes x S))
    (q : x ∉ S) (v : #S = 2) : RootParity z (bypass w x S) (insert S H) := by
  intro e i
  rw [bypass]
  split
  · rename_i y
    subst e
    obtain ⟨a,b,g,rfl⟩ := card_eq_two.mp v
    have l := u _ (mem_union_right _
      (spoke_mem (show a ∈ ({a,b} : Finset V) by simp) x))
    have r := u _ (mem_union_right _
      (spoke_mem (show b ∈ ({a,b} : Finset V) by simp) x))
    rw [spoke_mass,sum_pair g,Nat.odd_add,←Nat.not_odd_iff_even,l,r]
    simp only [mem_insert,mem_singleton] at q ⊢
    grind
  rename_i t
  exact u _ (mem_union_left _ ((mem_insert.mp i).resolve_left t))

theorem shortcut_lower (l : Lower w (H ∪ spokes x S) k) (p : Pairs (H ∪ spokes x S))
    (b : x ∉ nodes H) (q : x ∉ S) (v : #S = 2) :
    Lower (bypass w x S) (insert S H) k := by
  intro J a
  by_cases i : S ∈ J
  · have j : J.erase S ⊆ H := fun _ t => (mem_insert.mp
      (a.sub (mem_erase.mp t).2)).resolve_left (mem_erase.mp t).1
    have e : x ∉ nodes (J.erase S) := fun y => b (nodes_sub j y)
    have c : Pairs (insert S H) := by
      intro f u
      rcases mem_insert.mp u with rfl|t
      · exact v
      exact p _ (mem_union_left _ t)
    have d := a.even.dense (c.sub a.sub) a.active
    have m := star_dense (r:=0) e q (notMem_erase S J) v
    rw [insert_erase i] at m
    have y := conserved w e (notMem_erase S J)
    rw [insert_erase i] at y
    rw [y]
    exact l.dense p (union_subset_union j (Subset.refl _)) (m.mpr d)
  have j : J ⊆ H := fun _ t =>
    (mem_insert.mp (a.sub t)).resolve_left (fun y => i (y ▸ t))
  rw [unchanged w x i]
  exact l ⟨j.trans subset_union_left,a.even,a.active⟩

#print axioms RootParity.step
#print axioms shortcut_lower
end Bounds614.Metric
