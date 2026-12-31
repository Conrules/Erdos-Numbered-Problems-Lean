import ErdosGraph3.PlaneRepairBase
import Mathlib.Data.Finset.Union

/-!
# Incidences with a fixed block

The trace of d other blocks on a specified block has
at most d points. Their union outside the block has
at most dn points and is disjoint from the trace.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {p t r x y z : ℝ}

def combined (A : L → Finset P) (U : Finset L) := U.biUnion A

def trace (A : L → Finset P) (i : L) (U : Finset L) :=
  A i ∩ combined A U

def outside (A : L → Finset P) (i : L) (U : Finset L) :=
  combined A U \ A i

lemma separate (A : L → Finset P) (i : L) (U : Finset L) :
    Disjoint (trace A i U) (outside A i U) := by
  rw [disjoint_left]
  exact fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).1

lemma mem_combined {a : P} : a ∈ combined A U ↔ ∃ j ∈ U, a ∈ A j := mem_biUnion

variable [Fintype L]

lemma Family.combined_card (h : Family A n) (U : Finset L) :
    (combined A U).card ≤ U.card*n := by
  refine (card_biUnion_le).trans_eq ?_
  simp [h.uniform]

lemma Family.outside_card (h : Family A n) (i : L) (U : Finset L) :
    (outside A i U).card ≤ U.card*n :=
  (card_le_card sdiff_subset).trans (h.combined_card U)

lemma Family.trace_card (h : Family A n) (e : i ∉ U) :
    (trace A i U).card ≤ U.card := by
  change hits A (combined A U) i ≤ _
  induction U using Finset.induction_on with
  | empty => simp [combined,hits]
  | @insert j U a ih =>
    rw [mem_insert,not_or] at e
    rw [combined,biUnion_insert,card_insert_of_notMem a]
    refine (hit_union A _ _ i).trans ?_
    have t : hits A (A j) i ≤ 1 := h.linear e.1
    have b := ih e.2
    change hits A (A j) i + hits A (combined A U) i ≤ U.card+1
    omega
#print axioms separate
#print axioms Family.trace_card
#print axioms Family.outside_card
end Bounds1159
