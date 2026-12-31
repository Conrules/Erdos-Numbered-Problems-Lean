import ErdosGraph3.PlaneTrimDelete
import Mathlib.Data.Finset.Powerset

/-!
# A certificate for a missed block

Suppose a block had at least d sampled points before
deletion and was not itself overfull. If it becomes empty,
d distinct other overfull blocks meet it at d distinct
sampled points. For each fixed group of blocks these
points are determined before sampling.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {p t r x y z : ℝ}

lemma subcover (w : S ⊆ combined A U) :
    ∃ V ⊆ U, S ⊆ combined A V ∧ V.card ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,empty_subset _,le_rfl⟩
  | @insert a S b ih =>
    obtain ⟨j,v,g⟩ := mem_combined.mp (w (mem_insert_self _ _))
    obtain ⟨V,e,u,m⟩ := ih ((subset_insert _ _).trans w)
    refine ⟨insert j V,insert_subset v e,?_,?_⟩
    · rw [combined,biUnion_insert]
      exact insert_subset (mem_union_left _ g) (u.trans subset_union_right)
    rw [card_insert_of_notMem b]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right m 1)

variable [Fintype L]

def groups (A : L → Finset P) (i : L) (d : ℕ) : Finset (Finset L) :=
  (univ.powersetCard d).filter fun U => i ∉ U ∧ (trace A i U).card = d

lemma mem_groups : U ∈ groups A i d ↔
    U.card = d ∧ i ∉ U ∧ (trace A i U).card = d := by
  simp [groups,mem_powersetCard]

def witness (A : L → Finset P) (i : L) (x : ℝ) (U : Finset L) (S : Finset P) :=
  trace A i U ⊆ S ∧ U ⊆ high A x S

theorem Family.witnesses (h : Family A n) (e : i ∈ missed A (trim A x S))
    (g : i ∉ high A x S) (v : d ≤ hits A S i) :
    ∃ U ∈ groups A i d, witness A i x U S := by
  change d ≤ (A i ∩ S).card at v
  obtain ⟨X,a,b⟩ := exists_subset_card_eq v
  obtain ⟨U,f,s,t⟩ := subcover (a.trans (lost e))
  have j : i ∉ U := fun w => g (f w)
  have l : X ⊆ trace A i U := subset_inter (a.trans inter_subset_left) s
  have c := h.trace_card j
  have r := card_le_card l
  have y : X = trace A i U := eq_of_subset_of_card_le l (c.trans t)
  refine ⟨U,mem_groups.mpr ⟨by omega,j,by omega⟩,?_,f⟩
  rw [← y]
  exact a.trans inter_subset_right
#print axioms subcover
#print axioms mem_groups
#print axioms Family.witnesses
end Bounds1159
