import ErdosGraph3.SparseRankMinimal
import ErdosGraph3.SparseRankSample

/-!
# Eliminating overloads before the independent set step

Delete every edge in any of the small families that strictly
exceed the density threshold. This permits an additive accounting
of the deletion cost, including when the families overlap.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

variable {V : Type*} {a b r k n m d s t : ℕ} {A B U S P Q : Finset (Finset V)}
  {e f g : Finset V}

def over (a b r k : ℕ) (U : Finset (Finset V)) :=
  U.powerset.filter fun A => A.Nonempty ∧ order A ≤ 3*k ∧ a*order A+b < b*#A+a*r

def ties (a b r k : ℕ) (U : Finset (Finset V)) :=
  U.powerset.filter fun A => 2 ≤ #A ∧ order A ≤ k ∧ Tight a b r A

@[simp] lemma mem_over : A ∈ over a b r k U ↔
    A ⊆ U ∧ A.Nonempty ∧ order A ≤ 3*k ∧ a*order A+b < b*#A+a*r := by simp [over]

@[simp] lemma mem_ties : A ∈ ties a b r k U ↔
    A ⊆ U ∧ 2 ≤ #A ∧ order A ≤ k ∧ Tight a b r A := by simp [ties]

def prune (H : Finset (Finset (Finset V))) (S : Finset (Finset V)) :=
  S \ ((H.filter (· ⊆ S)).biUnion id)

lemma prune_sub (H : Finset (Finset (Finset V))) (S : Finset (Finset V)) :
    prune H S ⊆ S := sdiff_subset

lemma prune_cost (H : Finset (Finset (Finset V))) (S : Finset (Finset V)) :
    (#S:ℝ) ≤ #(prune H S) + charges H (fun A => #A) S := by
  let T := H.filter (· ⊆ S)
  have q : T.biUnion id ⊆ S := by
    intro e h
    obtain ⟨A,u,v⟩ := mem_biUnion.mp h
    exact (mem_filter.mp u).2 v
  have d : #S ≤ #(prune H S) + ∑ A ∈ T, #A := by
    have f : #(T.biUnion id) ≤ ∑ A ∈ T, #A := card_biUnion_le
    have z : #(prune H S) = #S - #(T.biUnion id) := card_sdiff_of_subset q
    omega
  rw [charges,← sum_filter]
  exact_mod_cast d

theorem prune_mild (w : S ⊆ U) :
    Mild a b r (3*k) (prune (over a b r k U) S) := by
  intro A s h d
  by_contra! v
  have u := s.trans (prune_sub _ _)
  have e := mem_over.mpr ⟨u.trans w,h,d,v⟩
  obtain ⟨x,hx⟩ := h
  exact (mem_sdiff.mp (s hx)).2 (mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨e,u⟩,hx⟩)

theorem atoms_le_charges (w : S ⊆ U) (q : P ⊆ S) {δ : ℝ} (h : 0 ≤ δ) :
    (∑ A ∈ atoms a b r k P, δ^#A) ≤ charges (ties a b r k U) (fun A => δ^#A) S := by
  rw [charges,← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro A t
    obtain ⟨u,g⟩ := mem_atoms.mp t
    exact mem_filter.mpr ⟨mem_ties.mpr ⟨(u.trans q).trans w,g.many,g.small,g.tight⟩,u.trans q⟩
  intros
  positivity

#print axioms prune_cost
#print axioms prune_mild
#print axioms atoms_le_charges
end Bounds766.Rank
