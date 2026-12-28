import ErdosGraph3.CubePatterns

/-!
# Multilinear expansion of a pattern test over F₂

The expansion contains every support between the required one-bits
and the full mask. When any forbidden one-bit occurs, pairing each
term with the term that toggles its index cancels the entire sum.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V]

def conjunction (S t x : Finset V) : ZMod 2 := if agrees S t x then 1 else 0

def termCoeff (S t s : Finset V) : ZMod 2 :=
  if S ∩ t ⊆ s ∧ s ⊆ S then 1 else 0

theorem termCoeff_add {S t : Finset V} {b : V} (u : b ∈ S) (v : b ∉ t)
    (s : Finset V) : termCoeff S t (insert b s) = termCoeff S t s := by
  have g : S ∩ t ⊆ insert b s ↔ S ∩ t ⊆ s := by
    refine ⟨fun h a ha => ?_,fun h => h.trans (subset_insert _ _)⟩
    exact (mem_insert.mp (h ha)).resolve_left (fun e => v (e ▸ (mem_inter.mp ha).2))
  simp only [termCoeff,g,insert_subset_iff,u,true_and]

theorem sum_conjunction (S t x : Finset V) :
    ∑ s ∈ x.powerset, termCoeff S t s = conjunction S t x := by
  by_cases e : ∃ b ∈ S, b ∈ x ∧ b ∉ t
  · obtain ⟨b,hb,bx,bt⟩ := e
    have n : ¬agrees S t x := fun h => bt ((h b hb).mp bx)
    have r := sum_powerset_insert (notMem_erase b x) (termCoeff S t)
    rw [insert_erase bx] at r
    simp only [termCoeff_add hb bt] at r
    rw [r,conjunction,if_neg n]
    exact ZModModule.add_self _
  have sub : x ∩ S ⊆ t := by
    intro b h
    have u := mem_inter.mp h
    exact not_not.mp fun nt => e ⟨b,u.2,u.1,nt⟩
  by_cases p : S ∩ t ⊆ x
  · have g : agrees S t x := fun b hb =>
      ⟨fun h => sub (mem_inter.mpr ⟨h,hb⟩),fun h => p (mem_inter.mpr ⟨hb,h⟩)⟩
    rw [conjunction,if_pos g,sum_eq_single_of_mem _ (mem_powerset.mpr p)]
    · exact if_pos ⟨Subset.rfl,inter_subset_left⟩
    · intro s hs ne
      refine if_neg fun h => ne (Subset.antisymm ?_ h.1)
      exact fun b hb => mem_inter.mpr
        ⟨h.2 hb,sub (mem_inter.mpr ⟨mem_powerset.mp hs hb,h.2 hb⟩)⟩
  · have g : ¬agrees S t x := fun h => p fun b hb =>
      (h b (mem_inter.mp hb).1).mpr (mem_inter.mp hb).2
    rw [conjunction,if_neg g]
    exact sum_eq_zero fun _ hs => if_neg fun h => p (h.1.trans (mem_powerset.mp hs))

theorem term_evaluation [Fintype V] {S : Finset V} {i : V} (hi : i ∉ S) (t x : Finset V) :
    ∑ s ∈ (bits univ i x).powerset, termCoeff S t s = conjunction S t x := by
  have p (j : V) (hj : j ∈ S) : j ∈ bits univ i x ↔ j ∈ x := by
    have e : j ≠ i := by rintro rfl; contradiction
    simp [e]
  have g : agrees S t (bits univ i x) ↔ agrees S t x :=
    ⟨fun h j hj => (p j hj).symm.trans (h j hj),fun h j hj => (p j hj).trans (h j hj)⟩
  rw [sum_conjunction,conjunction,conjunction,propext g]

#print axioms sum_conjunction
#print axioms term_evaluation
end Bounds86
