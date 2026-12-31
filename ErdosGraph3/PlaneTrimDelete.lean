import ErdosGraph3.PlaneTrimCounting

/-!
# Deleting every point on an overfull block

The remaining set automatically has the desired upper
bound. If it misses a block, all sampled points on that
block must belong to the union of the overfull blocks.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {p t r x y z : ℝ}

variable [Fintype L]

def high (A : L → Finset P) (x : ℝ) (S : Finset P) :=
  univ.filter fun i => x < (hits A S i:ℝ)

def trim (A : L → Finset P) (x : ℝ) (S : Finset P) := S \ combined A (high A x S)

lemma mem_high : i ∈ high A x S ↔ x < (hits A S i:ℝ) := by simp [high]

lemma outside_high (g : i ∈ high A x S) : hits A (trim A x S) i = 0 := by
  rw [hits,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro a e
  obtain ⟨u,v⟩ := mem_inter.mp e
  exact (mem_sdiff.mp v).2 (mem_combined.mpr ⟨i,g,u⟩)

lemma trim_le (S : Finset P) (A : L → Finset P) (a : 0 ≤ x) :
    Bounded A (trim A x S) x := by
  intro i
  by_cases g : i ∈ high A x S
  · rwa [outside_high g,Nat.cast_zero]
  rw [mem_high,not_lt] at g
  have b := hit_mono (A := A) (T := S) (S := trim A x S) sdiff_subset i
  exact (Nat.cast_le.mpr b).trans g

lemma lost (e : i ∈ missed A (trim A x S)) :
    A i ∩ S ⊆ combined A (high A x S) := by
  intro p v
  by_contra b
  have t := (mem_filter.mp e).2
  rw [hits,card_eq_zero] at t
  have a : p ∈ A i ∩ trim A x S :=
    mem_inter.mpr ⟨(mem_inter.mp v).1,mem_sdiff.mpr ⟨(mem_inter.mp v).2,b⟩⟩
  rw [t] at a
  exact notMem_empty _ a
#print axioms outside_high
#print axioms trim_le
#print axioms lost
end Bounds1159
