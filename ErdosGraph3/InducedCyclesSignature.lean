import ErdosGraph3.InducedCyclesTwo

/-!
# Signatures in the cycle space

Group edges by their membership in all nonempty even sets.
Removing one representative excludes the whole group from subsequent rows.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

/-- Two edges have the same signature if they lie in the same rows. -/
def sig (F : Finset (Finset V)) (e : Finset V) : Set (Finset (Finset V)) :=
  {J | Row F J ∧ e ∈ J}

def signatures (F : Finset (Finset V)) := F.image (sig F)

def part (F : Finset (Finset V)) (s : Set (Finset (Finset V))) :=
  F.filter fun e => sig F e = s

variable {s : Set (Finset (Finset V))}

lemma part_sub : part F s ⊆ F := filter_subset _ _

lemma part_of (i : e ∈ F) : e ∈ part F (sig F e) := mem_filter.mpr ⟨i,rfl⟩

lemma populated (h : s ∈ signatures F) : (part F s).Nonempty := by
  obtain ⟨e,i,rfl⟩ := mem_image.mp h
  exact ⟨_,part_of i⟩

lemma Row.agree (a : Row F J) (h : sig F e = sig F f) : e ∈ J ↔ f ∈ J := by
  have q : J ∈ sig F e ↔ J ∈ sig F f := by rw [h]
  exact ⟨fun i => (q.mp ⟨a,i⟩).2,fun i => (q.mpr ⟨a,i⟩).2⟩

lemma miss_part (a : Row (F.erase e) J) : Disjoint (part F (sig F e)) J := by
  refine disjoint_left.mpr fun f i j => ?_
  have q := (a.up (erase_subset _ _)).agree (mem_filter.mp i).2
  exact notMem_erase _ _ (a.sub (q.mp j))

lemma total_parts (F : Finset (Finset V)) (u : Finset V → ℕ) :
    ∑ s ∈ signatures F, ∑ e ∈ part F s, u e = ∑ e ∈ F, u e :=
  sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem (sig F)) u

theorem sum_inc (F : Finset (Finset V)) (x : V) :
    ∑ s ∈ signatures F, inc (part F s) x = inc F x := by
  simp only [inc,card_filter]
  exact total_parts F _

theorem sum_weight (F : Finset (Finset V)) (z : V) :
    ∑ s ∈ signatures F, weight z (part F s) = weight z F :=
  total_parts F _

#print axioms miss_part
#print axioms sum_inc
#print axioms sum_weight
end Bounds614.Cycles
