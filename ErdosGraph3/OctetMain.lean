import ErdosGraph3.OctetPoles
import ErdosGraph3.OctetImpossible

/-!
# Rainbow K(2,4) on eight rows and on separated poles

Partial results on Erdős #811. A column-permutation array of
shape 8 by 8d with each symbol used d times per row always has
a rainbow 2 by 4 rectangle. Columns may repeat, with no Latin
square assumption across the columns. We also allow ties,
missing columns and arbitrary forbidden sets for each row pair.

In the complete graph setting the eight chosen poles must have
sufficiently few agreements in total. This does not decide the
unrestricted balanced colouring problem. For the biclique
classification background see github.com/Javilop/erdos-811-bicliques.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {V : Type*} {d m : ℕ} {X : I → V → I} {U : Finset V}

def collisions (X : I → V → I) (U : Finset V) :=
  ∑ p ∈ pairs, #(ties (X p.1) (X p.2) U)

theorem rectangular (ha : ∀ i, cap (X i) U d) (hm : 8*d ≤ #U+m)
    {B : I × I → Finset V} (hd : 16*(collisions X U + bans B) + 232*m < d) :
    ∃ i j : I, i < j ∧ Rainbow (X i) (X j) (U \ B (i,j)) := by
  have h : 16*(loss X (fun _ => U)+bans B) + 224*m + 8*m < d := by
    change 16*(collisions X U+bans B) + 224*m + 8*m < d
    omega
  obtain ⟨⟨i,j⟩,hp,hr⟩ := forced (fun _ => impossible) ha hm
    (fun p _ => ⟨Subset.refl _,hm,ha p.1,ha p.2⟩) h
  exact ⟨i,j,in_pairs.mp hp,hr⟩

theorem rainbow_rect (ha : ∀ i, cap (X i) U d) (hm : 8*d ≤ #U+m)
    (hd : 16*collisions X U + 232*m < d) :
    ∃ i j : I, i < j ∧ Rainbow (X i) (X j) U := by
  simpa using rectangular (B := fun _ => ∅) ha hm (by simpa [bans] using hd)

theorem permutation_rectangle (hd : 0 < d) (hu : #U = 8*d)
    (ha : ∀ i t, #{z ∈ U | X i z = t} = d)
    (hp : ∀ z ∈ U, Function.Injective (fun i => X i z)) :
    ∃ i j : I, i < j ∧ ∃ Z ⊆ U, #Z = 4 ∧
      Function.Bijective (fun p : Z × Bool =>
        if p.2 then X i p.1 else X j p.1) := by
  have hz : collisions X U = 0 := by
    refine sum_eq_zero fun p h => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact (in_pairs.mp h).ne (hp z hz he)
  exact rainbow_rect (d := d) (m := 0) (X := X) (U := U) (fun i t => (ha i t).le)
    (by omega) (by omega)

variable [Fintype V] {c : V → V → I} {x : I → V}

theorem poles (hc : Balanced c d) (hx : Function.Injective x)
    {B : I × I → Finset V} (hd : 16*(overlap c x+bans B)+280 < d) :
    ∃ i j : I, i < j ∧ Avoiding c (x i) (x j) (B (i,j)) := by
  have hs := forced (fun _ => impossible) (X := fun i => c (x i))
    (common_cap hc x) (common_size hc x) (W := columns x) (B := B) (t := 1)
    (fun p _ => column_spec hc x p) (by rw [overlap_eq]; omega)
  obtain ⟨⟨i,j⟩,hp,hr⟩ := hs
  exact ⟨i,j,in_pairs.mp hp,avoiding (hx.ne (in_pairs.mp hp).ne) hr⟩

theorem separated_poles (hc : Balanced c d) (hx : Function.Injective x)
    (hd : 16*overlap c x+280 < d) :
    ∃ i j : I, i < j ∧ RainbowAt c (x i) (x j) := by
  obtain ⟨i,j,lt,ne,Z,sz,h,bij⟩ := poles (B := fun _ => ∅) hc hx (by simpa [bans] using hd)
  exact ⟨i,j,lt,ne,Z,sz,fun z hz => ⟨(h z hz).1,(h z hz).2.1⟩,bij⟩

#print axioms rectangular
#print axioms rainbow_rect
#print axioms permutation_rectangle
#print axioms poles
#print axioms separated_poles
end Bounds811.Octet
