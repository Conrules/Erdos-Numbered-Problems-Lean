import ErdosGraph3.InducedBallSeparate
import ErdosGraph3.InducedBallExpand

/-!
# Making vertices optional

Delete a prescribed number of vertices with bounded impact
on the surviving minimum degree and on the number of exceptions.
-/

noncomputable section
namespace Bounds614.Balls
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds667.Growth (branch branch_head branch_sub branch_tail branch_step assemble fan_size)
variable {o : V} {W R : Finset V}

theorem set_aside (f : Floor G C d) (a : (d+1)*((d*d+1)*l) ≤ #C) :
    ∃ O ⊆ C, #O = l ∧ ∃ W : Finset V, #W ≤ l*d ∧
      ∀ x ∈ C, d ≤ deg G (C \ O) x + 1 ∧ (x ∉ W → d ≤ deg G (C \ O) x) := by
  have h := fun x i => chosen (f x i)
  choose! P u v w using h
  have g : ∀ x ∈ C, P x ⊆ C ∧ #(P x) = d := fun x i => ⟨u x i,v x i⟩
  obtain ⟨O,b,e,j⟩ := pick g (le_of_mul_le_mul_left (a.trans (many g)) (by omega))
    (Subset.refl _)
  refine ⟨O,b.trans (filter_subset _ _),e,O.biUnion (users C P),?_,?_⟩
  · rw [← e]
    exact card_biUnion_le_card_mul _ _ d (fun _ i => (mem_filter.mp (b i)).2)
  intro x i
  constructor
  · have t : #(P x ∩ O) ≤ 1 := by
      apply card_le_one.mpr
      intro y p z q
      exact j x i y (mem_inter.mp p).1 z (mem_inter.mp q).1
        (mem_inter.mp p).2 (mem_inter.mp q).2
    have m : P x \ O ⊆ C \ O := sdiff_subset_sdiff (u x i) (Subset.refl _)
    have k := contained m (fun y r => w x i y (sdiff_subset r))
    have z := card_sdiff_add_card_inter (P x) O
    rw [v x i] at z
    omega
  intro t
  rw [← v x i]
  refine contained ?_ (w x i)
  intro y r
  exact mem_sdiff.mpr ⟨u x i r,fun o => t (mem_biUnion.mpr
    ⟨y,o,use_iff.mpr ⟨i,r⟩⟩)⟩

theorem options (f : Floor G C 3) (a : 40*l ≤ #C) :
    ∃ O ⊆ C, #O = l ∧ Sees G C (C \ O) ∧
      ∃ W : Finset V, #W ≤ 3*l ∧ StrongOff G (C \ O) W := by
  obtain ⟨O,b,e,W,p,u⟩ := set_aside f (l:=l) (by omega)
  exact ⟨O,b,e,fun x i => by have := (u x i).1; omega,
    W,by omega,fun x i => (u x (sdiff_subset i)).2⟩

theorem options_four (f : Floor G C 4) (a : 85*l ≤ #C) :
    ∃ O ⊆ C, #O = l ∧ Sees G C (C \ O) ∧ StrongOff G (C \ O) ∅ := by
  obtain ⟨O,b,e,W,p,u⟩ := set_aside f (l:=l) (by omega)
  exact ⟨O,b,e,fun x i => by have := (u x i).1; omega,
    fun x i _ => by have := (u x (sdiff_subset i)).1; omega⟩

#print axioms set_aside
#print axioms options
#print axioms options_four
end Bounds614.Balls
