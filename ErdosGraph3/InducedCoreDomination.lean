import ErdosGraph3.InducedCoreCost
import ErdosGraph3.InducedCoreReserve

/-!
# Every dense core has a small set of witnesses

Minimum degree 145 suffices for a two-fold total dominating
set of size at most one third of the vertices. Hence the core
of an admissible complement has at most k+1 vertices when n ≤ 3k.
-/

noncomputable section
namespace Bounds614
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

lemma short_rows (d : Floor G C 145) (u : T ⊆ C)
    (e : ∀ y ∈ C \ T, deg G (lack G C T) y ≤ 12) :
    12*#(lack G C T) ≤ #C := by
  have g (x) (i : x ∈ lack G C T) : 144 ≤ deg G (C \ T) x := by
    obtain ⟨a,b⟩ := mem_filter.mp i
    have w := apart G (show Disjoint (C \ T) T from
      Finset.disjoint_left.mpr fun _ j => (mem_sdiff.mp j).2) x
    have z := d x a
    rw [sdiff_union_of_subset u] at w
    omega
  have w := (sum_le_sum g).trans
    ((transpose G (lack G C T) (C \ T)).le.trans (sum_le_sum e))
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul] at w
  have := card_le_card (show C \ T ⊆ C from sdiff_subset)
  omega

theorem dominate (d : Floor G C 145) :
    ∃ T ⊆ C, 3*#T ≤ #C ∧ Sees G C T := by
  obtain ⟨T,u,a,b⟩ := partial_cover G C
  have i := short_rows d u b
  have w : Sees G (lack G C T) C := fun x j =>
    le_trans (by decide) (d x (mem_filter.mp j).1)
  obtain ⟨D,v,f,h⟩ := reserve w
  refine ⟨T ∪ D,union_subset u v,?_,?_⟩
  · have := card_union_le T D
    omega
  intro x j
  by_cases g : 2 ≤ deg G T x
  · exact g.trans (mono _ subset_union_left _)
  exact (h x (mem_filter.mpr ⟨j,lt_of_not_ge g⟩)).trans (mono _ subset_union_right _)

theorem small_core (g : Avoids G S k) (h : #S ≤ 3*k) (u : C ⊆ S)
    (d : Floor G C 145) : #C ≤ k+1 := by
  by_contra! a
  obtain ⟨T,v,p,w⟩ := dominate d
  have := card_le_card u
  obtain ⟨B,l,r,b⟩ := exists_subsuperset_card_eq v (by omega : #T ≤ k+2) a
  exact g (r.trans u) b (w.mono r l)

#print axioms short_rows
#print axioms dominate
#print axioms small_core
end Bounds614
