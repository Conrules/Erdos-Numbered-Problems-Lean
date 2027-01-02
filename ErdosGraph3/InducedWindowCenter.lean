import ErdosGraph3.InducedWindowPrice

/-!
# A larger range from two passes

Choosing prices 25 and 5 gives a two-neighbour dominating set
of relative size at most 7/25 already at minimum degree 101.
This makes the core argument work up to n = 7k/2.
-/

noncomputable section
namespace Bounds614.Window
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

theorem two_pass (f : Floor G C 101) : ∃ A ⊆ C, 25*#A ≤ 7*#C ∧ Sees G C A := by
  obtain ⟨S,u,b,h⟩ := improve (d:=100) f (empty_subset C) 25
  obtain ⟨T,v,a,j⟩ := improve (d:=100) f u 5
  have w : Sees G (lack G C T) C := fun x i =>
    le_trans (by decide) (f x (mem_filter.mp i).1)
  obtain ⟨D,l,r,g⟩ := reserve w
  refine ⟨T ∪ D,union_subset v l,?_,?_⟩
  · have := card_union_le T D
    have := card_le_card (show lack G C ∅ ⊆ C from filter_subset _ _)
    rw [card_empty] at b
    omega
  intro x i
  by_cases t : 2 ≤ deg G T x
  · exact t.trans (mono _ subset_union_left _)
  exact (g x (mem_filter.mpr ⟨i,lt_of_not_ge t⟩)).trans (mono _ subset_union_right _)

lemma gap_bound (p : 3000 ≤ k) (l : 2*n ≤ 7*k)
    (e : (k+1).choose 2 + 101*c ≤ c.choose 2 + 101*n) :
    k+1 ≤ c+280 := by
  by_contra! z
  have w : c+280 ≤ k := by omega
  have b : 482 ≤ k+c := by omega
  have v := Nat.mul_le_mul_left (k+c-482) w
  have r := Nat.sub_add_cancel b
  nlinarith only [p,e,l,twice c,twice (k+1),v,
    congrArg (fun t => t*k) r,congrArg (fun t => t*(c+280)) r]

theorem center (g : Avoids G S k) (h : 2*#S ≤ 7*k) (p : 3000 ≤ k)
    (e : (k+1).choose 2 ≤ #(edges G S)) :
    ∃ C ⊆ S, #C ≤ k+1 ∧ k+1 ≤ #C+280 ∧
      ∃ T ⊆ C, 25*#T ≤ 7*#C ∧ Sees G C T := by
  obtain ⟨C,i,d,j⟩ := select_core G S 101
  obtain ⟨T,u,b,w⟩ := two_pass d
  have l : #C ≤ k+1 := by
    by_contra! q
    have := card_le_card i
    obtain ⟨R,v,a,t⟩ := exists_subsuperset_card_eq u (by omega : #T ≤ k+2) q
    exact g (a.trans i) t (w.mono a v)
  have := capacity G C
  exact ⟨C,i,l,gap_bound p h (by omega),T,u,b,w⟩

#print axioms two_pass
#print axioms gap_bound
#print axioms center
end Bounds614.Window
