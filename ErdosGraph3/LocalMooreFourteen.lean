import ErdosGraph3.LocalMooreMatching

/-!
# A fourteenth vertex and the contradiction

An edge between two low-degree vertices has at least four
distinct neighbours in the degree-four class. Those neighbours
are independent, exceeding the capacity of the perfect matching.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

theorem impossible14 (f : Frame G S 14) : False := by
  obtain ⟨x,i,y,j,a,b,e⟩ := low_edge f
  let B := near G (high G S) x ∪ near G (high G S) y
  have v : B ⊆ high G S := union_subset (filter_subset _ _) (filter_subset _ _)
  have t : ∀ u ∈ B, ∀ w ∈ B, ¬G.Adj u w := by
    intro u l w r
    rcases mem_union.mp l with l|l <;> rcases mem_union.mp r with r|r
    · exact f.clear i (to_full l) (to_full r)
    · exact opposite f e a b l r
    · exact opposite f e.symm b a l r
    exact f.clear j (to_full l) (to_full r)
  have d : Disjoint (near G (high G S) x) (near G (high G S) y) := by
    refine disjoint_left.mpr fun z l r => ?_
    exact f.clear i (mem_near.mpr ⟨j,e⟩) (to_full l) (mem_near.mp r).2
  have q := matching_size f v t
  unfold B at q
  rw [card_union_of_disjoint d] at q
  have m := outside f i a
  have n := outside f j b
  unfold deg at m n
  omega

theorem fourteen (h : Limit G 4 3) : Limit G 14 23 := by
  intro S i
  by_contra! a
  exact impossible14 (build h (by decide) le_rfl i (thirteen h) a)

theorem range_cap (h : Limit G 4 3) (l : 4 ≤ n) (u : n ≤ 14) :
    Limit G n (2*n-5) := by
  rcases eq_or_lt_of_le l with e|v
  · subst n
    exact h
  rcases le_or_gt n 12 with b|b
  · exact twelve h v b
  obtain rfl|rfl : n = 13 ∨ n = 14 := by omega
  · exact thirteen h
  exact fourteen h
#print axioms impossible14
#print axioms fourteen
#print axioms range_cap
end Bounds667.Moore
