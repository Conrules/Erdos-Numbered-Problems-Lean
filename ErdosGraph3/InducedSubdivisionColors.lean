import ErdosGraph3.InducedSubdivisionFour

/-!
# All triangle lengths agree

With only three active paths there must be three endpoints.
There are no opposite edges on these endpoints, so the three colors are used.
-/

noncomputable section
namespace Bounds614.Subdivision
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (edges edge_rep edge_subset star_card pair_mem to_pair)
open Sum (inl inr)
open Assembly (Supported Exterior Witness)
variable {B E : Type} {A : Finset B} {P Q : Finset E}
  {S T Y : Finset (B ⊕ E × ℕ)} {e f : E} {x y z : B}
  {k n m d p q r t i j : ℕ}

lemma enough_ends {D : Network B E} (h : Ends D A P) (v : P.Nonempty) : 2 ≤ #A := by
  obtain ⟨e,i⟩ := v
  exact one_lt_card.mpr ⟨D.src e,(h _ i).1,D.dst e,(h _ i).2,D.proper e⟩

lemma many_paths (D : Network B E) (h : m ≤ #P) (l : ∀ e ∈ P, d ≤ D.span e)
    (q : t+#P = #A + total D P) : #A+m*(d-1) ≤ t := by
  have a := min_total D P l
  have g := min_total D P (m:=1) (fun e _ => le_trans (by decide) (D.large e))
  rw [Nat.mul_one] at g
  have v := Nat.mul_le_mul_right (d-1) h
  rw [Nat.mul_sub #P _ _,Nat.mul_one] at v
  omega

variable {U : Finset (Fin 4)} {R : Finset (Fin 6)} {w : 24 ≤ k}

lemma four_in (h : Ends (tetra k w) U R) {a b : Fin 6} (i : a ∈ R) (j : b ∈ R) :
    four_ends a b ⊆ U := by
  simp only [four_ends,insert_subset_iff,singleton_subset_iff]
  exact ⟨(h _ i).1,(h _ i).2,(h _ j).1,(h _ j).2⟩

lemma three_branches (h : Ends (tetra k w) U R) (e : R.Nonempty) (b : #U ≤ #R) :
    3 ≤ #U := by
  obtain ⟨x,i,y,j,r⟩ := one_lt_card.mp ((enough_ends h e).trans b)
  exact (two4 x y r).trans (card_le_card (four_in h i j))

lemma three_colors (h : Ends (tetra k w) U R) (a : #U ≤ 3) (b : #R = 3) :
    total (tetra k w) R = k := by
  have l : Set.InjOn color4 R := by
    intro x i y j u
    by_contra v
    have := (opposite4 x y v u).trans (card_le_card (four_in h i j))
    omega
  have r : R.image color4 = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn l,b];simp)
  have t := all_colors k
  rw [←r,sum_image l] at t
  exact t

#print axioms enough_ends
#print axioms many_paths
#print axioms three_branches
#print axioms three_colors
end Bounds614.Subdivision
