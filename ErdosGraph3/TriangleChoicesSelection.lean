import ErdosGraph3.TriangleChoicesTriangle

/-!
# Keeping an edge in each dense set

Given fewer than 2^b sets to test, a single triangle-free
spanning subgraph meets each one with at least 3d·2^d·b
original edges.
-/

noncomputable section
namespace Bounds667.Choices
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds159.Weight (Book)

variable [Fintype V] {σ : Finset (Finset V)}

def factor (d : ℕ) := d*3*2^d

lemma missed_of_independent (i : (prune G σ)ᶜ.IsClique (S : Set V)) :
    σ ∈ missed (support G) (desired G) (edges G S) := by
  apply avoids.mpr
  intro E j
  obtain ⟨x,a,y,b,e,rfl⟩ := edge_rep j
  exact fun t => (i a b e.ne).2 ⟨e,t⟩

lemma count (p : 1 ≤ d) (h : Book G univ (d+1)) (l : factor d*b ≤ #(edges G S)) :
    #(missed (support G) (desired G) (edges G S)) * 2^b ≤
      Fintype.card (Finset (Finset V)) := by
  refine (tests p h).count ?_ l
  intro E j
  obtain ⟨x,_,y,_,e,rfl⟩ := edge_rep j
  exact to_pair (mem_univ _) (mem_univ _) e

theorem selection (p : 1 ≤ d) (h : Book G univ (d+1))
    (F : Finset (Finset V)) (a : #F < 2^b) :
    ∃ σ, ∀ S ∈ F, (prune G σ)ᶜ.IsClique (S : Set V) → #(edges G S) < factor d*b := by
  by_contra! t
  let U := F.filter fun S => factor d*b ≤ #(edges G S)
  let N := Fintype.card (Finset (Finset V))
  let M (S : Finset V) := missed (support G) (desired G) (edges G S)
  have c : univ ⊆ U.biUnion M := by
    intro σ _
    obtain ⟨S,i,j,r⟩ := t σ
    exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨i,r⟩,missed_of_independent j⟩
  have u := (card_le_card c).trans card_biUnion_le
  rw [card_univ] at u
  have f : N * 2^b ≤ #U * N := by
    have w := Nat.mul_le_mul_right (2^b) u
    rw [sum_mul] at w
    refine w.trans ((sum_le_sum (g := fun _ => N) fun S i => ?_).trans_eq ?_)
    · exact count p h (mem_filter.mp i).2
    rw [sum_const,smul_eq_mul]
  have e := lt_of_le_of_lt (card_le_card (show U ⊆ F from filter_subset _ _)) a
  rw [mul_comm N] at f
  exact f.not_gt (Nat.mul_lt_mul_of_pos_right e (show 0 < N from Fintype.card_pos))
#print axioms missed_of_independent
#print axioms count
#print axioms selection
end Bounds667.Choices
