import ErdosGraph3.TriangleChoicesSelection

/-!
# Removing triangles under a book bound

The existence statement needs no restrictions on nonadjacent
pairs. Edges in up to d triangles apiece are allowed. Use the
weights from Erdős 159 on the original graph.
-/

noncomputable section
namespace Bounds667.Choices
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds159.Weight (Book)

open Bounds159.Weight (order f)
variable [Fintype V]

def bound (d b : ℕ) := 2*factor d*b

lemma bound_pos (p : 1 ≤ d) (a : 1 ≤ b) : 1 ≤ bound d b := by
  unfold bound factor
  exact Nat.succ_le_of_lt (by positivity)

theorem avoid (h : Book G univ (d+1)) (p : 1 ≤ d) (a : 1 ≤ b)
    (l : Fintype.card V < 2^b) (g : Limited Gᶜ univ k)
    (t : (k:ℝ) < m * f (d+1) (bound d b)) :
    ∃ J : SimpleGraph V, J ≤ G ∧ Square.NoTri J ∧ Jᶜ.CliqueFree m := by
  have v : 0 < m := by
    by_contra! w
    rw [Nat.eq_zero_of_le_zero w,Nat.cast_zero,zero_mul] at t
    exact (Nat.cast_nonneg k).not_gt t
  have z : #(univ.powersetCard m : Finset (Finset V)) < 2^(b*m) := by
    rw [card_powersetCard,card_univ,pow_mul]
    exact (Nat.choose_le_pow _ _).trans_lt (Nat.pow_lt_pow_left l v.ne')
  obtain ⟨σ,r⟩ := selection p h _ z
  refine ⟨prune G σ,fun _ _ e => e.1,triangle_free G σ,?_⟩
  intro S e
  have u := r S (mem_powersetCard.mpr ⟨subset_univ _,e.card_eq⟩) e.isClique
  have w : (∑ x ∈ S, Bounds544.Shearer.deg G S x) ≤ #S * bound d b := by
    rw [handshake,e.card_eq,bound]
    exact (Nat.mul_le_mul_left 2 u.le).trans_eq (by ring)
  have j := order (h.restrict (subset_univ S)) (g.restrict (subset_univ S)) (bound_pos p a) w
  rw [e.card_eq] at j
  exact t.not_ge j
#print axioms bound_pos
#print axioms avoid
end Bounds667.Choices
