import ErdosGraph3.PiecesDelete

/-!
# A subquadratic bound depending only on the left graph

In any order g≥3 one can use i=g−3 in the cover estimate.
If P has a smaller cover use i=|C|−2 in erdos_568_power.
All graphs with a two-vertex cover satisfy a linear bound,
even without the clique hypothesis.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

variable [Fintype U] [Fintype V] [Fintype W]

theorem erdos_568_all (P : SimpleGraph U) (H : SimpleGraph W) [DecidableRel H.Adj]
    (g : Fintype.card U = i+3) (q : Quadratic P c)
    (p : 0 < m) (count : #H.edgeFinset ≤ m) (active : ∀ x, ∃ y, H.Adj x y)
    (bound : ((12+6*c)*m)^(2*3^i-2^i) ≤ (Fintype.card V)^(3^i))
    (R : SimpleGraph V) : P ⊑ R ∨ H ⊑ Rᶜ := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card U)
  let C := (univ : Finset U).erase x
  have cv : Covers P C := by
    intro y z e
    by_cases h : y = x
    · subst y
      exact Or.inr (mem_erase.mpr ⟨e.ne.symm,mem_univ _⟩)
    exact Or.inl (mem_erase.mpr ⟨h,mem_univ _⟩)
  have l : #C = i+2 := by
    unfold C
    rw [card_erase_of_mem (mem_univ _),card_univ,g]
    omega
  have t : #(univ \ C) ≤ 1 := by
    have u := card_sdiff_add_card_eq_card (subset_univ C)
    rw [card_univ,g] at u
    omega
  have v : 36*c*m^2 ≤ ((12+6*c)*m)^2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le c])
  exact erdos_568_power P H cv l one_pos t q p count active
    (by nlinarith) (by nlinarith) v bound R

theorem erdos_568_two_cover (P : SimpleGraph U) (H : SimpleGraph W) [DecidableRel H.Adj]
    (cv : Covers P C) (cc : #C = 2) (ap : 0 < a) (out : #(univ \ C) ≤ a)
    (p : 0 < m) (count : #H.edgeFinset ≤ m) (active : ∀ x, ∃ y, H.Adj x y)
    (bound : 6*a*m ≤ Fintype.card V) (R : SimpleGraph V) : P ⊑ R ∨ H ⊑ Rᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  have t : 6*m ≤ Fintype.card V := by
    have u := Nat.le_mul_of_pos_right (6:ℕ) ap
    exact (Nat.mul_le_mul_right m u).trans bound
  have q : 0 < Fintype.card V := by omega
  let _ := Fintype.card_pos_iff.mp q
  have l := limited_of_cover (j := 1) cv cc out no univ
  apply Fits.copy (B := univ)
  apply l.second ap count (by rwa [card_univ]) (by rwa [card_univ])
  rw [card_univ,card_univ]
  have s := size_no_isolates H active
  omega

#print axioms erdos_568_all
#print axioms erdos_568_two_cover
end Bounds568
