import ErdosGraph3.LatinColumns

/-!
# Faulty entries and the product bound for a single pole pair

A defective entry includes an attempt to use the pole itself as
a middle vertex. With t choices per column, excluding one vertex
from one column costs at most t^3 potential completions.
-/

noncomputable section
namespace Bounds811.Latin
open Finset
open scoped Classical

private theorem lost (t : ℕ) (A E : J → ℕ) (le : ∀ k, A k ≤ t)
    (miss : ∀ k, t ≤ A k + E k) (s : Finset J) :
    t*t^#s ≤ t*(∏ k ∈ s, A k) + t^#s * ∑ k ∈ s, E k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have small : (∏ k ∈ s, A k) ≤ t^#s := by
      simpa using prod_le_prod (s := s) (f := A) (g := fun _ => t)
        (fun k _ => Nat.zero_le _) (fun k _ => le k)
    have b : t*(∏ k ∈ s, A k) ≤
        A i*(∏ k ∈ s, A k) + E i*t^#s := by
      have q := Nat.mul_le_mul_right (∏ k ∈ s, A k) (miss i)
      rw [add_mul] at q
      exact q.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _)
    rw [card_insert_of_notMem hi,pow_succ,prod_insert hi,sum_insert hi]
    linarith only [Nat.mul_le_mul_left t ih,Nat.mul_le_mul_left t b]

theorem loss (t : ℕ) (A E : J → ℕ) (le : ∀ k, A k ≤ t)
    (miss : ∀ k, t ≤ A k + E k) :
    t^4 ≤ (∏ k, A k) + t^3 * ∑ k, E k := by
  by_cases a : t = 0
  · simp [a]
  have h := lost t A E le miss univ
  rw [card_univ,Fintype.card_fin] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero a)
  rw [mul_add,← mul_assoc t (t^3),← pow_succ' t 3]
  exact h

variable {V : Type*} {c : V → V → I} {x y : V} {i j : I} {f : J → I}
  {L : I → I → I} {W : I → Finset V} {t : ℕ}

def wrong (c : V → V → I) (x : V) (a : I) (S : Finset V) :=
  S.filter fun z => ¬ (x ≠ z ∧ c x z = a)

def errors (c : V → V → I) (L : I → I → I) (W : I → Finset V)
    (i : I) (x : V) (k : I) : ℕ :=
  #(wrong c x (L i k) (W k))

def keep (c : V → V → I) (x y : V) (a b : I) (S : Finset V) :=
  S.filter fun z => x ≠ z ∧ y ≠ z ∧ c x z = a ∧ c y z = b

theorem missed (S : Finset V) (a b : I) :
    #S ≤ #(keep c x y a b S) + (#(wrong c x a S) + #(wrong c y b S)) := by
  have sub : S ⊆ keep c x y a b S ∪ (wrong c x a S ∪ wrong c y b S) := by
    intro z hz
    simp only [keep,wrong,mem_union,mem_filter]
    tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))

variable [Fintype V]

theorem rectangle_bound (rect : Rectangle L i j f) (sz : ∀ z, #(W z) = t)
    (c : V → V → I) (x y : V) :
    t^4 ≤ #(slice c x y (L i) f) +
      t^3 * ∑ k, (errors c L W i x (f k) + errors c L W j y (f k)) := by
  let A := fun k => keep c x y (L i (f k)) (L j (f k)) (W (f k))
  have b := lift_count (c := c) (x := x) (y := y) rect A
    (fun _ _ h => (mem_filter.mp h).2)
  apply le_trans _ (Nat.add_le_add_right b _)
  apply loss
  · exact fun k => (card_le_card (filter_subset _ _)).trans (sz (f k)).le
  · intro k
    apply (sz (f k)).symm.le.trans
    exact missed _ _ _

#print axioms rectangle_bound
end Bounds811.Latin
