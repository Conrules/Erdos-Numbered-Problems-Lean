import ErdosGraph3.OctetLocal
import ErdosGraph3.OctetCount

/-!
# Copies supported on eight poles

For a fixed set of eight distinct poles sum over its 28
unordered pairs. At each pair count unordered sets of four
middle vertices, which may include other designated poles.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {c : V → V → I} {x : I → V} {d : ℕ}

def at_eight (c : V → V → I) (x : I → V) :=
  ∑ p ∈ pairs, #(copiesAt c (x p.1) (x p.2))

theorem pole_count (hc : Balanced c d) (hx : Function.Injective x) :
    (d - (16*overlap c x+280))^4 ≤ 16^4 * 420^3 * at_eight c x := by
  choose B h ht using fun p : I × I => hit_at c (x p.1) (x p.2)
  have lo : d ≤ 16 * (overlap c x + bans B) + 280 := by
    by_contra! small
    obtain ⟨i,j,_,hr⟩ := poles hc hx small
    exact h (i,j) hr
  apply fourth_bound (H := bans B) (by omega)
  exact hitting_sum (N := fun p => #(copiesAt c (x p.1) (x p.2))) fun p _ => ht p

def off (V : Type*) [Fintype V] : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2

theorem off_eq (f : V → V → ℝ) :
    offsum f = ∑ p ∈ off V, f p.1 p.2 := by
  rw [off,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  have he : univ.erase x = univ.filter (fun y => x ≠ y) := by
    ext y; simp [ne_comm]
  rw [he,sum_filter]

variable [Nonempty V]

theorem off_card (hc : Balanced c d) : #(off V) = Fintype.card V * 8 * d := by
  have h := hc.off_const 1
  rw [off_eq,sum_const,nsmul_eq_mul,mul_one,mul_one,Fintype.card_fin] at h
  exact_mod_cast h

theorem cover_all (hc : Balanced c d) :
    ∃ B : V → V → Finset V, (∀ x y, ¬Avoiding c x y (B x y)) ∧
      (offsum fun x y => (#(B x y) : ℝ))^4 ≤
        ((Fintype.card V:ℝ)*8*d)^3 * 15^3 * totalCopies c := by
  choose B no hit using hit_at c
  refine ⟨B,no,?_⟩
  have h : (∑ p ∈ off V, #(B p.1 p.2))^4 ≤
      (Fintype.card V*8*d)^3 * 15^3 * totalCopies c := by
    have first := fourth (fun p : V × V => #(B p.1 p.2)) (off V)
    rw [off_card hc] at first
    apply first.trans
    rw [mul_assoc _ (15^3) (totalCopies c)]
    apply Nat.mul_le_mul_left
    have upper := sum_le_sum (s := off V) (fun p _ => hit p.1 p.2)
    rw [← mul_sum] at upper
    exact upper.trans (Nat.mul_le_mul_left _
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)))
  rw [off_eq]
  exact_mod_cast h

#print axioms pole_count
#print axioms off_card
#print axioms cover_all
end Bounds811.Octet
