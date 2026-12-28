import ErdosGraph3.SizeBook

/-!
# Global control of the local second factorial moment

We count ordered tuples. The local inequality allows any subset U of a
neighbourhood, even when U is chosen after seeing the tuple counts.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def load (G : SimpleGraph V) (x : V) : ℕ :=
  ∑ y, ∑ a, ∑ b, (if Book G x y a b then 1 else 0 : ℕ)

lemma total_load (no : ¬ H5 ⊑ G) : ∑ x, load G x ≤ 2 * (Fintype.card V) ^ 2 := by
  let f (p q : V × V) : ℕ := if Book G p.1 p.2 q.1 q.2 then 1 else 0
  calc
    _ = ∑ p, ∑ q, f p q := by simp only [Fintype.sum_prod_type, f, load]
    _ = ∑ q, ∑ p, f p q := sum_comm
    _ ≤ ∑ _q : V × V, 2 := by
      apply sum_le_sum
      rintro ⟨a,b⟩ _
      rw [Fintype.sum_prod_type]
      exact book_bound no a b
    _ = _ := by simp [sq, mul_comm]

lemma subcount {A : Finset V} (f : V → ℕ) : ∑ x ∈ A, f x ≤ ∑ x, f x :=
  sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => Nat.zero_le _)

lemma local_load {x : V} {U : Finset V} (hu : ∀ y ∈ U, G.Adj x y) :
    ∑ y ∈ U, deg G U y * (deg G U y - 1) ≤ load G x := by
  unfold load
  refine le_trans ?_ (subcount (A := U) _)
  apply sum_le_sum
  intro y hy
  let T := near G U y
  calc
    _ = ∑ _a ∈ T, (#T - 1) := by simp [T,deg]
    _ ≤ ∑ a, ∑ b, (if Book G x y a b then 1 else 0 : ℕ) := by
      refine le_trans ?_ (subcount (A := T) _)
      apply sum_le_sum
      intro a ha
      refine le_trans ?_ (subcount (A := T.erase a) _)
      have e : #T - 1 = ∑ _b ∈ T.erase a, 1 := by simp [card_erase_of_mem ha]
      rw [e]
      apply sum_le_sum
      intro b hb
      have ab := mem_erase.mp hb
      have aa := mem_near.mp ha
      have bb := mem_near.mp ab.2
      have book : Book G x y a b :=
        ⟨hu _ hy,Ne.symm ab.1,hu _ aa.1,aa.2,hu _ bb.1,bb.2⟩
      rw [if_pos book]

#print axioms total_load
#print axioms local_load
end Bounds567
