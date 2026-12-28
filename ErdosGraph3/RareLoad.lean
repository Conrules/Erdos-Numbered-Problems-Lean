import ErdosGraph3.RarePeel

/-!
# A localized book count

The two tips of an ordered book have at most the two base vertices as
common neighbours. Charge a book with all vertices in S to its ordered
tip pair inside S. The factor two counts the orientations of the base.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β : ℝ}
variable [Fintype V]

def weight (G : SimpleGraph V) (S : Finset V) (x : V) :=
  ∑ y ∈ S, ∑ a ∈ S, ∑ b ∈ S, (if Book G x y a b then 1 else 0 : ℕ)

lemma tip_count (no : ¬H5 ⊑ G) (S : Finset V) (a b : V) :
    ∑ x ∈ S, ∑ y ∈ S, (if Book G x y a b then 1 else 0 : ℕ) ≤
      if deg G (near G univ a) b ≤ 2 then 2 else 0 := by
  split
  · exact (sum_le_sum (fun _ _ => subcount _)).trans ((subcount _).trans (book_bound no a b))
  next bad =>
    have none (x y : V) : ¬Book G x y a b := by
      intro h
      have sub : near G (near G univ a) b ⊆ {x,y} := by
        intro v hv
        obtain ⟨u,e⟩ := mem_near.mp hv
        simpa only [mem_insert,mem_singleton] using
          h.rigid no (mem_near.mp u).2.symm e.symm
      have l := (card_le_card sub).trans (card_insert_le _ _)
      rw [card_singleton] at l
      exact bad l
    simp [none]

lemma by_tips (no : ¬H5 ⊑ G) (S : Finset V) :
    ∑ x ∈ S, weight G S x ≤ 2 * pairs G S := by
  let f (u v : V × V) := if Book G u.1 u.2 v.1 v.2 then 1 else 0
  calc
    _ = ∑ u ∈ S ×ˢ S, ∑ v ∈ S ×ˢ S, f u v := by simp only [sum_product,weight,f]
    _ = ∑ v ∈ S ×ˢ S, ∑ u ∈ S ×ˢ S, f u v := sum_comm
    _ ≤ ∑ v ∈ S ×ˢ S, (if deg G (near G univ v.1) v.2 ≤ 2 then 2 else 0 : ℕ) := by
      apply sum_le_sum
      rintro ⟨a,b⟩ _
      rw [sum_product]
      exact tip_count no S a b
    _ = 2 * pairs G S := by
      rw [pairs,Finset.mul_sum,sum_product]
      apply sum_congr rfl
      intro a _
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
      rfl

lemma weight_total (no : ¬H5 ⊑ G) (S : Finset V) :
    ∑ x ∈ S, weight G S x ≤ 2 * #S^2 := by
  have e : pairs G S ≤ #S^2 := by
    calc
      _ ≤ ∑ _x ∈ S, #S := sum_le_sum (fun _ _ => card_le_card (filter_subset _ _))
      _ = #S^2 := by simp [sq]
  exact (by_tips no S).trans (Nat.mul_le_mul_left _ e)

#print axioms tip_count
#print axioms by_tips
#print axioms weight_total
end Bounds567.Packing.Rare
