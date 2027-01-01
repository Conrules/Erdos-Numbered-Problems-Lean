import ErdosGraph3.RamseyDoubleRecursion

/-!
# Neighbouring entries and the diagonal

The odd recursion adds the two adjacent entries with a loss
of one. The even recursion doubles one of the two entries.
Both give the same estimate next to the diagonal.
-/

noncomputable section
namespace Bounds562.Step.Two
open Finset Bounds86 Bounds564.Cube Shape
open scoped Classical

variable {α β : Type} {k m n r i j s t : ℕ} {z : Bool}
  {c : Finset α → Bool} {d : Finset β → Bool} {S : Finset (α ⊕ β)}

theorem swap (r k m : ℕ) : Ramsey r k m = Ramsey r m k := by
  apply le_antisymm <;> apply le_of_not_gt
  · intro w
    exact (lt_irrefl _) (threshold.mp (threshold.mpr w).symm)
  intro w
  exact (lt_irrefl _) (threshold.mp (threshold.mpr w).symm)

theorem odd (p : 3 ≤ r) (h : r%2 = 1) (x : r < k) (y : r < m) :
    Ramsey r (k-1) m + Ramsey r k (m-1) ≤ Ramsey r k m + 1 := by
  have e : bit (r-1) = false := by unfold bit; simp; omega
  have t := recursion p x y
  rw [e] at t
  exact t

theorem even (p : 3 ≤ r) (h : r%2 = 0) (x : r < k) (y : r < m) :
    2 * Ramsey r (k-1) m ≤ Ramsey r k m + 1 := by
  have e : bit (r-1) = true := by unfold bit; simp; omega
  have t := recursion p x y
  rw [e] at t
  rw [two_mul]
  exact t

theorem double (p : 3 ≤ r) (x : r < k) :
    2 * Ramsey r (k-1) k ≤ R r k + 1 := by
  rw [←diagonal]
  by_cases e : r%2 = 0
  · exact even p e x x
  have h := odd p (by omega) x x
  rwa [swap r k (k-1),←two_mul] at h

lemma mono_extract (D : Finset α) (w : Ramsey r k m ≤ #D) (c : Finset α → Bool) :
    (∃ S ⊆ D, #S = k ∧ MonoOn r c S true) ∨
    (∃ S ⊆ D, #S = m ∧ MonoOn r c S false) := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (Ramsey r k m)) ≤ Fintype.card D by simpa)
  let e := g.trans (Function.Embedding.subtype _)
  have a : ∀ S : Finset (Fin (Ramsey r k m)), S.map e ⊆ D := by
    intro S v j
    obtain ⟨u,_,rfl⟩ := mem_map.mp j
    exact (g u).property
  have b : ∀ (S : Finset (Fin (Ramsey r k m))) (z : Bool),
      MonoOn r (fun E => c (E.map e)) S z → MonoOn r c (S.map e) z := by
    intro S z h E j q
    obtain ⟨U,l,rfl⟩ := subset_map_iff.mp j
    exact h U l (by rwa [card_map] at q)
  by_contra! h
  apply (lt_irrefl _) (threshold.mp (show Off (Fin (Ramsey r k m)) r k m from ?_))
  exact ⟨fun E => c (E.map e),
    fun S i y => h.1 _ (a S) (by rwa [card_map]) (b S _ y),
    fun S i y => h.2 _ (a S) (by rwa [card_map]) (b S _ y)⟩

#print axioms odd
#print axioms even
#print axioms double
#print axioms mono_extract
end Bounds562.Step.Two
