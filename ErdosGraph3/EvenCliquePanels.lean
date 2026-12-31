import ErdosGraph3.EvenCliqueEdges
import ErdosGraph3.EvenCircuitDual

/-!
# Counting all fibres after adding the internal edges

For each colour count the cross edges of that colour and all
internal edges. The internal term is the same for every colour.
-/

noncomputable section
namespace Bounds572.Clique
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n t q : ℕ}

def Panels (k : ℕ) (P L A : Type) :=
  ∃ f : P → L → A, ∀ c, FlatRange (fun x l => f x l = c) k

theorem Panels.total [Fintype P] [Fintype L] [Fintype A] [NeZero k]
    (h : Panels k P L A) (w : t < k)
    (b : Fintype.card P + Fintype.card L * t ≤ n) :
    Fintype.card P * (Fintype.card L * t) +
      Fintype.card A * (Fintype.card L * t.choose 2) ≤ Fintype.card A * ex n k := by
  obtain ⟨f,h⟩ := h
  let g := fun e : P × (L × Fin t) => f e.1 e.2.1
  have s := card_eq_sum_card_fiberwise
    (show Set.MapsTo g (univ : Finset (P × (L × Fin t))) (univ : Finset A)
      from fun _ _ => mem_univ _)
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin] at s
  have j : ∑ _c : A, Fintype.card L * t.choose 2 =
      Fintype.card A * (Fintype.card L * t.choose 2) := by simp
  rw [s,← j,← sum_add_distrib]
  calc
    _ ≤ ∑ _c : A, ex n k := sum_le_sum fun c _ =>
      count (h c) w b (fun _ m => (mem_filter.mp m).2)
    _ = _ := by simp

theorem Panels.lower [Fintype P] [Fintype L] [Fintype A] [Nonempty A] [NeZero k]
    (h : Panels k P L A) (w : t < k) (z : Fintype.card P = q * Fintype.card A)
    (b : Fintype.card P + Fintype.card L * t ≤ n) :
    Fintype.card L * (q*t + t.choose 2) ≤ ex n k := by
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := A))
  have c := h.total w b
  rw [z] at c
  convert c using 1
  ring

#print axioms Panels.total
#print axioms Panels.lower
end Bounds572.Clique
