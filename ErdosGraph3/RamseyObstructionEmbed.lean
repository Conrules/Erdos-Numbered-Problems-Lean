import ErdosGraph3.RamseyObstructionOne

/-!
# Embedding a split tree in a subcube of the right dimension

The dimension needed is the span minus one. At a split, use
the greatest available coordinate, then allow both subtrees
to reuse all lower coordinates. All other bits stay fixed.
-/

noncomputable section
namespace Bounds562.Step.Barrier
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

variable {d e h L : ℕ} {F : Shape → Option Bool}
  {c : Finset (Fin n) → Bool}

variable {D E : Finset (Fin n)} {S T : Finset (Word n)}

theorem embed (t : Shape) (D : Finset (Fin n)) (a : span t ≤ #D+1) (w : Word n) :
    ∃ S, Form S t ∧ ∀ x ∈ S, ∀ i ∉ D, x i = w i := by
  induction t generalizing D w with
  | tip => exact ⟨{w},by simp [Form],by simp⟩
  | join p q l r =>
    have := (bounds p).1
    rw [span] at a
    have v := card_pos.mp (show 0 < #D by omega)
    let j := D.max' v
    have m : j ∈ D := max'_mem D v
    have f := card_erase_of_mem m
    obtain ⟨A,h,b⟩ := l (D.erase j) (by omega) (Function.update w j false)
    obtain ⟨B,g,c⟩ := r (D.erase j) (by omega) (Function.update w j true)
    have u : ∀ x ∈ A ∪ B, ∀ i ∉ D, x i = w i := by
      intro x h i e
      have y : i ∉ D.erase j := fun t => e (mem_erase.mp t).2
      have q : i ≠ j := by rintro rfl; contradiction
      rcases mem_union.mp h with z|z
      · rw [b _ z _ y,Function.update_of_ne q]
      rw [c _ z _ y,Function.update_of_ne q]
    refine ⟨_,Form.joined (i := j) ⟨h.nonempty,g.nonempty,?_,?_,?_⟩ h g,u⟩
    · intro x e
      rw [b _ e _ (notMem_erase _ _),Function.update_self]
    · intro x e
      rw [c _ e _ (notMem_erase _ _),Function.update_self]
    intro x s y t i e
    have z : i ∉ D := fun d => e.not_ge (le_max' D i d)
    exact (u x s _ z).trans (u y t _ z).symm

theorem realize (t : Shape) (a : span t ≤ #D+1) :
    ∃ S, Form S t ∧ levels S ⊆ D := by
  obtain ⟨S,g,w⟩ := embed t D a (fun _ => false)
  refine ⟨S,g,?_⟩
  intro i l
  obtain ⟨x,b,y,h,_,e⟩ := mem.mp l
  by_contra v
  exact e ((w x b i v).trans (w y h i v).symm)

#print axioms embed
#print axioms realize
end Bounds562.Step.Barrier
