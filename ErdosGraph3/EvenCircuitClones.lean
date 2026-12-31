import ErdosGraph3.EvenCircuitStart
import ErdosGraph3.EvenCircuitTrim

/-!
# Splitting one side of a high-girth graph

A copy projects to a polygon with distinct points. If the
polygon is flat, all its lines project to the same vertex.
Thus any multiplicities strictly below the half-length are safe.
This is the one-sided construction of Lazebnik, Ustimenko and
Woldar. See arXiv:1306.5167, Construction 4.28.
-/

noncomputable section
namespace Bounds572
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n s t q : ℕ}

theorem positions [NeZero k] (h : cycleGraph (2*k) ⊑ graph R) :
    ∃ p : Fin k → P, ∃ l : Fin k → L, Polygon R p l ∧ Injective p ∧ Injective l := by
  have u := Nat.pos_of_ne_zero (NeZero.ne k)
  obtain ⟨v,t,g,z⟩ := start (by omega) h
  have b : ∀ i : Fin k, ∃ x, v (even i) = .inl x := by
    refine induction _ ?_ ?_
    · have e : even (0 : Fin k) = 0 := Fin.ext (by simp [even])
      rw [e]
      exact z
    intro i q
    obtain ⟨l,e⟩ := follows g q
    have a := g (even i+1)
    rw [e,← even_add] at a
    cases w : v (even (i+1)) with
    | inl x => exact ⟨x,rfl⟩
    | inr _ => rw [w] at a; exact False.elim a
  have d (i : Fin k) := follows g (b i)
  choose p e using b
  choose l f using d
  refine ⟨p,l,?_,?_,?_⟩
  · intro i
    have a := g (even i)
    have c := g (even i+1)
    rw [e,f] at a
    rw [f,← even_add,e] at c
    exact ⟨a,c⟩
  · intro i j h
    exact even_inj (t ((e i).trans ((congrArg Sum.inl h).trans (e j).symm)))
  intro i j h
  exact even_inj (add_right_cancel (t ((f i).trans ((congrArg Sum.inr h).trans (f j).symm))))

theorem free [NeZero k] (w : 2 ≤ k) (h : Short R k) :
    (cycleGraph (2*k)).Free (graph R) := by
  intro b
  obtain ⟨_,_,d,i,j⟩ := positions b
  exact h d (fun a => i.ne (next_ne w a)) (fun a => j.ne (next_ne w a))

theorem fibres [NeZero k] (h : Flat R k) (f : B → L)
    (u : ∀ e : Fin k → B, Injective e → (∀ i j, f (e i) = f (e j)) → False) :
    (cycleGraph (2*k)).Free (graph (fun x b => R x (f b))) := by
  intro b
  obtain ⟨p,l,d,i,j⟩ := positions b
  exact u l j (h (p := p) (l := f ∘ l) d i)

theorem clones [NeZero k] (h : Flat R k) (w : t < k) :
    (cycleGraph (2*k)).Free (graph (fun x (b : L × Fin t) => R x b.1)) := by
  apply fibres h Prod.fst
  intro e i z
  have a : Injective (fun j => (e j).2) := fun x y b => i (Prod.ext (z x y) b)
  have c := Fintype.card_le_of_injective _ a
  simp only [Fintype.card_fin] at c
  exact w.not_ge c

#print axioms positions
#print axioms free
#print axioms fibres
#print axioms clones
end Bounds572
