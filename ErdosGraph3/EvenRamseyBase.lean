import ErdosGraph3.EvenCircuitWheel

/-!
# Multicolour Ramsey numbers for even cycles

We seek bounds on the numerical Ramsey function from Erdős
problem 555. Use symmetric colour maps on ordered pairs and
cyclic vertex sequences. Values on loops are immaterial.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

structure Good (d : ℕ) [NeZero d] (f : V → V → C) : Prop where
  symm : ∀ x y, f x y = f y x
  avoid : ∀ ⦃p : Fin (2*d) → V⦄, Injective p → ∀ c, (∀ i, f (p i) (p (i+1)) = c) → False

def Admits (d : ℕ) [NeZero d] (n k : ℕ) := ∃ f : Fin n → Fin n → Fin k, Good d f

def Forces (d : ℕ) [NeZero d] (n k : ℕ) :=
  ∀ f : Fin n → Fin n → Fin k, (∀ x y, f x y = f y x) →
    ∃ p : Fin (2*d) → Fin n, Injective p ∧ ∃ c, ∀ i, f (p i) (p (i+1)) = c

variable [NeZero d] {f : V → V → C}

theorem not_forces : ¬ Forces d n k ↔ Admits d n k := by
  unfold Forces Admits
  constructor
  · intro h
    push Not at h
    obtain ⟨g,a,b⟩ := h
    refine ⟨g,a,?_⟩
    intro p u c y
    obtain ⟨i,v⟩ := b p u c
    exact v (y i)
  rintro ⟨g,h⟩ b
  obtain ⟨p,i,c,w⟩ := b g h.symm
  exact h.avoid i c w

lemma Good.pull (h : Good d f) {i : W → V} (e : Injective i) :
    Good d (fun x y => f (i x) (i y)) :=
  ⟨fun _ _ => h.symm _ _,fun _ u => h.avoid (e.comp u)⟩

lemma Good.push (h : Good d f) {j : C → D} (e : Injective j) :
    Good d (fun x y => j (f x y)) := by
  refine ⟨fun x y => congrArg j (h.symm x y),?_⟩
  intro p i c w
  apply h.avoid i (f (p 0) (p (0+1)))
  exact fun a => e ((w a).trans (w 0).symm)

theorem Good.bound [Fintype V] [Fintype C] (h : Good d f) (w : n ≤ Fintype.card V)
    (u : Fintype.card C ≤ k) : Admits d n k := by
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card V by simpa)
  obtain ⟨j⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card C ≤ Fintype.card (Fin k) by simpa)
  exact ⟨_,(h.pull i.injective).push j.injective⟩

theorem Admits.mono (h : Admits d n k) (w : m ≤ n) (u : k ≤ r) : Admits d m r := by
  obtain ⟨f,h⟩ := h
  exact h.bound (by simpa) (by simpa)

#print axioms not_forces
#print axioms Good.pull
#print axioms Good.push
#print axioms Good.bound
#print axioms Admits.mono
end Bounds555
