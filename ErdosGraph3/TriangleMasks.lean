import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Tauto

/-!
# Four-colour exclusions for Erdős 1011

A row of a graph is stored as a natural number, with bit j for
neighbour j. A partial assignment has four masks, one for the
vertices already forbidden to each colour. The sets in a cover
may overlap. This avoids any choice of a canonical colouring.
-/

namespace Bounds1011.Check

def Safe (g : ℕ → ℕ) (a : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ x, P x → a.testBit x = false) ∧
  (∀ x y, P x → P y → (g x).testBit y = false)

def Cover (m : ℕ) (P Q R S : ℕ → Prop) : Prop :=
  ∀ x, m.testBit x → P x ∨ Q x ∨ R x ∨ S x

def Four (g : ℕ → ℕ) (m a b c d : ℕ) : Prop :=
  ∃ P Q R S, Safe g a P ∧ Safe g b Q ∧ Safe g c R ∧ Safe g d S ∧ Cover m P Q R S

def First (g : ℕ → ℕ) (m v a b c d : ℕ) : Prop :=
  ∃ P Q R S, Safe g a P ∧ Safe g b Q ∧ Safe g c R ∧ Safe g d S ∧ Cover m P Q R S ∧ P v

variable {g : ℕ → ℕ} {m a b c d v : ℕ}

theorem First.step (h : First g m v a b c d) :
    a.testBit v = false ∧ Four g m (a ||| g v) b c d := by
  obtain ⟨P,Q,R,S,ha,hb,hc,hd,t,hv⟩ := h
  refine ⟨ha.1 _ hv, P,Q,R,S,⟨?_,ha.2⟩,hb,hc,hd,t⟩
  intro x hx
  rw [Nat.testBit_or, ha.1 _ hx, ha.2 _ _ hv hx]
  rfl

theorem Four.split (h : Four g m a b c d) (hv : m.testBit v) :
    First g m v a b c d ∨ First g m v b a c d ∨
    First g m v c a b d ∨ First g m v d a b c := by
  obtain ⟨P,Q,R,S,hp,hq,hr,hs,ht⟩ := h
  rcases ht v hv with h|h|h|h
  · exact Or.inl ⟨P,Q,R,S,hp,hq,hr,hs,ht,h⟩
  · refine Or.inr (Or.inl ⟨Q,P,R,S,hq,hp,hr,hs,?_,h⟩)
    intro x hx
    specialize ht x hx
    tauto
  · refine Or.inr (Or.inr (Or.inl ⟨R,P,Q,S,hr,hp,hq,hs,?_,h⟩))
    intro x hx
    specialize ht x hx
    tauto
  · refine Or.inr (Or.inr (Or.inr ⟨S,P,Q,R,hs,hp,hq,hr,?_,h⟩))
    intro x hx
    specialize ht x hx
    tauto

theorem Four.empty (h : Four g m a b c d) : m &&& a &&& b &&& c &&& d = 0 := by
  obtain ⟨P,Q,R,S,hp,hq,hr,hs,ht⟩ := h
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : m.testBit i
  · rcases ht i hi with h|h|h|h
    · simp [Nat.testBit_and,hp.1 _ h]
    · simp [Nat.testBit_and,hq.1 _ h]
    · simp [Nat.testBit_and,hr.1 _ h]
    · simp [Nat.testBit_and,hs.1 _ h]
  · simp [Nat.testBit_and,hi]

end Bounds1011.Check
