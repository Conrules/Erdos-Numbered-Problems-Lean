import ErdosGraph3.TriangleMasks

/-!
# Four ordinary colours in a reduced seven-colour check

This verifier is for the 77-vertex example of Exoo and Goedgebeur
https://arxiv.org/abs/1805.06713

A colour stores a union of rows. Bits 0 to 39 forbid the colour
at old vertices. The remaining bits record how this colour
propagates through the five exceptional vertices and twenty
shadows. Each use of a set bit will have an explicit witness.
-/

namespace Bounds1013.Check
open Bounds1011.Check

def trace (g : ℕ → ℕ) (a : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ i, a.testBit i → ∃ v, P v ∧ (g v).testBit i

def Guard (g : ℕ → ℕ) (a : ℕ) (P : ℕ → Prop) : Prop :=
  Safe g a P ∧ trace g a P

def foldFive (u : ℕ) : ℕ :=
  u ||| (u >>> 20) ||| (u >>> 40) ||| (u >>> 60) ||| (u >>> 80)

def across (w a : ℕ) : ℕ := foldFive ((w >>> 40) &&& (a >>> 140))

def stop (a b c d : ℕ) : ℕ :=
  let w := a &&& b &&& c &&& d
  across w a &&& across w b &&& across w c &&& across w d &&& 1048575

def Consistent (g : ℕ → ℕ) (P Q R S : ℕ → Prop) : Prop :=
  ∀ a b c d, trace g a P → trace g b Q → trace g c R → trace g d S →
    stop a b c d = 0

def Four (g : ℕ → ℕ) (m a b c d : ℕ) : Prop :=
  ∃ P Q R S, Guard g a P ∧ Guard g b Q ∧ Guard g c R ∧ Guard g d S ∧
    Cover m P Q R S ∧ Consistent g P Q R S

def First (g : ℕ → ℕ) (m v a b c d : ℕ) : Prop :=
  ∃ P Q R S, Guard g a P ∧ Guard g b Q ∧ Guard g c R ∧ Guard g d S ∧
    Cover m P Q R S ∧ Consistent g P Q R S ∧ P v

variable {g : ℕ → ℕ} {m a b c d v : ℕ}

theorem First.step (h : First g m v a b c d) :
    a.testBit v = false ∧ Four g m (a ||| g v) b c d := by
  obtain ⟨P,Q,R,S,ha,hb,hc,hd,t,ok,hv⟩ := h
  refine ⟨ha.1.1 _ hv, P,Q,R,S,⟨⟨?_,ha.1.2⟩,?_⟩,hb,hc,hd,t,ok⟩
  · intro x hx
    rw [Nat.testBit_or, ha.1.1 _ hx, ha.1.2 _ _ hv hx]
    rfl
  · intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with h|h
    · exact ha.2 i h
    · exact ⟨v,hv,h⟩

theorem Four.split (h : Four g m a b c d) (hv : m.testBit v) :
    First g m v a b c d ∨ First g m v b a c d ∨
    First g m v c a b d ∨ First g m v d a b c := by
  obtain ⟨P,Q,R,S,hp,hq,hr,hs,ht,ok⟩ := h
  rcases ht v hv with h|h|h|h
  · exact Or.inl ⟨P,Q,R,S,hp,hq,hr,hs,ht,ok,h⟩
  · refine Or.inr (Or.inl ⟨Q,P,R,S,hq,hp,hr,hs,?_,?_,h⟩)
    · intro x hx
      specialize ht x hx
      tauto
    · intro b a c d hb ha hc hd
      simpa only [stop,Nat.and_assoc,Nat.and_comm,Nat.and_left_comm] using ok a b c d ha hb hc hd
  · refine Or.inr (Or.inr (Or.inl ⟨R,P,Q,S,hr,hp,hq,hs,?_,?_,h⟩))
    · intro x hx
      specialize ht x hx
      tauto
    · intro c a b d hc ha hb hd
      simpa only [stop,Nat.and_assoc,Nat.and_comm,Nat.and_left_comm] using ok a b c d ha hb hc hd
  · refine Or.inr (Or.inr (Or.inr ⟨S,P,Q,R,hs,hp,hq,hr,?_,?_,h⟩))
    · intro x hx
      specialize ht x hx
      tauto
    · intro d a b c hd ha hb hc
      simpa only [stop,Nat.and_assoc,Nat.and_comm,Nat.and_left_comm] using ok a b c d ha hb hc hd

theorem Four.empty (h : Four g m a b c d) :
    m &&& a &&& b &&& c &&& d = 0 ∧ stop a b c d = 0 := by
  obtain ⟨P,Q,R,S,hp,hq,hr,hs,ht,ok⟩ := h
  exact ⟨Bounds1011.Check.Four.empty (g := g) ⟨P,Q,R,S,hp.1,hq.1,hr.1,hs.1,ht⟩,
    ok a b c d hp.2 hq.2 hr.2 hs.2⟩

#print axioms Four.empty
end Bounds1013.Check
