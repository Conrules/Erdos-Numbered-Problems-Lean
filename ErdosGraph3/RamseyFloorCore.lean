import ErdosGraph3.RamseyShapeTwo

/-!
# A split tree with its initial singletons removed

We address the uniform size threshold in Section 9, Question 4
of Lysenstøen, arXiv:2612.00040. The core starts at the first
split with at least two leaves on each side. Removing initial
singletons does not change the gap from a caterpillar.
-/

noncomputable section
namespace Bounds562.Step.Low
open Finset Bounds86 Bounds564.Cube Shape
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

def Broad (t : Shape) : Prop :=
  ∃ p q, 2 ≤ mass p ∧ 2 ≤ mass q ∧ t = join p q

def core : Shape → Shape
  | tip => tip
  | join p q => if p = tip then core q else if q = tip then core p else join p q

inductive Extend : Shape → ℕ → Shape → Prop where
  | zero (t : Shape) : Extend t 0 t
  | left {t u : Shape} {d : ℕ} : Extend t d u → Extend t (d+1) (join tip u)
  | right {t u : Shape} {d : ℕ} : Extend t d u → Extend t (d+1) (join u tip)

lemma Broad.size (v : Broad t) : 4 ≤ mass t := by
  obtain ⟨p,q,l,h,rfl⟩ := v
  rw [mass]
  omega

lemma Broad.fixed (v : Broad t) : core t = t := by
  obtain ⟨p,q,l,h,rfl⟩ := v
  rw [core,if_neg (show p ≠ tip from fun e => by rw [e,mass] at l; omega),
    if_neg (show q ≠ tip from fun e => by rw [e,mass] at h; omega)]

lemma Broad.positive (v : Broad t) : 0 < gap t := by
  obtain ⟨p,q,l,h,rfl⟩ := v
  rw [gap_join]
  omega

lemma Extend.size (f : Extend t d u) : mass u = mass t + d := by
  induction f <;> first | omega | (simp only [mass]; omega)

lemma Extend.defect (f : Extend t d u) : gap u = gap t := by
  induction f with
  | zero => rfl
  | @left q _ _ ih =>
    have := bounds q
    rwa [gap_join,show gap tip = 0 from rfl,mass,zero_add,
      min_eq_right (by unfold gap; omega),Nat.add_sub_cancel]
  | @right q _ _ ih =>
    have := bounds q
    rwa [gap_join,show gap tip = 0 from rfl,mass,zero_add,
      min_eq_left (by unfold gap; omega),Nat.add_sub_cancel]

lemma Extend.base (f : Extend t d u) (v : Broad t) : core u = t := by
  induction f with
  | zero => exact v.fixed
  | left _ ih => rwa [core,if_pos rfl]
  | @right q _ g ih =>
    have z : q ≠ tip := by
      rw [Ne,←single,g.size]
      have := v.size
      omega
    rwa [core,if_neg z,if_pos rfl]

theorem decompose (p : 0 < gap t) : ∃ u d, Broad u ∧ Extend u d t := by
  induction t with
  | tip => exact (Nat.lt_irrefl 0 p).elim
  | join x y l h =>
    by_cases q : x = tip
    · subst x
      rw [(Extend.left (.zero y)).defect] at p
      obtain ⟨u,d,g,v⟩ := h p
      exact ⟨_,_,g,.left v⟩
    by_cases r : y = tip
    · subst y
      rw [(Extend.right (.zero x)).defect] at p
      obtain ⟨u,d,g,v⟩ := l p
      exact ⟨_,_,g,.right v⟩
    rw [←single] at q r
    have := Step.positive x
    have := Step.positive y
    exact ⟨_,0,⟨x,y,by omega,by omega,rfl⟩,.zero _⟩

#print axioms Extend.defect
#print axioms decompose
end Bounds562.Step.Low
