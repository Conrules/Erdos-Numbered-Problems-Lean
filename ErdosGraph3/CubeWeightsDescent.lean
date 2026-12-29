import ErdosGraph3.CubeWeightsPrimitive

/-!
# Reducing to unit weights

If a weight is even we split it four ways. Otherwise two
distinct odd weights allow the pair substitution. The length
strictly increases while the sum of squares stays fixed.
This proves the sufficiency direction of Wang's integer
lifting theorem in the form needed here.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Weights

variable {w v z : List ℕ} {a b c d r n k t : ℕ} {P : ℤ → Prop}

def Longer (w : List ℕ) := ∃ z, Refines w z ∧ Primitive z ∧ w.length < z.length

theorem longer_even (p : Positive w) (g : Primitive w) (e : a ∈ w) (h : a%2 = 0) :
    Longer w := by
  let b := a/2
  have u := p _ e
  have v : 0 < b := by unfold b; omega
  have t : a = b+b := by unfold b; omega
  have l := List.perm_cons_erase e
  refine ⟨_,(permute l).trans ((four t v).append (w.erase a)),(g.perm l).four t,?_⟩
  rw [l.length_eq]
  simp

theorem longer_pair (g : Primitive w) (u : a ∈ w) (v : b ∈ w)
    (e : a%2 = b%2) (l : b < a) : Longer w := by
  obtain ⟨z,s,q,h⟩ := bring_two u v l.ne'
  let d := (a-b)/2
  have t : a = b+d+d := by unfold d; omega
  have p : 0 < d := by unfold d; omega
  refine ⟨_,s.trans ((pair t p).append z),(g.perm h).pair t,?_⟩
  rw [← q]
  simp

theorem all_one (e : ∀ a ∈ w, a = 1) : w = List.replicate (energy w) 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have t : a = 1 := e _ (by simp)
    subst a
    rw [energy_cons,show 1^2 + energy w = energy w+1 by omega,List.replicate_succ]
    exact congrArg (List.cons 1) (ih (fun b h => e b (by simp [h])))

theorem next (p : Positive w) (g : Primitive w) :
    w = List.replicate (energy w) 1 ∨ Longer w := by
  by_cases t : ∃ a ∈ w, a%2 = 0
  · obtain ⟨a,h,e⟩ := t
    exact Or.inr (longer_even p g h e)
  push Not at t
  by_cases m : ∃ a ∈ w, ∃ b ∈ w, b < a
  · obtain ⟨a,u,b,v,l⟩ := m
    exact Or.inr (longer_pair g u v (by have := t a u; have := t b v; omega) l)
  refine Or.inl (all_one (fun a h => g a (Nat.odd_iff.mpr (by have := t a h; omega)) ?_))
  intro b f
  have e : a = b := le_antisymm (not_lt.mp fun l => m ⟨a,h,b,f,l⟩)
    (not_lt.mp fun l => m ⟨b,f,a,h,l⟩)
  rw [e]

theorem units (p : Positive w) (g : Primitive w) :
    Refines w (List.replicate (energy w) 1) := by
  generalize h : energy w - w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rcases next p g with t|⟨z,s,k,l⟩
    · exact t ▸ Refines.refl w
    have f := s.positive p
    have u := length_le f
    have j := s.norm
    rw [← j]
    exact s.trans (ih _ (show energy z - z.length < n by omega) f k rfl)

end Weights

#print axioms Weights.longer_even
#print axioms Weights.longer_pair
#print axioms Weights.next
#print axioms Weights.units
end Bounds86
