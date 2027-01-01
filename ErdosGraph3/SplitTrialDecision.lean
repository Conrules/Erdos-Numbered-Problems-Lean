import ErdosGraph3.SplitTrialAlternatives

/-!
# From a single proposal to all the child conclusions

The proposition g represents the availability of another
legal action. If each individual obstruction implies g, then
its negation verifies the active and child tests simultaneously
for every allowed law and weight on the fixed screen.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

variable {X : Type} [Fintype X] {μ ζ ξ : Law X}
  {E J : SimpleGraph X} {g : Prop}

variable {A : Request X}

variable {S : X → Prop} {m : ℕ}

def Child (A : Request X) (g : Prop) (μ : Law X) (S : X → Prop) (E J : SimpleGraph X) :=
  Extension A μ S E J ∨
    ∃ t : Receiver A μ J, (∀ x, S x → t.screen x) ∧ (Insertion t → g)

def Prepared (A : Request X) (g : Prop) (μ : Law X) (S : X → Prop) :=
  ∀ E ∈ A.classes, ∃ (J : SimpleGraph X) (G : Fin A.n → SimpleGraph X),
    Cover E J G ∧ (Promotion A μ S J → g) ∧ ∀ i, Child A g μ S E (G i)

theorem Child.check (t : Child A g μ S E J) (h : ¬g) (l : 0 ≤ A.M)
    (v : Dom 1 ζ μ) (w : passes ζ S) :
    Rare A.family A.colour ζ A.r A.d A.k J ∨
      Extend A.family A.colour A.input ζ A.U A.r A.b A.h A.k E J := by
  rcases t with k|⟨z,s,p⟩
  · exact .inr (k.lift v w)
  left
  by_contra y
  exact h (p (z.insert l v (fun x j => s x (w x j)) y))

theorem Prepared.check (t : Prepared A g μ S) (h : ¬g) (l : 0 ≤ A.M)
    (u : Dom (A.U-1) μ A.input) (v : Dom 1 ζ μ) (w : passes ζ S) :
    Result A := by
  refine ⟨ζ,v.comp u (by linarith),?_⟩
  intro E e
  obtain ⟨J,G,k,p,q⟩ := t E e
  refine ⟨J,G,k,?_,fun i => (q i).check h l v w⟩
  intro ξ a
  exact le_of_not_gt fun j => h (p ⟨ξ,a.comp v le_rfl,passes_of_dom w a,j⟩)

#print axioms Child.check
#print axioms Prepared.check
end Bounds562.Trial
