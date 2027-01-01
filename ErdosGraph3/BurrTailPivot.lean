import ErdosGraph3.BurrTailMissing

/-!
# Deleting a small closed neighbourhood

A low-degree vertex in the first colour acts as
a pivot for the other pattern. Both the polynomial
reserve and the Ramsey threshold survive.
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}

variable {Z : Type} {H : SimpleGraph Z} {L M : Finset Z}


lemma pay (a : 5 ≤ k) (b : 5 ≤ m) (y : k ≤ n)
    (r : reserve n (k+m) ≤ #S) (l : R k m ≤ #S) (q : #(ball C S v) ≤ 2*k-2)
    (e : i = m-1) :
    reserve n (k+i) ≤ #(near Cᶜ S v) ∧ R k i ≤ #(near Cᶜ S v) := by
  have p := complement C S v
  rw [show k+m = k+i+1 by omega,reserve_step] at r
  exact ⟨by omega,by rw [e];exact enough_gap b a l q⟩

variable [Nonempty W]

lemma slide (g : Missing n G A B C S) (h : Miss n H L M Cᶜ S)
    (a : 5 ≤ #A) (r : reserve n (#A+#L) ≤ #S) (l : R #A #L ≤ #S)
    (w : ¬Plenty C S (#A+#B)) :
    ∃ (T : Finset W) (X Y : Finset Z), #X < #L ∧
      Missing n G A B C T ∧ Miss n H X Y Cᶜ T ∧
      reserve n (#A+#X) ≤ #T ∧ R #A #X ≤ #T := by
  have b := h.large r
  obtain ⟨v,i,q⟩ := g.low r w
  obtain ⟨x,Q,t⟩ := h.toPattern.tip (by omega)
  have d := card_erase_add_one t.mem
  have u := pay a b g.size r l q (by omega : #(L.erase x) = #L-1)
  exact ⟨near Cᶜ S v,L.erase x,M \ Q,by omega,g.restrict (fun _ z => (mem_near.mp z).1),
    h.peel t i u.1,u⟩

lemma discharge (g : Miss n G A B C S) (h : Missing n H L M Cᶜ S)
    (b : 5 ≤ #L) (r : reserve n (#A+#L) ≤ #S) (l : R #A #L ≤ #S)
    (w : ¬Plenty C S (#A+#B)) : False := by
  have a := g.large r
  obtain ⟨v,i,q⟩ := g.low r w
  obtain ⟨X,d,t⟩ := h.next i
  have u := pay a b g.size r l q d
  exact impossible n (#A+#X) ⟨V,Z,W,inferInstance,G,H,C,A,B,X,M,near Cᶜ S v,rfl,
    g.restrict (fun _ z => (mem_near.mp z).1),t,u⟩

#print axioms pay
#print axioms slide
#print axioms discharge
end Bounds545.Bridge
