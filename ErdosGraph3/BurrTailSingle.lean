import ErdosGraph3.BurrTailCross

/-!
# Forcing the extension in one colour at the ordinary threshold

This is the one-sided clique extension argument of
Burr, Erdős, Faudree and Schelp (1989), in the range
a ≥ 5 and 3 ≤ b ≤ a. We use the formalized Ramsey gap
to account for each removed clique.
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


lemma red (p : 1 ≤ a) (u : 1 ≤ b)
    (w : R a b ≤ #S) (v : Limited Cᶜ S (b-1)) :
    ∃ X ⊆ S, C.IsClique (X : Set W) ∧ #X = a := by
  have h : ¬Limited C S (a-1) := by
    intro l
    have k := Avoid.small (G := C) (S := S) (m := a-1) (n := b-1) ⟨l,v⟩
    rw [Nat.sub_add_cancel p,Nat.sub_add_cancel u] at k
    exact w.not_gt k
  simpa only [Nat.sub_add_cancel p] using block h

lemma Thin.reduce (h : Thin C S a) (p : 5 ≤ a) (u : b+2 ≤ a)
    (w : R a (b+2) ≤ #S) (extra : b = 0 → a < #S)
    (v : Limited Cᶜ S (b+1)) : False := by
  induction b generalizing S with
  | zero =>
    obtain ⟨X,i,c,s⟩ := red (by omega) (by omega) w v
    have e := (h.drop i c s v (by omega)).empty
    have q := card_sdiff_add_card_eq_card i
    rw [e,card_empty] at q
    exact (extra rfl).not_ge (by omega)
  | succ b ih =>
    obtain ⟨X,i,c,s⟩ := red (by omega) (by omega) w v
    have j := card_sdiff_add_card_eq_card i
    have g := RamseyGaps.Clone.step p (by omega : 2 ≤ b+2)
    change R a (b+2+1) ≤ #S at w
    have k : R a (b+2) < #(S \ X) := by omega
    refine ih (h.restrict sdiff_subset) (by omega) k.le ?_ (h.drop i c s v (by omega))
    intro e
    subst b
    change R a 2 < _ at k
    have r := RamseyGaps.Clone.two (a-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at r
    omega

theorem Thin.one (h : Thin C S a) (p : 5 ≤ a) (u : 3 ≤ b) (l : b ≤ a)
    (w : R a b ≤ #S) (v : Limited Cᶜ S (b-1)) : False := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ b)
  rw [show b = d+2 by omega] at w v
  exact h.reduce p (by omega) w (by omega) v

#print axioms red
#print axioms Thin.reduce
#print axioms Thin.one
end Bounds545.Bridge
