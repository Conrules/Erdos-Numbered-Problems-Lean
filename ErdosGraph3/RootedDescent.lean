import ErdosGraph3.RootedPeel

/-!
# A smaller counterexample at a low-degree vertex

Both patterns may change, so the induction parameter
is the sum of the two current core sizes. The loss in
host order matches the one-step Ramsey gap for the
other colour.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}

variable {Z : Type} {H : SimpleGraph Z} {L M : Finset Z}

def Bad (n i : ℕ) : Prop :=
  ∃ (V Z W : Type) (_ : Nonempty W) (G : SimpleGraph V) (H : SimpleGraph Z)
    (C : SimpleGraph W) (A B : Finset V) (L M : Finset Z) (S : Finset W),
    #A+#L = i ∧ Miss n G A B C S ∧ Miss n H L M Cᶜ S ∧
      reserve n i ≤ #S ∧ R #A #L ≤ #S

lemma descend [Nonempty W] (g : Miss n G A B C S) (h : Miss n H L M Cᶜ S)
    (e : #A+#L = i) (r : reserve n i ≤ #S) (l : R #A #L ≤ #S)
    (b : ¬Plenty C S (#A+#B)) : ∃ j < i, Bad n j := by
  have a := g.large r
  have y := h.large r
  obtain ⟨v,u,z⟩ := g.low r b
  obtain ⟨x,Q,t⟩ := h.toPattern.tip (by omega)
  let j := #A + #(L.erase x)
  have d := card_erase_add_one t.mem
  have w : j+1 = i := by unfold j; omega
  have v' : reserve n j ≤ #(near Cᶜ S v) := by
    have c := complement C S v
    rw [←w,reserve_step] at r
    have p := g.size
    omega
  have x' : near Cᶜ S v ⊆ S := fun _ i => (mem_near.mp i).1
  refine ⟨j,by omega,V,Z,W,inferInstance,G,H,C,A,B,L.erase x,M \ Q,near Cᶜ S v,
    rfl,g.restrict x',h.peel t u v',v',?_⟩
  rw [show #(L.erase x) = #L-1 by omega]
  exact enough_gap y a l z

lemma exchange (a : 1 ≤ k) (b : 1 ≤ m) : R k m = R m k := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact Blocks.swap _ _

#print axioms descend
#print axioms exchange
end Bounds545.Forest
