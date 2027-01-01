import ErdosGraph3.RootedLift
import ErdosGraph3.GapCloneIncrease

/-!
# Conditions on a colour missing its pattern

When a colouring misses both patterns, keep a reserve
of unused vertices to replace a removed root and its
branches. Beside that reserve, the ordinary Ramsey
threshold will be preserved at each step.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}

def reserve (n i : ℕ) := (2*n+8)^7 + (n+n+(2*n+1)*n) + i*(2*n)

structure Miss (n : ℕ) (G : SimpleGraph V) (A B : Finset V) (C : SimpleGraph W)
    (S : Finset W) : Prop extends Pattern G A B where
  size : #A ≤ n
  absent : ¬Lands G (A ∪ B) C S
  other : Limited Cᶜ S (2*n)

lemma reserve_room (i : ℕ) (u : #A ≤ n) (h : #B < #A) :
    #A+#B+(2*n+1)*#B ≤ reserve n i := by
  unfold reserve
  have v := Nat.mul_le_mul_left (2*n+1) (h.le.trans u)
  omega

lemma reserve_step (n i : ℕ) : reserve n (i+1) = reserve n i + 2*n := by
  simp only [reserve,add_mul,one_mul,add_assoc]

lemma Miss.restrict (h : Miss n G A B C S) (u : T ⊆ S) : Miss n G A B C T :=
  ⟨h.toPattern,h.size,fun g => h.absent (g.mono Subset.rfl u),h.other.restrict u⟩

lemma Miss.no_core [Nonempty W] (h : Miss n G A B C S)
    (p : Plenty C S (#A+#B)) : Limited C S (#A-1) := by
  intro T t e
  by_contra! a
  have v : #A ≤ #T := by omega
  exact h.absent (h.grows.place h.apart p le_rfl (Lands.of_clique G t e v))

lemma Miss.low (h : Miss n G A B C S) (r : reserve n i ≤ #S)
    (p : ¬Plenty C S (#A+#B)) : ∃ v ∈ S, #(ball C S v) ≤ 2*#A-2 := by
  have l := (reserve_room i h.size h.small).trans r
  unfold Plenty at p
  push Not at p
  obtain ⟨x,b,q⟩ := p (by omega)
  exact ⟨x,b,by have := h.small;omega⟩

#print axioms reserve_room
#print axioms reserve_step
#print axioms Miss.restrict
#print axioms Miss.no_core
#print axioms Miss.low
end Bounds545.Forest
