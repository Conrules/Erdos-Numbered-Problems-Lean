import ErdosGraph3.RigidTrianglePair

/-!
# Orienting an exceptional colouring

Name the colour containing a clique of order n red.
There is no blue clique of the same order. The red closed
degrees are large and any two small ones are joined in red.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y Z F D' Q' : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ q s : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


variable {α : Type} {H : SimpleGraph α} {L M : Finset α} {b₁ : Bool}

structure State (C : SimpleGraph W) (S : Finset W) (n : ℕ) : Prop where
  wide : Wide n
  size : RamseyGaps.diag n ≤ #S
  high : High C S n
  dry : Blocked C S n true
  blue : Limited Cᶜ S (n-1)
  joint : ∀ v ∈ S, ∀ w ∈ S, Cᶜ.Adj v w → R n 3 ≤ #(ball C S v ∪ ball C S w)

theorem orient [Nonempty W] (g : Failure n G A B C S true)
    (h : Failure n H L M Cᶜ S true) (k : #A = n) (m : #L = n) (p : Wide n)
    (r : RamseyGaps.diag n ≤ #S) : State C S n ∨ State Cᶜ S n := by
  have t := p.1
  have w : Failure n G A B (Cᶜ)ᶜ S true := by rwa [compl_compl]
  have a := high g h k m t r
  have b := high h w m k t r
  have z := opposite g h k m t r a b
  by_cases u : Limited Cᶜ S (n-1)
  · exact Or.inl ⟨p,r,a,obstruct g k t r a,u,fun _ i _ j => joint g h k m t r i j⟩
  refine Or.inr ⟨p,r,b,obstruct h m t r b,?_,fun _ i _ j => joint h w m k t r i j⟩
  rw [compl_compl]
  by_contra! f
  apply z
  · simpa only [Has,Nat.sub_add_cancel (by omega : 1 ≤ n)] using block f
  simpa only [Has,Nat.sub_add_cancel (by omega : 1 ≤ n)] using block u

def low (C : SimpleGraph W) (S : Finset W) (n : ℕ) :=
  S.filter fun v => 2*#(ball C S v) < R n 3

lemma State.big (h : State C S n) : 128 ≤ n := h.wide.1

lemma State.red (h : State C S n) : C.IsClique (↑(low C S n) : Set W) := by
  intro v i w j e
  obtain ⟨a,b⟩ := mem_filter.mp i
  obtain ⟨l,u⟩ := mem_filter.mp j
  by_contra f
  have := (h.joint _ a _ l ⟨e,f⟩).trans (card_union_le _ _)
  omega

#print axioms orient
#print axioms State.red
end Bounds545.Rigid
