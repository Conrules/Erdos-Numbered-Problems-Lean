import ErdosGraph3.SplitScreenShift

/-!
# A failed child test supplies both insertion inequalities

For the dyadic split formulation, the negation of Rare gives
one witness to conditions (8.10) and (8.11) at the receiver.
The admissible laws, weights and test set are all exhibited
by one existential statement. Producing a low-energy trial
from these data is a separate problem.
-/

noncomputable section
namespace Bounds562.Star.Screen
open Finset Real Split
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ ρ ξ ζ : Law X} {ν τ : Law Y} {F G : X → Y → ℝ}
  {a b c r R L H M δ η ε e : ℝ}

variable {k : ℕ} {T : Laws X k} {B : X → X → Y → ℝ} {S : X → Prop}

variable {d D A t : ℝ} {C : Family X M} {W : Block X k → ℝ}

variable {f : Finset X → Bool} {E J : SimpleGraph X}

def Inactive (E : SimpleGraph X) (ν : Law Y) (F : X → Y → ℝ)
    (B : X → X → Y → ℝ) (a : ℝ) :=
  ∀ x z, E.Adj x z → response ν F B x z ≤ a

omit [Fintype X] in
lemma Inactive.clique_low (p : Inactive E ν F B a) {x : Block X k}
    (h : clique f E k x) : low ν F B a k x := by
  have j : Set.InjOn (entry k x) (univ : Finset (idx k)) := by
    rw [←card_image_iff,card_univ,idx_size]
    exact h.1
  intro i l u
  apply p
  exact h.2.1 _ (mem_image_of_mem _ (mem_univ i)) _
    (mem_image_of_mem _ (mem_univ l)) (fun e => u (j (mem_univ i) (mem_univ l) e))

def Packet (C : Family X M) (f : Finset X → Bool) (E : SimpleGraph X)
    (ζ ρ : Law X) (τ : Law Y) (G : X → Y → ℝ) (B : X → X → Y → ℝ)
    (S : X → Prop) (r d a : ℝ) (k : ℕ) : Prop :=
  ∃ T : Laws X k, Fits r ζ k T ∧ Fits (r+2) ρ k T ∧ OnScreen T S ∧
    ∃ W : Block X k → ℝ, Bundle C d k T W ∧
      ∃ U : Block X k → Prop, exp (-d)/2 < avg (draw k T) W U ∧
        ∀ x, U x → clique f E k x ∧ low τ G B (5*a) k x

theorem packet_of_not_rare (p : Pair μ ν F) (q : Pair ρ τ G)
    (u : ∀ x y, G x y ≤ exp L) (h : 0 < η) (m : 0 ≤ M)
    (b₀ : ∀ x z y, 0 ≤ B x z y ∧ B x z y ≤ 1)
    (w : passes ζ (screen μ ρ ν τ F G S η)) (v : Dom 1 ζ μ)
    (t : Tests ρ τ G S r H) (l : price k L M d η ≤ H)
    (j : Inactive E ν F B a) (i : 2*η ≤ a) (n : ¬Rare C f ζ r d k E) :
    Packet C f E ζ ρ τ G B S r d a k := by
  unfold Rare at n
  push Not at n
  obtain ⟨T,g,W,y,o⟩ := n
  obtain ⟨z₁,z₂,z₃⟩ := shifted w v g
  obtain ⟨U,mass,ok⟩ := transport p q u h (t.all z₂ z₃) b₀ z₁ l m y
    (clique f E k) o (fun _ e => j.clique_low e)
  refine ⟨T,g,z₂,z₃,W,y,U,mass,?_⟩
  intro x j
  obtain ⟨s,e⟩ := ok x j
  exact ⟨s,fun k t v => (e k t v).trans (by linarith only [i])⟩

#print axioms Inactive.clique_low
#print axioms packet_of_not_rare
end Bounds562.Star.Screen
