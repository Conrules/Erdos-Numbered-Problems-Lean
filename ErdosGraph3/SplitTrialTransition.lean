import ErdosGraph3.SplitTrialResist

/-!
# Necessary transition stated entirely with ordinary densities

In a colouring large enough for the prescribed plan and
avoiding both cliques, some diffuse law and a list of pair
graphs must witness this transition. All large clique densities
are small even after law changes. After each permitted shift
one graph resists every refinement at the halved size.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

open Early

variable {X : Type} [Fintype X] {σ μ : Law X}
  {Γ : Finset (SimpleGraph X)} {f : Finset X → Bool}
  {i s j n C N t q : ℕ} {M r h a b : ℝ}
  {P : Plan s M} {F : Family X M}

variable {E J : SimpleGraph X} {d δ : ℝ}

def ChangeOfScale (f : Finset X → Bool) (P : Plan s M) (j n i : ℕ) :=
  ∃ (σ : Law X) (Γ : Finset (SimpleGraph X)),
    #Γ * n^(i+1) ≤ n^s ∧ Thin σ (P.radius (i+1)) ∧
    Covered σ Γ (P.radius (i+1)) (1/2+(i+1:ℝ)*((n:ℝ)^s*P.δ)) ∧
    (∀ μ, Dom (P.radius (i+1)) μ σ →
      ∀ E ∈ Γ, density μ f (j+(i+1)) E ≤ exp (-P.depth (i+1))) ∧
    ∀ μ, Dom (P.shift i) μ σ →
      ∃ E ∈ Γ, Resistant μ f n (j+i) (P.depth i) (P.radius i) P.δ E

lemma rare_after (v : Rare F f σ r d i E) (u : Dom r μ σ) (l : 1 ≤ d) :
    density μ f i E ≤ exp (-d) := by
  have a : Fits r σ i (repeatLaw μ i) := by
    intro k
    rw [repeatLaw,unpack]
    exact u
  exact v _ a _ (Bundle.one F l i _)

theorem scale_change (v : i < s) (z : Stuck (plain X P.cap) f P j n i) :
    ChangeOfScale f P j n i := by
  obtain ⟨σ,Γ,u⟩ := z.1
  refine ⟨σ,Γ,u.count,u.thin,?_,?_,fun _ h => resist (z.2 σ Γ u).1 h⟩
  · simpa only [Nat.cast_pow,Nat.cast_succ] using u.cover
  exact fun _ h E e => rare_after (u.rare E e) h (P.cost _ v)

theorem transition (v : Config C s j n t) (g : n ≤ N) (h : 4*exp (v.plan.radius s) ≤ N)
    {f : Finset (Fin N) → Bool} (a : Step.Avoid f 3 n true) (b : Step.Avoid f 3 n false) :
    ∃ i < s, ChangeOfScale f v.plan j n i := by
  obtain ⟨i,p,w⟩ := blocked v g h a b (plain (Fin N) v.plan.cap)
  exact ⟨i,p,scale_change p w⟩

#print axioms rare_after
#print axioms scale_change
#print axioms transition
end Bounds562.Trial
