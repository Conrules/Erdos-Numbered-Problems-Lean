import ErdosGraph3.SplitTrialEndpoints

/-!
# A single obstructed level for each choice of weights

A colouring avoiding both target cliques has a first live
level. At this level every live law and class list fails
the split, including the search route. To get a contradiction
one may therefore choose just one convenient live input when
the level is nonempty.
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

variable {f₀ : Finset (Fin N) → Bool} {F₀ : Family (Fin N) M}

def Stuck (F : Family X M) (f : Finset X → Bool) (P : Plan s M) (j n i : ℕ) :=
  AtLevel F f P j n (i+1) ∧
  ∀ σ Γ, Live F f P j n (n^s) (i+1) σ Γ →
    ¬Result (request F f P j n i σ Γ) ∧ ¬Search (request F f P j n i σ Γ)

lemma boundary {B : ℕ → Prop} (h : ¬B 0) (t : B s) : ∃ i < s, B (i+1) ∧ ¬B i := by
  induction s with
  | zero => exact False.elim (h t)
  | succ s ih =>
    by_cases y : B s
    · obtain ⟨i,v,a,b⟩ := ih y
      exact ⟨i,Nat.lt_succ_of_lt v,a,b⟩
    exact ⟨s,Nat.lt_succ_self _,t,y⟩

theorem obstruction (np : 1 ≤ n) (y : Precision P j)
    (a : AtLevel F f P j n s) (b : ¬AtLevel F f P j n 0) :
    ∃ i < s, Stuck F f P j n i := by
  obtain ⟨i,v,z,k⟩ := boundary (B := AtLevel F f P j n) b a
  refine ⟨i,v,z,?_⟩
  intro σ Γ w
  have h : ¬Result (request F f P j n i σ Γ) :=
    fun l => k (descend w np v y l)
  exact ⟨h,fun l => h l.result⟩

theorem blocked (v : Config C s j n t) (g : n ≤ N) (h : 4*exp (v.plan.radius s) ≤ N)
    (a : Step.Avoid f₀ 3 n true) (b : Step.Avoid f₀ 3 n false)
    (F : Family (Fin N) (cap C t (depth C n t s))) :
    ∃ i < s, Stuck F f₀ v.plan j n i := by
  have np : 1 ≤ n := by have := v.large; omega
  have r : (t:ℝ) ≤ v.plan.depth 0 := depth_t np (by have := v.big; omega)
  exact obstruction np v.precise (top np v.top g a h v.small)
    (bottom np b (v.terminal.trans r) (v.terminal.trans (v.radius_bound 0)))

#print axioms boundary
#print axioms obstruction
#print axioms blocked
end Bounds562.Trial
