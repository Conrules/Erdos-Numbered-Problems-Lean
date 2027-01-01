import ErdosGraph3.SplitTrialPlain

/-!
# Converting both outcomes to ordinary clique probabilities

The upper bound tests the identical base law on every position.
For a failure with unit kernels we move the witness back to
the identical base and pay exactly for the marginal shifts.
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

variable {E J : SimpleGraph X}

def density (μ : Law X) (f : Finset X → Bool) (i : ℕ) (E : SimpleGraph X) :=
  pr (draw i (repeatLaw μ i)) (clique f E i)

lemma dom_pr (u : Dom r μ σ) (P : X → Prop) : pr μ P ≤ exp r * pr σ P := by
  rw [pr,pr,avg,avg,Finset.mul_sum]
  apply sum_le_sum
  intro x _
  by_cases h : P x
  · simpa only [if_pos h,mul_one] using u x
  simp [h]

theorem ordinary_upper (v : Rare F f μ r a i E) (d : 1 ≤ a) (u : 0 ≤ r) :
    density μ f i E ≤ exp (-a) :=
  v _ (repeat_fits μ u i) _ (Bundle.one F d i _)

theorem ordinary_lower (w : 0 ≤ M)
    (v : ¬Rare (plain X w) f μ r a i E) :
    exp (-a - 2^i*r) < density μ f i E := by
  unfold Rare at v
  push Not at v
  obtain ⟨T,h,W,t,g⟩ := v
  have y := funext (ones t)
  rw [y] at g
  have b : ∀ k, Dom r (entry i T k) (entry i (repeatLaw μ i) k) := by
    intro k
    rw [repeatLaw,unpack]
    exact h k
  have e := lt_of_lt_of_le g (dom_pr (fits_products b) (clique f E i))
  rw [exp_sub,div_lt_iff₀ (exp_pos _),mul_comm]
  exact e

#print axioms ordinary_upper
#print axioms ordinary_lower
end Bounds562.Trial
