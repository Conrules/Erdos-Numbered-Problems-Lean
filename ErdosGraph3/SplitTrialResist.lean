import ErdosGraph3.SplitTrialDensity

/-!
# A class that resists every further n-way split

After changing the law one may still discard a graph of small
pair probability. For at least one original class, every cover
of its remaining pairs by n graphs has a member with large
ordinary clique density. This is necessary when the split fails
for the family of unit weights.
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

lemma product_shift (h : Dom r μ σ) : Dom (2*r) (μ.prod μ) (σ.prod σ) := by
  rintro ⟨x,y⟩
  rw [two_mul,exp_add]
  exact (mul_le_mul (h x) (h y) (μ.pos _) (mul_nonneg (exp_pos _).le (σ.pos _))).trans
    (le_of_eq (by simp only [Law.prod]; ring))

lemma erase (h : pairs σ J ≤ δ*exp (-(2*r))) (u : Dom r μ σ) : pairs μ J ≤ δ := by
  apply (dom_pr (product_shift u) (fun p => J.Adj p.1 p.2)).trans
  apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
  rw [mul_left_comm,←exp_add,add_neg_cancel,exp_zero,mul_one]

def Resistant (μ : Law X) (f : Finset X → Bool) (n i : ℕ) (d r δ : ℝ)
    (E : SimpleGraph X) :=
  ∀ (J : SimpleGraph X) (G : Fin n → SimpleGraph X), Cover E J G →
    pairs μ J ≤ δ*exp (-(2*r)) →
      ∃ k, exp (-d - 2^i*r) < density μ f i (G k)

theorem resist (z : ¬Result (request (plain X P.cap) f P j n i σ Γ))
    (h : Dom (P.shift i) μ σ) :
    ∃ E ∈ Γ, Resistant μ f n (j+i) (P.depth i) (P.radius i) P.δ E := by
  by_contra! v
  apply z
  refine ⟨μ,h,?_⟩
  intro E a
  have t := v E a
  unfold Resistant at t
  push Not at t
  obtain ⟨J,G,c,e,u⟩ := t
  refine ⟨J,G,c,fun _ b => erase e b,?_⟩
  intro k
  left
  by_contra w
  exact (u k).not_gt (ordinary_lower P.cap w)

#print axioms erase
#print axioms resist
end Bounds562.Trial
