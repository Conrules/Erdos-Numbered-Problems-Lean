import ErdosGraph3.PairStarExcursion

/-!
# A signed test supported on the entire old block

A signed kernel D satisfies |D| ≤ F. Using F+D and F-D
separately transfers the upper tests to a signed increment.
This bound is pointwise in the two unmarked means outside
an event of explicitly bounded probability.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ} {f : X → ℝ} {g : Y → ℝ}

variable {D : X → V → ℝ}

def swing (μ : Law V) (D : X → V → ℝ) (G : Y → V → ℝ) (s : X × Y) :=
  |z μ (join D G) s - z μ D s.1|

def deviate (μ : Law V) (F D : X → V → ℝ) (G : Y → V → ℝ) (c b : ℝ) (s : X × Y) :=
  (2*c-1) * z μ F s.1 - z μ (join F G) s + b < swing μ D G s

omit [Fintype X] [Fintype Y] in
lemma signs (h : 1 ≤ c) (l : ∀ x w, |D x w| ≤ F x w) (s : X × Y)
    (u : deviate μ F D G c b s) :
    excursion μ (F+D) G c b s ∨ excursion μ (F-D) G c b s := by
  have z₁ : z μ (F+D) s.1 = z μ F s.1 + z μ D s.1 := mean_add _ _ _
  have z₂ : z μ (F-D) s.1 = z μ F s.1 - z μ D s.1 := mean_sub _ _ _
  have t₁ : z μ (join (F+D) G) s = z μ (join F G) s + z μ (join D G) s := by
    unfold z join
    simp only [Pi.add_apply,add_mul,mean_add]
  have t₂ : z μ (join (F-D) G) s = z μ (join F G) s - z μ (join D G) s := by
    unfold z join
    simp only [Pi.sub_apply,sub_mul,mean_sub]
  have y₁ : 0 ≤ z μ (F+D) s.1 := mean_nonneg μ (fun w => by
    simp only [Pi.add_apply]; linarith only [(abs_le.mp (l s.1 w)).1])
  have y₂ : 0 ≤ z μ (F-D) s.1 := mean_nonneg μ (fun w => by
    simp only [Pi.sub_apply]; exact sub_nonneg.mpr (abs_le.mp (l s.1 w)).2)
  rw [z₁] at y₁
  rw [z₂] at y₂
  unfold excursion
  rw [t₁,t₂,z₁,z₂]
  unfold deviate swing at u
  rcases lt_abs.mp u with a|a
  · exact .inl (by linarith only [a,mul_nonneg (sub_nonneg.mpr h) y₂])
  exact .inr (by linarith only [a,mul_nonneg (sub_nonneg.mpr h) y₁])

theorem signed (t : Test μ τ G c e) (h : 1 ≤ c) (v : 0 < b)
    (p : 0 ≤ A) (j : ∀ x w, F x w ≤ A) (l : ∀ x w, |D x w| ≤ F x w) (σ : Law X) :
    pr (σ.prod τ) (deviate μ F D G c b) ≤ 4*e*A/b := by
  have g₁ : ∀ x w, 0 ≤ (F+D) x w ∧ (F+D) x w ≤ 2*A := by
    intro x w
    simp only [Pi.add_apply]
    obtain ⟨a,d⟩ := abs_le.mp (l x w)
    constructor <;> linarith only [a,d,j x w]
  have g₂ : ∀ x w, 0 ≤ (F-D) x w ∧ (F-D) x w ≤ 2*A := by
    intro x w
    simp only [Pi.sub_apply]
    obtain ⟨a,d⟩ := abs_le.mp (l x w)
    constructor <;> linarith only [a,d,j x w]
  refine (Star.union _ (signs h l)).trans ?_
  refine (add_le_add (t.excursions v (by positivity) g₁ σ)
    (t.excursions v (by positivity) g₂ σ)).trans ?_
  exact le_of_eq (by ring)

#print axioms signs
#print axioms signed
end Bounds562.Star
