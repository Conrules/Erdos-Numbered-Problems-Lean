import ErdosGraph3.PairStarCharge

/-!
# Merge arbitrary leaf events without conditioning

Each block has a gate that can depend on all its coordinates.
A failed lower estimate under both gates is charged to one
of the two failures in the children or to the common dip.
The error bound is in the original independent probability.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ} {f : X → ℝ} {g : Y → ℝ}

def both (P : X → Prop) (Q : Y → Prop) (s : X × Y) := P s.1 ∧ Q s.2

def fail (μ : Law V) (F : X → V → ℝ) (P : X → Prop) (a : ℝ) (x : X) :=
  P x ∧ z μ F x < 1-a

lemma charge_union (σ : Law X) (τ : Law Y) (P : X → Prop) (Q : Y → Prop)
    (D C : X × Y → Prop) (h : ∀ s, C s → P s.1 ∨ Q s.2 ∨ D s) :
    pr (σ.prod τ) C ≤ pr σ P + pr τ Q + pr (σ.prod τ) D := by
  have t : ∀ s : X × Y, ind (C s) ≤ ind (P s.1) + ind (Q s.2) + ind (D s) := by
    intro s
    by_cases a : C s
    · rw [show ind (C s) = 1 from if_pos a]
      rcases h s a with k|k|k
      · rw [show ind (P s.1) = 1 from if_pos k]
        linarith only [ind_pos (Q s.2),ind_pos (D s)]
      · rw [show ind (Q s.2) = 1 from if_pos k]
        linarith only [ind_pos (P s.1),ind_pos (D s)]
      rw [show ind (D s) = 1 from if_pos k]
      linarith only [ind_pos (P s.1),ind_pos (Q s.2)]
    rw [show ind (C s) = 0 from if_neg a]
    exact add_nonneg (add_nonneg (ind_pos _) (ind_pos _)) (ind_pos _)
  have l := mean_mono (σ.prod τ) t
  rw [mean_add,mean_add,split σ τ (fun s => ind (P s.1)),split σ τ (fun s => ind (Q s.2))] at l
  simpa only [event,mean_const] using l

theorem merge (e : Odd p) (u : 0 ≤ a) (v : 0 < b) (w : 0 ≤ M)
    (f₀ : ∀ x, 0 ≤ z μ F x) (g₀ : ∀ y, 0 ≤ z μ G y)
    (d : Bound μ σ τ F G b M η)
    (d₁ : Bound μ σ σ F F b M η) (d₂ : Bound μ τ τ G G b M η)
    (P : X → Prop) (Q : Y → Prop) :
    pr (σ.prod τ) (fail μ (join F G) (both P Q) (4*a+3*b)) ≤
      pr σ (fail μ F P a) + pr τ (fail μ G Q a) +
      2*(((2*a+b)/(2*a+3*b))^p + ((M+1)/(2*a+3*b))^p*η) := by
  refine le_trans ?_ (add_le_add le_rfl (odds e u v w f₀ g₀ d d₁ d₂))
  refine charge_union _ _ _ _ _ _ ?_
  rintro ⟨x,y⟩ ⟨⟨l,h⟩,i⟩
  rcases lt_or_ge (z μ F x) (1-a) with m|m
  · exact .inl ⟨l,m⟩
  rcases lt_or_ge (z μ G y) (1-a) with k|k
  · exact .inr (.inl ⟨h,k⟩)
  exact .inr (.inr ⟨m,k,i⟩)

#print axioms charge_union
#print axioms merge
end Bounds562.Star
