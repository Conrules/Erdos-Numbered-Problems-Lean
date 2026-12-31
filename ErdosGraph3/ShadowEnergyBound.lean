import ErdosGraph3.ShadowEnergyUniform

/-!
# A shadow density bound of 1/(2h) + o(1)

For κ = 1 in an r-uniform hypergraph h = r−2. The bound is on the
number of ordered covered pairs divided by n². The quadratic
inequality for arbitrary rows allows any crossing bound κ.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

variable {n : ℕ}

theorem all_scores (p : 1 ≤ h) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (B : Fin n → Fin n → Finset (Fin n)),
      System G B h κ → Uniform G h κ 0 (ε*(n:ℝ)^2) := by
  obtain ⟨N,q⟩ := choose_size h κ p e
  filter_upwards [eventually_ge_atTop N] with n a
  intro G B b
  have u := q _ G B (by simpa using a) b
  simpa only [order,Fintype.card_fin] using u

theorem all_rows (p : 1 ≤ h) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (B : Fin n → Fin n → Finset (Fin n)),
      System G B h → ∀ A : Finset (Fin n),
        weight G.Adj A univ ≤ rate h * mass A * n + ε*n^2 := by
  have d : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h from p)
  filter_upwards [all_scores (κ := 1) p (show 0 < ε / (2*(h:ℝ)) by positivity)] with n a
  intro G B b A
  have u := (a G B b).linear p A
  simp only [order,Fintype.card_fin,zero_mul,zero_add] at u
  rw [← mul_assoc ((2:ℝ)*h),mul_div_cancel₀ _ (by positivity)] at u
  exact u

theorem shadow_bound (p : 1 ≤ h) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (B : Fin n → Fin n → Finset (Fin n)),
      System G B h → weight G.Adj univ univ ≤ (rate h + ε)*(n:ℝ)^2 := by
  filter_upwards [all_rows p e] with n a
  intro G B b
  have u := a G B b univ
  rw [mass,card_univ,Fintype.card_fin] at u
  linarith only [u]

#print axioms all_scores
#print axioms all_rows
#print axioms shadow_bound
end Bounds1178.Energy
