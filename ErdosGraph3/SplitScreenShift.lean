import ErdosGraph3.SplitScreenWitness

/-!
# Changing base laws across a fixed screen

If the final base is supported on the common screen with log
cost one, then every admissible law reaches the receiver with
only two extra log units. Its support still lies in the
receiver screen. The tests are uniform over these later laws.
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

lemma passes_of_dom (t : passes μ S) (d : Dom r ξ μ) : passes ξ S := by
  intro x u
  exact t x (pos_of_mul_pos_right (lt_of_lt_of_le u (d x)) (exp_pos _).le)

lemma cross (w : passes ζ (screen μ ρ ν τ F G S η)) (u : Dom 1 ζ μ) :
    Dom 2 ζ ρ := by
  intro x
  rcases (ζ.pos x).eq_or_lt with h|h
  · exact h.symm.le.trans (mul_nonneg (exp_pos _).le (ρ.pos x))
  have s : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have t := ((w x h).2.1).trans (mul_le_mul_of_nonneg_right s (ρ.pos x))
  refine (u x).trans ((mul_le_mul_of_nonneg_left t (exp_pos _).le).trans ?_)
  rw [←mul_assoc,←exp_add,show (1:ℝ)+1=2 by norm_num]

theorem shifted (w : passes ζ (screen μ ρ ν τ F G S η)) (u : Dom 1 ζ μ)
    (j : Fits r ζ k T) :
    OnScreen T (screen μ ρ ν τ F G S η) ∧ Fits (r+2) ρ k T ∧ OnScreen T S := by
  have p : OnScreen T (screen μ ρ ν τ F G S η) := fun i => passes_of_dom w (j i)
  exact ⟨p,j.lift (cross w u) le_rfl,fun i x h => (p i x h).1⟩

def Tests (ρ : Law X) (τ : Law Y) (G : X → Y → ℝ) (S : X → Prop) (r H : ℝ) :=
  ∀ ξ : Law X, Dom (r+2) ξ ρ → passes ξ S → Rectangle τ ξ G (3/2) (exp (-H))

lemma Tests.all (t : Tests ρ τ G S r H) (a : Fits (r+2) ρ k T) (b : OnScreen T S) :
    SharpRows τ G H k T := fun i => t _ (a i) (b i)

#print axioms cross
#print axioms shifted
#print axioms Tests.all
end Bounds562.Star.Screen
