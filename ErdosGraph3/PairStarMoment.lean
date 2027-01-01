import ErdosGraph3.PairStarMean

/-!
# An elementary positivity identity for mixed Gram moments

Instead of introducing tensor spaces, expand one copy of the
mean at a time. The zero-th moment is a square. The two leaf
spaces may be different and the coefficients may have either sign.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ} {f : X → ℝ} {g : Y → ℝ}

def gram (μ : Law V) (F : X → V → ℝ) (G : Y → V → ℝ) (x : X) (y : Y) :=
  mean μ (fun w => (F x w-1)*(G y w-1))

def moment (p : ℕ) (μ : Law V) (σ : Law X) (τ : Law Y)
    (F : X → V → ℝ) (G : Y → V → ℝ) (f : X → ℝ) (g : Y → ℝ) :=
  mean (σ.prod τ) (fun s => f s.1 * g s.2 * (gram μ F G s.1 s.2)^p)

lemma zero_moment (μ : Law V) (σ : Law X) (τ : Law Y)
    (F : X → V → ℝ) (G : Y → V → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    moment 0 μ σ τ F G f g = mean σ f * mean τ g := by
  rw [moment,split]
  simp only [pow_zero,mul_one,left,right]

lemma succ_moment (p : ℕ) (μ : Law V) (σ : Law X) (τ : Law Y)
    (F : X → V → ℝ) (G : Y → V → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    moment (p+1) μ σ τ F G f g = mean μ (fun w =>
      moment p μ σ τ F G (fun x => f x * (F x w-1)) (fun y => g y * (G y w-1))) := by
  unfold moment
  rw [swap μ (σ.prod τ)]
  apply mean_eq
  intro s
  rw [pow_succ,←mul_assoc]
  change _ * mean μ (fun w => (F s.1 w-1)*(G s.2 w-1)) = _
  rw [←left]
  exact mean_eq μ fun _ => by ring

theorem positive (p : ℕ) (μ : Law V) (σ : Law X) (τ : Law Y)
    (F : X → V → ℝ) (G : Y → V → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    0 ≤ moment p μ σ σ F F f f + 2*moment p μ σ τ F G f g + moment p μ τ τ G G g g := by
  induction p generalizing f g with
  | zero =>
    simp only [zero_moment]
    nlinarith only [sq_nonneg (mean σ f+mean τ g)]
  | succ p ih =>
    simp only [succ_moment]
    rw [←left,←mean_add,←mean_add]
    exact mean_nonneg μ fun w =>
      ih (fun x => f x * (F x w-1)) (fun y => g y * (G y w-1))

theorem mixed (u : moment p μ σ σ F F f f ≤ A) (v : moment p μ τ τ G G g g ≤ A) :
    -A ≤ moment p μ σ τ F G f g :=
  by linarith only [positive p μ σ τ F G f g,u,v]

#print axioms succ_moment
#print axioms positive
#print axioms mixed
end Bounds562.Star
