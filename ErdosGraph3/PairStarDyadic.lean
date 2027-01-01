import ErdosGraph3.PairStarErrors

/-!
# A quadratic pair-star estimate on dyadic lists

Under the rectangle tests the shared centre product exceeds
1+b with small probability. When every one-leaf mean is at
least 1-b, its distance from 1 is at most (2n²-1)b outside
the same exceptional set. The law of the leaves remains the
independent product, without conditioning on the lower gates.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ} {f : X → ℝ} {g : Y → ℝ}

def exception (μ : Law V) (F : X → V → ℝ) (P : X → Prop) (b d : ℝ) (x : X) :=
  1+b < z μ F x ∨ (P x ∧ d < |z μ F x - 1|)

lemma tol_ge (g : 1 ≤ n) (v : 0 ≤ b) : b ≤ tol n b := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast g
  exact le_mul_of_one_le_left v (by nlinarith only [a])

lemma both_tails (μ : Law V) (σ : Law X) (F : X → V → ℝ) (P : X → Prop)
    (v : b ≤ d) :
    pr σ (exception μ F P b d) ≤ pr σ (high μ F b) + pr σ (fail μ F P d) := by
  rw [event,event,event,←mean_add]
  apply mean_mono
  intro x
  by_cases q : high μ F b x
  · rw [show ind (high μ F b x) = 1 from if_pos q]
    exact le_add_of_le_of_nonneg (ind_le _) (ind_pos _)
  by_cases t : fail μ F P d x
  · rw [show ind (fail μ F P d x) = 1 from if_pos t]
    exact le_add_of_nonneg_of_le (ind_pos _) (ind_le _)
  have l : ¬exception μ F P b d x := by
    rintro (i|⟨j,k⟩)
    · exact q i
    have h : ¬z μ F x < 1-d := fun e => t ⟨j,e⟩
    unfold high at q
    apply k.not_ge
    rw [abs_le]
    constructor <;> linarith only [h,v,q]
  simp [ind,q,t,l]

theorem dyadic {S : Laws X m} {K : idx m → X → V → ℝ}
    (w : Range (2^m) L δ b) (v : Leaves μ m S K L H δ)
    (y : budget (2^m) L b R ≤ H) :
    pr (draw m S) (exception μ (star m K) (allLarge μ m K b) b (tol (2^m) b)) ≤ exp (-R) := by
  have c := v.checked w (power_odd (2^m) R) le_rfl
  have h : 1 ≤ (2:ℕ)^m := one_le_pow₀ (by decide)
  have g := c.kernel.upper w (show 2^m ≤ 2*2^m by omega)
  exact (both_tails _ _ _ _ (tol_ge h w.bpos.le)).trans
    ((add_le_add g c.lower).trans (total w h y))

#print axioms both_tails
#print axioms dyadic
end Bounds562.Star
