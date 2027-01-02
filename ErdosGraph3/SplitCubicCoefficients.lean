import ErdosGraph3.SplitCubicBessel

/-!
# Two cubic estimates for orthogonal coefficients

These estimates imply both gains in (2.7) of the proposed
argument. The second gives the three-halves power of the
multiplicity when several column Gram matrices coincide.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {P Q : Matrix X X ℝ} {w : S → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {f : I → S → ℝ}

theorem coefficients (u : ∀ s, 0 ≤ w s) (v : ∑ s, w s = 1)
    (h : Ortho w f) (A : S → Matrix Y X ℝ) :
    ∑ i, T (coeff w (f i) A) ≤ ∑ s, w s * T (A s) := by
  refine le_trans ?_ (pool_bound u v h A)
  simp only [as_moment,pool]
  exact moment_sum _ (fun i => gram_col (coeff w (f i) A)) univ

theorem repeated (u : ∀ s, 0 ≤ w s) (v : ∑ s, w s = 1)
    (h : Ortho w f) (A : S → Matrix Y X ℝ) (D : Finset I) (B : Matrix Y X ℝ)
    (g : ∀ i ∈ D, (coeff w (f i) A)ᵀ * coeff w (f i) A = Bᵀ * B) :
    (√(D.card : ℝ))^3 * T B ≤ ∑ s, w s * T (A s) := by
  refine le_trans ?_ (pool_bound u v h A)
  let P := fun i => (coeff w (f i) A)ᵀ * coeff w (f i) A
  have e : ∑ i ∈ D, P i = (D.card : ℝ) • (Bᵀ * B) := by
    rw [sum_congr (s₂ := D) (g := fun _ => Bᵀ * B) rfl g,sum_const,Nat.cast_smul_eq_nsmul]
  apply le_trans _ (moment_sub P (fun i => gram_col _) D)
  rw [e,moment_smul (gram_col B) _ (Nat.cast_nonneg _),as_moment]

theorem signed (u : ∀ s, 0 ≤ w s) (v : ∑ s, w s = 1)
    (h : Ortho w f) (B : I → Matrix Y X ℝ) :
    ∑ i, T (B i) ≤ ∑ s, w s * T (combine f B s) := by
  simpa only [extract h B] using coefficients u v h (combine f B)

#print axioms coefficients
#print axioms repeated
#print axioms signed
end Bounds562.Cubic
