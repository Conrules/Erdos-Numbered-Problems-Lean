import ErdosGraph3.LocalGirthExponent

/-!
# Constants in the logarithmic lower bound

Separate the even and odd cases of the explicit inequality.
In either case every coefficient below the leading one holds
for all sufficiently large orders.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

open Filter
open Bounds627.Scale (logs)
open scoped Topology
variable {k p m n : ℕ}

theorem coefficient (a : Allow p k m) (p4 : 4 ≤ p) (b : 1 ≤ k)
    {C : ℝ} (e : C < (m:ℝ) ^ (1/(k:ℝ)) / k) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ) ^ (1-1/(k:ℝ)) * log n ≤ (H p ((p-1).choose 2) n:ℝ) := by
  let M := (m:ℝ) ^ (1/(k:ℝ))
  have r : 0 < M/k - C := sub_pos.mpr e
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (m*(p-2)^k),
    logs.eventually_ge_atTop (M*(log m/k + log p)/(M/k-C))] with n i j f
  have t : C * log n ≤ M * ((log n - log m)/k - log p) := by
    have w := (div_le_iff₀ r).mp f
    rw [sub_div]
    simp only [div_eq_mul_inv] at w ⊢
    linarith only [w]
  rw [mul_right_comm C]
  refine (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (n:ℝ)^(1-1/(k:ℝ)))).trans ?_
  rw [mul_right_comm]
  exact explicit a p4 b i j

theorem odd_coefficient (b : 2 ≤ k)
    {C : ℝ} (e : C < (2:ℝ) ^ (1/(k:ℝ)) / k) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ) ^ (1-1/(k:ℝ)) * log n ≤
      (H (2*k+1) ((2*k).choose 2) n:ℝ) :=
  coefficient (m := 2) (.inr ⟨rfl,le_rfl⟩) (by omega) (by omega) (by simpa using e)

theorem even_coefficient (b : 2 ≤ k)
    {C : ℝ} (e : C < 1 / (k:ℝ)) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ) ^ (1-1/(k:ℝ)) * log n ≤
      (H (2*k) ((2*k-1).choose 2) n:ℝ) :=
  coefficient (m := 1) (.inl ⟨rfl,le_rfl⟩) (by omega) (by omega) (by simpa using e)

#print axioms coefficient
#print axioms odd_coefficient
#print axioms even_coefficient
end Bounds667.Growth
