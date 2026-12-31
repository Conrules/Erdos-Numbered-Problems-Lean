import ErdosGraph3.RamseyInverseGrowth

/-!
# Erdős 77 and the endpoint of Erdős 563

The two existence statements are equivalent at α = 0. The exact
change of variables uses natural logarithms. See also the inverse
formulation at https://www.erdosproblemaday.com/report/563 .
Neither existence nor a value for the limit is asserted here.
-/

noncomputable section
namespace RamseyGaps.Inverse
open Filter Real
open scoped Topology
open scoped Classical

variable {B D : ℕ → ℕ} {m n k : ℕ} {r c : ℝ}

variable {α β : ℝ}

open Bounds563

theorem limits (a : 0 ≤ α) (b : α < 1/2) :
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (F n α:ℝ) / log n) atTop (𝓝 c)) ↔
    ∃ r : ℝ, Tendsto (fun m : ℕ =>
      (Bounds563.Inverse.threshold α m:ℝ) ^ (1/(m:ℝ))) atTop (𝓝 r) :=
  exists_iff (skew_dual a) a b

theorem erdos77_iff_zero :
    (∃ r : ℝ, Tendsto (fun m : ℕ => (diag m:ℝ) ^ (1/(m:ℝ))) atTop (𝓝 r)) ↔
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (F n 0:ℝ) / log n) atTop (𝓝 c) :=
  (exists_iff diagonal le_rfl (by norm_num)).symm

theorem value (p : 0 < c) :
    Tendsto (fun n : ℕ => (F n 0:ℝ) / log n) atTop (𝓝 c) ↔
    Tendsto (fun m : ℕ => (diag m:ℝ) ^ (1/(m:ℝ))) atTop (𝓝 (exp (1/c))) :=
  diagonal.root p

theorem reduction (h : ∀ α : ℝ, 0 ≤ α → α < 1/2 →
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (F n α:ℝ) / log n) atTop (𝓝 c)) :
    ∃ r : ℝ, Tendsto (fun m : ℕ => (diag m:ℝ) ^ (1/(m:ℝ))) atTop (𝓝 r) :=
  erdos77_iff_zero.mpr (h 0 le_rfl (by norm_num))
#print axioms limits
#print axioms erdos77_iff_zero
#print axioms value
#print axioms reduction
end RamseyGaps.Inverse
